module

public import Cpc.Proofs.RuleSupport.CongSupport
import all Cpc.Proofs.RuleSupport.CongSupport
public import Cpc.Proofs.RuleSupport.SpineArgsSupport
import all Cpc.Proofs.RuleSupport.SpineArgsSupport
public import Cpc.Proofs.RuleSupport.BvExtractRewriteSupport
import all Cpc.Proofs.RuleSupport.BvExtractRewriteSupport
public import Cpc.Proofs.RuleSupport.SubstituteTranslatabilitySupport
import all Cpc.Proofs.RuleSupport.SubstituteTranslatabilitySupport

/-!
# Support for `bv_to_bool`

`__bv_to_bool_lift t` replaces each equality between bit-vectors of size 1
that are not applications of `extract` by an equality between Booleans, and
leaves the rest of `t` as it is. The main lemma, `lift_valid`, says that
`(= t (__bv_to_bool_lift t))` is well typed and true in every well-formed
model.
-/

public section

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option maxHeartbeats 10000000

namespace BvToBoolSupport

open CongSupport

/-- `(= a b)` is well typed and true in every well-formed model. -/
def EqValid (a b : Term) : Prop :=
  RuleProofs.eo_has_bool_type (mkEq a b) ∧
    ∀ M, model_wf M → eo_interprets M (mkEq a b) true

/-! ## Valid equalities -/

theorem eqValid_iff (a b : Term) :
    EqValid a b ↔
      (__smtx_typeof (__eo_to_smt a) ≠ SmtType.None ∧
        __smtx_typeof (__eo_to_smt a) = __smtx_typeof (__eo_to_smt b)) ∧
      ∀ M, model_wf M →
        RuleProofs.smt_value_rel (__smtx_model_eval M (__eo_to_smt a))
          (__smtx_model_eval M (__eo_to_smt b)) :=
  RuleProofs.eq_valid_iff a b

/-- `(= a b)` is valid if `a` and `b` have the same type and the same value. -/
theorem eqValid_of_eval_eq {a b : Term}
    (hNN : __smtx_typeof (__eo_to_smt a) ≠ SmtType.None)
    (hTy : __smtx_typeof (__eo_to_smt a) = __smtx_typeof (__eo_to_smt b))
    (hEval : ∀ M, model_wf M →
      __smtx_model_eval M (__eo_to_smt a) = __smtx_model_eval M (__eo_to_smt b)) :
    EqValid a b := by
  refine (eqValid_iff a b).2 ⟨⟨hNN, hTy⟩, fun M hM => ?_⟩
  rw [hEval M hM]
  exact RuleProofs.smt_value_rel_refl _

theorem eqValid_refl {a : Term} (h : RuleProofs.eo_has_smt_translation a) :
    EqValid a a :=
  eqValid_of_eval_eq h rfl (fun _ _ => rfl)

theorem eqValid_symm {a b : Term} (h : EqValid a b) : EqValid b a := by
  rcases (eqValid_iff a b).1 h with ⟨⟨hNN, hTy⟩, hRel⟩
  refine (eqValid_iff b a).2 ⟨⟨hTy ▸ hNN, hTy.symm⟩, fun M hM => ?_⟩
  exact RuleProofs.smt_value_rel_symm _ _ (hRel M hM)

theorem eqValid_trans {a b c : Term} (hab : EqValid a b) (hbc : EqValid b c) :
    EqValid a c := by
  rcases (eqValid_iff a b).1 hab with ⟨⟨hNN, hTy1⟩, hRel1⟩
  rcases (eqValid_iff b c).1 hbc with ⟨⟨_, hTy2⟩, hRel2⟩
  refine (eqValid_iff a c).2 ⟨⟨hNN, hTy1.trans hTy2⟩, fun M hM => ?_⟩
  exact RuleProofs.smt_value_rel_trans _ _ _ (hRel1 M hM) (hRel2 M hM)

/-- Congruence of application spines (`CongSupport.cong_spine_valid`). -/
theorem eqValid_spine (head : Term) (xs ys : List Term)
    (hTrans : RuleProofs.eo_has_smt_translation (xs.foldl Term.Apply head))
    (h : List.Forall₂ EqValid xs ys) :
    EqValid (xs.foldl Term.Apply head) (ys.foldl Term.Apply head) :=
  cong_spine_valid head xs ys hTrans h

/-! ## Bit-vectors of size 1 -/

/-- The value of a bit-vector of size 1, `#b1` for `true`. -/
def bitVal (b : Bool) : SmtValue := SmtValue.Binary 1 (if b then 1 else 0)

theorem eval_eq_bitVal_one (b : Bool) :
    __smtx_model_eval_eq (bitVal b) (SmtValue.Binary 1 1) = SmtValue.Boolean b := by
  cases b <;> rfl

theorem eval_eq_bitVal (b c : Bool) :
    __smtx_model_eval_eq (bitVal b) (bitVal c) = SmtValue.Boolean (b == c) := by
  cases b <;> cases c <;> rfl

theorem bvnot_bitVal (b : Bool) :
    __smtx_model_eval_bvnot (bitVal b) = bitVal (!b) := by
  cases b <;> decide

theorem bvand_bitVal (b c : Bool) :
    __smtx_model_eval_bvand (bitVal b) (bitVal c) = bitVal (b && c) := by
  cases b <;> cases c <;> decide

theorem bvor_bitVal (b c : Bool) :
    __smtx_model_eval_bvor (bitVal b) (bitVal c) = bitVal (b || c) := by
  cases b <;> cases c <;> decide

theorem bvxor_bitVal (b c : Bool) :
    __smtx_model_eval_bvxor (bitVal b) (bitVal c) = bitVal (b != c) := by
  cases b <;> cases c <;> decide

/-- A term of type `(BitVec 1)` evaluates to `#b0` or `#b1`. -/
theorem eval_bitVal_of_type (M : SmtModel) (hM : model_wf M) (t : SmtTerm)
    (hTy : __smtx_typeof t = SmtType.BitVec 1) :
    ∃ b, __smtx_model_eval M t = bitVal b := by
  rcases smt_eval_binary_of_smt_type_bitvec M hM t 1 hTy with ⟨p, hEval, hCan⟩
  simp [SmtEval.native_zeq, SmtEval.native_mod_total, SmtEval.native_int_pow2,
    SmtEval.native_zexp_total, native_nat_to_int, SmtEval.native_nat_to_int] at hCan
  have hp : (p : Int) = p % 2 := hCan
  have key : ∀ q : Int, q = q % 2 → q = 0 ∨ q = 1 := by
    intro q hq
    rcases Int.emod_two_eq_zero_or_one q with h | h <;> omega
  have h01 : (p : Int) = 0 ∨ (p : Int) = 1 := key p hp
  rcases h01 with h | h
  · exact ⟨false, by
      rw [hEval]; simp [bitVal, native_nat_to_int, SmtEval.native_nat_to_int, h]⟩
  · exact ⟨true, by
      rw [hEval]; simp [bitVal, native_nat_to_int, SmtEval.native_nat_to_int, h]⟩

/-- A term of type `Bool` evaluates to a Boolean. -/
theorem eval_bool_of_type (M : SmtModel) (hM : model_wf M) (t : SmtTerm)
    (hTy : __smtx_typeof t = SmtType.Bool) :
    ∃ b, __smtx_model_eval M t = SmtValue.Boolean b :=
  smt_model_eval_bool_is_boolean M hM t hTy

theorem model_eval_bvand_eq' (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bvand a b) =
      __smtx_model_eval_bvand (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

theorem model_eval_bvor_eq' (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bvor a b) =
      __smtx_model_eval_bvor (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

theorem model_eval_bvxor_eq' (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bvxor a b) =
      __smtx_model_eval_bvxor (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-! ## Typing at size 1 -/

theorem bv_op_1_eq_one {T : SmtType} (h : __smtx_typeof_bv_op_1 T = SmtType.BitVec 1) :
    T = SmtType.BitVec 1 := by
  cases T <;> simp_all [__smtx_typeof_bv_op_1]

theorem bv_op_2_eq_one {T U : SmtType} (h : __smtx_typeof_bv_op_2 T U = SmtType.BitVec 1) :
    T = SmtType.BitVec 1 ∧ U = SmtType.BitVec 1 := by
  cases T <;> cases U <;>
    simp_all [__smtx_typeof_bv_op_2, native_ite, native_nateq, SmtEval.native_nateq]
  split at h <;> simp_all

theorem bv_op_2_ret_ne_none {T U V : SmtType}
    (h : __smtx_typeof_bv_op_2_ret T U V ≠ SmtType.None) :
    ∃ w, T = SmtType.BitVec w ∧ U = SmtType.BitVec w := by
  cases T <;> cases U <;>
    simp_all [__smtx_typeof_bv_op_2_ret, native_ite, native_nateq, SmtEval.native_nateq]

theorem ite_type_eq {C T U R : SmtType} (h : __smtx_typeof_ite C T U = R)
    (hR : R ≠ SmtType.None) :
    C = SmtType.Bool ∧ T = R ∧ U = R := by
  cases C <;> simp_all [__smtx_typeof_ite, native_ite, native_Teq]
  split at h <;> simp_all

theorem eq_type_bool {T U : SmtType} (hT : T ≠ SmtType.None) (hTU : T = U) :
    __smtx_typeof_eq T U = SmtType.Bool := by
  subst hTU
  exact (RuleProofs.typeof_eq_eq_bool_iff T T).2 ⟨hT, rfl⟩

/-! ## Helpers -/

theorem ne_stuck_of_translation {t : Term} (h : RuleProofs.eo_has_smt_translation t) :
    t ≠ Term.Stuck := by
  intro hs
  subst hs
  exact h rfl

theorem translation_of_type {t : Term} {T : SmtType}
    (h : __smtx_typeof (__eo_to_smt t) = T) (hT : T ≠ SmtType.None) :
    RuleProofs.eo_has_smt_translation t := by
  unfold RuleProofs.eo_has_smt_translation
  rw [h]
  exact hT

theorem mk_apply_eq {f x : Term} (h : __eo_mk_apply f x ≠ Term.Stuck) :
    __eo_mk_apply f x = Term.Apply f x :=
  eo_mk_apply_eq_of_ne_stuck f x (eo_mk_apply_left_ne_stuck_of_ne_stuck f x h)
    (eo_mk_apply_right_ne_stuck_of_ne_stuck f x h)

theorem mk_apply_left_ne {f x : Term} (h : __eo_mk_apply f x ≠ Term.Stuck) :
    f ≠ Term.Stuck :=
  eo_mk_apply_left_ne_stuck_of_ne_stuck f x h

theorem eo_cons_eq {f e a : Term} (h : __eo_cons f e a ≠ Term.Stuck) :
    __eo_cons f e a = Term.Apply (Term.Apply f e) a := by
  have hc := eo_requires_arg_eq_of_ne_stuck (x := __eo_is_list f a)
    (y := Term.Boolean true) (z := Term.Apply (Term.Apply f e) a) (by simpa [__eo_cons] using h)
  simp [__eo_cons, __eo_requires, hc, native_ite, native_teq, native_not, SmtEval.native_not]

/-- SMT equality between a Boolean and another value is `true` only if they are equal. -/
theorem rel_boolean_left {x : Bool} {v : SmtValue}
    (h : RuleProofs.smt_value_rel (SmtValue.Boolean x) v) : v = SmtValue.Boolean x := by
  unfold RuleProofs.smt_value_rel at h
  simp [__smtx_model_eval_eq, native_veq] at h
  exact h.symm

theorem not_arg {x : Term}
    (h : RuleProofs.eo_has_smt_translation (Term.Apply (Term.UOp UserOp.not) x)) :
    RuleProofs.eo_has_smt_translation x :=
  SpineArgsSupport.spine_args_have_smt_translation (Term.UOp UserOp.not) [x]
    SpineArgsSupport.SpineArgsHead.not h x (by simp)

theorem bin_args {op : UserOp} {x y : Term}
    (hHead : SpineArgsSupport.SpineArgsHead (Term.UOp op) 2)
    (h : RuleProofs.eo_has_smt_translation (Term.Apply (Term.Apply (Term.UOp op) x) y)) :
    RuleProofs.eo_has_smt_translation x ∧ RuleProofs.eo_has_smt_translation y := by
  have hs := SpineArgsSupport.spine_args_have_smt_translation (Term.UOp op) [x, y] hHead h
  exact ⟨hs x (by simp), hs y (by simp)⟩

theorem ite_args {c x y : Term}
    (h : RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.ite) c) x) y)) :
    RuleProofs.eo_has_smt_translation c ∧ RuleProofs.eo_has_smt_translation x ∧
      RuleProofs.eo_has_smt_translation y := by
  have hs := SpineArgsSupport.spine_args_have_smt_translation (Term.UOp UserOp.ite) [c, x, y]
    SpineArgsSupport.SpineArgsHead.ite h
  exact ⟨hs c (by simp), hs x (by simp), hs y (by simp)⟩

/-! ## Nils of the bit-vector operators -/

/-- `X` is `Stuck` or a bit-vector literal. -/
def StuckOrBin (X : Term) : Prop := X = Term.Stuck ∨ ∃ w x, X = Term.Binary w x

theorem to_bin_shape (m : Term) : StuckOrBin (__eo_to_bin m (Term.Numeral 0)) := by
  cases m with
  | Numeral w =>
      simp only [__eo_to_bin, __eo_mk_binary, native_ite]
      split
      · split
        · exact Or.inr ⟨_, _, rfl⟩
        · exact Or.inl rfl
      · exact Or.inl rfl
  | _ => exact Or.inl rfl

theorem not_shape {X : Term} (h : StuckOrBin X) : StuckOrBin (__eo_not X) := by
  rcases h with rfl | ⟨w, x, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨w, _, rfl⟩

theorem nil_bvand_eq (T : Term) (hT : T ≠ Term.Stuck) :
    __eo_nil (Term.UOp UserOp.bvand) T = __eo_nil_bvand T := by
  cases T <;> first | rfl | exact absurd rfl hT

theorem nil_bvor_eq (T : Term) (hT : T ≠ Term.Stuck) :
    __eo_nil (Term.UOp UserOp.bvor) T = __eo_nil_bvor T := by
  cases T <;> first | rfl | exact absurd rfl hT

theorem nil_bvxor_eq (T : Term) (hT : T ≠ Term.Stuck) :
    __eo_nil (Term.UOp UserOp.bvxor) T = __eo_nil_bvxor T := by
  cases T <;> first | rfl | exact absurd rfl hT

theorem nil_bvand_shape (T : Term) : StuckOrBin (__eo_nil (Term.UOp UserOp.bvand) T) := by
  by_cases hT : T = Term.Stuck
  · subst hT; exact Or.inl rfl
  rw [nil_bvand_eq T hT]
  unfold __eo_nil_bvand
  split
  · exact not_shape (to_bin_shape _)
  · exact Or.inl rfl

theorem nil_bvor_shape (T : Term) : StuckOrBin (__eo_nil (Term.UOp UserOp.bvor) T) := by
  by_cases hT : T = Term.Stuck
  · subst hT; exact Or.inl rfl
  rw [nil_bvor_eq T hT]
  unfold __eo_nil_bvor
  split
  · exact to_bin_shape _
  · exact Or.inl rfl

theorem nil_bvxor_shape (T : Term) : StuckOrBin (__eo_nil (Term.UOp UserOp.bvxor) T) := by
  by_cases hT : T = Term.Stuck
  · subst hT; exact Or.inl rfl
  rw [nil_bvxor_eq T hT]
  unfold __eo_nil_bvxor
  split
  · exact to_bin_shape _
  · exact Or.inl rfl

theorem binary_type_one {w x : native_Int}
    (h : __smtx_typeof (__eo_to_smt (Term.Binary w x)) = SmtType.BitVec 1) : w = 1 := by
  change __smtx_typeof (SmtTerm.Binary w x) = _ at h
  rw [typeof_binary_eq] at h
  cases hc : native_and (native_zleq 0 w) (native_zeq x (native_mod_total x (native_int_pow2 w))) <;>
    simp [native_ite, hc] at h
  simp [SmtEval.native_and, SmtEval.native_zleq] at hc
  have key : ∀ v : Int, 0 ≤ v → Int.toNat v = 1 → v = 1 := by
    intro v hv hv1; omega
  exact key w hc.1 (by simpa [native_int_to_nat, SmtEval.native_int_to_nat] using h)

theorem nil_bvand_one (x : native_Int) :
    __eo_nil (Term.UOp UserOp.bvand) (__eo_typeof (Term.Binary 1 x)) = Term.Binary 1 1 := by
  rfl
theorem nil_bvor_one (x : native_Int) :
    __eo_nil (Term.UOp UserOp.bvor) (__eo_typeof (Term.Binary 1 x)) = Term.Binary 1 0 := by
  rfl
theorem nil_bvxor_one (x : native_Int) :
    __eo_nil (Term.UOp UserOp.bvxor) (__eo_typeof (Term.Binary 1 x)) = Term.Binary 1 0 := by
  rfl

theorem typeof_stuck_none : __smtx_typeof (__eo_to_smt Term.Stuck) = SmtType.None := rfl

/-- A bit-vector of size 1 that is the nil of `bvand` is `#b1`. -/
theorem nil_bvand_val {a : Term}
    (hNil : a = __eo_nil (Term.UOp UserOp.bvand) (__eo_typeof a))
    (hTy : __smtx_typeof (__eo_to_smt a) = SmtType.BitVec 1) : a = Term.Binary 1 1 := by
  have hShape := nil_bvand_shape (__eo_typeof a)
  rw [← hNil] at hShape
  rcases hShape with rfl | ⟨w, x, rfl⟩
  · rw [typeof_stuck_none] at hTy; cases hTy
  · have hw := binary_type_one hTy
    subst hw
    rw [nil_bvand_one] at hNil
    exact hNil

/-- A bit-vector of size 1 that is the nil of `bvor` is `#b0`. -/
theorem nil_bvor_val {a : Term}
    (hNil : a = __eo_nil (Term.UOp UserOp.bvor) (__eo_typeof a))
    (hTy : __smtx_typeof (__eo_to_smt a) = SmtType.BitVec 1) : a = Term.Binary 1 0 := by
  have hShape := nil_bvor_shape (__eo_typeof a)
  rw [← hNil] at hShape
  rcases hShape with rfl | ⟨w, x, rfl⟩
  · rw [typeof_stuck_none] at hTy; cases hTy
  · have hw := binary_type_one hTy
    subst hw
    rw [nil_bvor_one] at hNil
    exact hNil

/-- A bit-vector of size 1 that is the nil of `bvxor` is `#b0`. -/
theorem nil_bvxor_val {a : Term}
    (hNil : a = __eo_nil (Term.UOp UserOp.bvxor) (__eo_typeof a))
    (hTy : __smtx_typeof (__eo_to_smt a) = SmtType.BitVec 1) : a = Term.Binary 1 0 := by
  have hShape := nil_bvxor_shape (__eo_typeof a)
  rw [← hNil] at hShape
  rcases hShape with rfl | ⟨w, x, rfl⟩
  · rw [typeof_stuck_none] at hTy; cases hTy
  · have hw := binary_type_one hTy
    subst hw
    rw [nil_bvxor_one] at hNil
    exact hNil

/-- An application is not the nil of a bit-vector operator. -/
theorem apply_ne_nil {g x y T : Term} {op : UserOp}
    (hShape : StuckOrBin (__eo_nil (Term.UOp op) T)) :
    Term.Apply g x ≠ __eo_nil (Term.UOp op) T ∧ Term.Apply (Term.Apply g x) y ≠ __eo_nil (Term.UOp op) T := by
  rcases hShape with h | ⟨w, v, h⟩ <;> rw [h] <;> exact ⟨by simp, by simp⟩

theorem nary_l1_eq {bf f a : Term} (hbf : bf ≠ Term.Stuck) (hf : f ≠ Term.Stuck)
    (ha : a ≠ Term.Stuck) :
    __eo_l_1___bv_to_bool_nary bf f a =
      __eo_requires a (__eo_nil bf (__eo_typeof a)) (__eo_nil f Term.Bool) := by
  rw [__eo_l_1___bv_to_bool_nary.eq_def]
  split <;> simp_all

/-! ## The goals of the induction -/

/-- `r` is a Boolean term that holds iff the bit-vector `a` of size 1 is `#b1`. -/
def TermSpec (a r : Term) : Prop :=
  __smtx_typeof (__eo_to_smt r) = SmtType.Bool ∧
    ∀ M, model_wf M →
      __smtx_model_eval M (__eo_to_smt r) =
        __smtx_model_eval_eq (__smtx_model_eval M (__eo_to_smt a)) (SmtValue.Binary 1 1)

def LiftGoal (t : Term) : Prop :=
  RuleProofs.eo_has_smt_translation t →
    RuleProofs.eo_has_smt_translation (__bv_to_bool_lift t) →
    EqValid t (__bv_to_bool_lift t)

def TermGoal (a : Term) : Prop :=
  __smtx_typeof (__eo_to_smt a) = SmtType.BitVec 1 →
    RuleProofs.eo_has_smt_translation (__bv_to_bool_term a) →
    TermSpec a (__bv_to_bool_term a)

def NaryGoal (bf f a : Term) : Prop :=
  __smtx_typeof (__eo_to_smt a) = SmtType.BitVec 1 →
    RuleProofs.eo_has_smt_translation (__bv_to_bool_nary bf f a) →
    TermSpec a (__bv_to_bool_nary bf f a)

def XorGoal (a : Term) : Prop :=
  __smtx_typeof (__eo_to_smt a) = SmtType.BitVec 1 →
  ∀ ac, __smtx_typeof (__eo_to_smt ac) = SmtType.Bool →
    RuleProofs.eo_has_smt_translation (__bv_to_bool_xor a ac) →
    __smtx_typeof (__eo_to_smt (__bv_to_bool_xor a ac)) = SmtType.Bool ∧
    ∀ M, model_wf M →
      __smtx_model_eval M (__eo_to_smt (__bv_to_bool_xor a ac)) =
        __smtx_model_eval_xor (__smtx_model_eval M (__eo_to_smt ac))
          (__smtx_model_eval_eq (__smtx_model_eval M (__eo_to_smt a)) (SmtValue.Binary 1 1))

/-- The induction hypotheses for the terms smaller than `t`. -/
structure IH (t : Term) : Prop where
  lift : ∀ x, sizeOf x < sizeOf t → LiftGoal x
  term : ∀ x, sizeOf x < sizeOf t → TermGoal x
  bvand : ∀ x, sizeOf x < sizeOf t →
    NaryGoal (Term.UOp UserOp.bvand) (Term.UOp UserOp.and) x
  bvor : ∀ x, sizeOf x < sizeOf t →
    NaryGoal (Term.UOp UserOp.bvor) (Term.UOp UserOp.or) x
  xor : ∀ x, sizeOf x < sizeOf t → XorGoal x

theorem requires_eq {x y z : Term} (h : __eo_requires x y z ≠ Term.Stuck) :
    __eo_requires x y z = z := by
  have hxy := eo_requires_arg_eq_of_ne_stuck h
  subst hxy
  by_cases hx : x = Term.Stuck
  · subst hx
    exact absurd (by simp [__eo_requires, native_ite, native_teq, native_not,
      SmtEval.native_not]) h
  · simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not, hx]

theorem xor_acc_translatable_lt :
    ∀ (n : Nat) (a ac : Term), sizeOf a < n →
      RuleProofs.eo_has_smt_translation (__bv_to_bool_xor a ac) →
      RuleProofs.eo_has_smt_translation ac
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, a, ac, hn, h => by
      generalize hr : __bv_to_bool_xor a ac = r at h
      have hNe := ne_stuck_of_translation h
      rw [__bv_to_bool_xor.eq_def] at hr
      split at hr
      · exact absurd hr.symm hNe
      · exact absurd hr.symm hNe
      · rename_i _ _ a1 a2 _
        subst hr
        have hAcc := xor_acc_translatable_lt n a2 _ (by simp at hn; omega) h
        rw [mk_apply_eq (ne_stuck_of_translation hAcc)] at hAcc
        exact (bin_args SpineArgsSupport.SpineArgsHead.xor hAcc).1
      · subst hr
        rw [requires_eq hNe] at h
        exact h

/-- The accumulator of `$bv_to_bool_xor` is translatable if its result is. -/
theorem xor_acc_translatable (a ac : Term)
    (h : RuleProofs.eo_has_smt_translation (__bv_to_bool_xor a ac)) :
    RuleProofs.eo_has_smt_translation ac :=
  xor_acc_translatable_lt (sizeOf a + 1) a ac (Nat.lt_succ_self _) h

/-! ## `$bv_to_bool_term` -/

theorem termGoal_step (a : Term) (ih : IH a) : TermGoal a := by
  intro hTy hRTrans
  generalize hr : __bv_to_bool_term a = r at hRTrans ⊢
  have hRNe := ne_stuck_of_translation hRTrans
  rw [__bv_to_bool_term.eq_def] at hr
  split at hr
  · -- Stuck
    exact absurd hr.symm hRNe
  · -- #b1
    subst hr
    refine ⟨rfl, fun M _ => rfl⟩
  · -- #b0
    subst hr
    refine ⟨rfl, fun M _ => rfl⟩
  · -- ite
    rename_i c a1 a3
    subst hr
    rw [mk_apply_eq hRNe] at hRTrans ⊢
    have h2 := mk_apply_left_ne hRNe
    rw [mk_apply_eq h2] at hRTrans ⊢
    have h1 := mk_apply_left_ne h2
    rw [mk_apply_eq h1] at hRTrans ⊢
    rcases ite_args hRTrans with ⟨hTc', hT1, hT3⟩
    have hTyIte : __smtx_typeof_ite (__smtx_typeof (__eo_to_smt c))
        (__smtx_typeof (__eo_to_smt a1)) (__smtx_typeof (__eo_to_smt a3)) =
        SmtType.BitVec 1 := by
      rw [← typeof_ite_eq]; exact hTy
    rcases ite_type_eq hTyIte (by simp) with ⟨hTyC, hTy1, hTy3⟩
    have hLift := ih.lift c (by simp <;> omega) (translation_of_type hTyC (by simp)) hTc'
    rcases (eqValid_iff _ _).1 hLift with ⟨⟨_, hTyLift⟩, hRelC⟩
    rcases ih.term a1 (by simp <;> omega) hTy1 hT1 with ⟨hTyR1, hEvR1⟩
    rcases ih.term a3 (by simp <;> omega) hTy3 hT3 with ⟨hTyR3, hEvR3⟩
    refine ⟨?_, fun M hM => ?_⟩
    · change __smtx_typeof (SmtTerm.ite _ _ _) = _
      rw [typeof_ite_eq, ← hTyLift, hTyC, hTyR1, hTyR3]
      rfl
    · change __smtx_model_eval M (SmtTerm.ite _ _ _) =
        __smtx_model_eval_eq (__smtx_model_eval M (SmtTerm.ite _ _ _)) _
      rw [RuleProofs.model_eval_ite_eq, RuleProofs.model_eval_ite_eq, hEvR1 M hM,
        hEvR3 M hM]
      rcases eval_bool_of_type M hM _ hTyC with ⟨bc, hbc⟩
      have hLc := rel_boolean_left (hbc ▸ hRelC M hM)
      rw [hbc, hLc]
      cases bc <;> rfl
  · -- bvnot
    rename_i a1
    subst hr
    rw [mk_apply_eq hRNe] at hRTrans ⊢
    have hT1 := not_arg hRTrans
    have hTy1 : __smtx_typeof (__eo_to_smt a1) = SmtType.BitVec 1 := by
      have h : __smtx_typeof (SmtTerm.bvnot (__eo_to_smt a1)) = SmtType.BitVec 1 := hTy
      rw [typeof_bvnot_eq] at h
      exact bv_op_1_eq_one h
    rcases ih.term a1 (by simp <;> omega) hTy1 hT1 with ⟨hTyR1, hEvR1⟩
    refine ⟨?_, fun M hM => ?_⟩
    · change __smtx_typeof (SmtTerm.not _) = _
      rw [typeof_not_eq, hTyR1]
      rfl
    · change __smtx_model_eval M (SmtTerm.not _) =
        __smtx_model_eval_eq (__smtx_model_eval M (SmtTerm.bvnot _)) _
      rw [RuleProofs.model_eval_not_eq, model_eval_bvnot_eq, hEvR1 M hM]
      rcases eval_bitVal_of_type M hM _ hTy1 with ⟨b, hb⟩
      rw [hb, eval_eq_bitVal_one, bvnot_bitVal, eval_eq_bitVal_one]
      cases b <;> rfl
  · -- bvand
    rename_i a1 a2
    subst hr
    rw [eo_cons_eq hRNe] at hRTrans ⊢
    rcases bin_args SpineArgsSupport.SpineArgsHead.and hRTrans with ⟨hT1, hT2⟩
    have hTyAB : __smtx_typeof_bv_op_2 (__smtx_typeof (__eo_to_smt a1))
        (__smtx_typeof (__eo_to_smt a2)) = SmtType.BitVec 1 := by
      rw [← typeof_bvand_eq]; exact hTy
    rcases bv_op_2_eq_one hTyAB with ⟨hTy1, hTy2⟩
    rcases ih.term a1 (by simp <;> omega) hTy1 hT1 with ⟨hTyR1, hEvR1⟩
    rcases ih.bvand a2 (by simp <;> omega) hTy2 hT2 with ⟨hTyR2, hEvR2⟩
    refine ⟨?_, fun M hM => ?_⟩
    · change __smtx_typeof (SmtTerm.and _ _) = _
      rw [typeof_and_eq, hTyR1, hTyR2]
      rfl
    · change __smtx_model_eval M (SmtTerm.and _ _) =
        __smtx_model_eval_eq (__smtx_model_eval M (SmtTerm.bvand _ _)) _
      rw [RuleProofs.model_eval_and_eq, model_eval_bvand_eq', hEvR1 M hM, hEvR2 M hM]
      rcases eval_bitVal_of_type M hM _ hTy1 with ⟨b1, hb1⟩
      rcases eval_bitVal_of_type M hM _ hTy2 with ⟨b2, hb2⟩
      rw [hb1, hb2, eval_eq_bitVal_one, eval_eq_bitVal_one, bvand_bitVal,
        eval_eq_bitVal_one]
      cases b1 <;> cases b2 <;> rfl
  · -- bvor
    rename_i a1 a2
    subst hr
    rw [eo_cons_eq hRNe] at hRTrans ⊢
    rcases bin_args SpineArgsSupport.SpineArgsHead.or hRTrans with ⟨hT1, hT2⟩
    have hTyAB : __smtx_typeof_bv_op_2 (__smtx_typeof (__eo_to_smt a1))
        (__smtx_typeof (__eo_to_smt a2)) = SmtType.BitVec 1 := by
      rw [← typeof_bvor_eq]; exact hTy
    rcases bv_op_2_eq_one hTyAB with ⟨hTy1, hTy2⟩
    rcases ih.term a1 (by simp <;> omega) hTy1 hT1 with ⟨hTyR1, hEvR1⟩
    rcases ih.bvor a2 (by simp <;> omega) hTy2 hT2 with ⟨hTyR2, hEvR2⟩
    refine ⟨?_, fun M hM => ?_⟩
    · change __smtx_typeof (SmtTerm.or _ _) = _
      rw [typeof_or_eq, hTyR1, hTyR2]
      rfl
    · change __smtx_model_eval M (SmtTerm.or _ _) =
        __smtx_model_eval_eq (__smtx_model_eval M (SmtTerm.bvor _ _)) _
      rw [RuleProofs.model_eval_or_eq, model_eval_bvor_eq', hEvR1 M hM, hEvR2 M hM]
      rcases eval_bitVal_of_type M hM _ hTy1 with ⟨b1, hb1⟩
      rcases eval_bitVal_of_type M hM _ hTy2 with ⟨b2, hb2⟩
      rw [hb1, hb2, eval_eq_bitVal_one, eval_eq_bitVal_one, bvor_bitVal,
        eval_eq_bitVal_one]
      cases b1 <;> cases b2 <;> rfl
  · -- bvxor
    rename_i a1 a2
    subst hr
    have hT1 := xor_acc_translatable _ _ hRTrans
    have hTyAB : __smtx_typeof_bv_op_2 (__smtx_typeof (__eo_to_smt a1))
        (__smtx_typeof (__eo_to_smt a2)) = SmtType.BitVec 1 := by
      rw [← typeof_bvxor_eq]; exact hTy
    rcases bv_op_2_eq_one hTyAB with ⟨hTy1, hTy2⟩
    rcases ih.term a1 (by simp <;> omega) hTy1 hT1 with ⟨hTyR1, hEvR1⟩
    rcases ih.xor a2 (by simp <;> omega) hTy2 _ hTyR1 hRTrans with ⟨hTyX, hEvX⟩
    refine ⟨hTyX, fun M hM => ?_⟩
    rw [hEvX M hM, hEvR1 M hM]
    change _ = __smtx_model_eval_eq (__smtx_model_eval M (SmtTerm.bvxor _ _)) _
    rw [model_eval_bvxor_eq']
    rcases eval_bitVal_of_type M hM _ hTy1 with ⟨b1, hb1⟩
    rcases eval_bitVal_of_type M hM _ hTy2 with ⟨b2, hb2⟩
    rw [hb1, hb2, eval_eq_bitVal_one, eval_eq_bitVal_one, bvxor_bitVal,
      eval_eq_bitVal_one]
    cases b1 <;> cases b2 <;> rfl
  · -- bvcomp
    rename_i x y
    subst hr
    have hTyC : __smtx_typeof_bv_op_2_ret (__smtx_typeof (__eo_to_smt x))
        (__smtx_typeof (__eo_to_smt y)) (SmtType.BitVec (native_nat_succ native_nat_zero)) =
        SmtType.BitVec 1 := by
      rw [← typeof_bvcomp_eq]; exact hTy
    rcases bv_op_2_ret_ne_none (hTyC ▸ (by simp : SmtType.BitVec 1 ≠ SmtType.None))
      with ⟨w, hTx, hTy'⟩
    refine ⟨?_, fun M hM => ?_⟩
    · change __smtx_typeof (SmtTerm.eq _ _) = _
      rw [typeof_eq_eq, hTx, hTy']
      exact eq_type_bool (by simp) rfl
    · change __smtx_model_eval M (SmtTerm.eq _ _) =
        __smtx_model_eval_eq (__smtx_model_eval M (SmtTerm.bvcomp _ _)) _
      rw [RuleProofs.model_eval_eq_eq, model_eval_bvcomp_eq]
      rcases smt_eval_binary_of_smt_type_bitvec M hM _ w hTx with ⟨px, hpx, _⟩
      rw [hpx]
      by_cases hxy : SmtValue.Binary (native_nat_to_int w) px =
          __smtx_model_eval M (__eo_to_smt y)
      · rw [← hxy]
        simp [__smtx_model_eval_bvcomp, __smtx_model_eval_eq, __smtx_model_eval_ite,
          native_veq]
      · simp [__smtx_model_eval_bvcomp, __smtx_model_eval_eq, __smtx_model_eval_ite,
          native_veq, hxy]
  · -- otherwise, (= a #b1)
    subst hr
    refine ⟨?_, fun M _ => rfl⟩
    change __smtx_typeof (SmtTerm.eq (__eo_to_smt a) (SmtTerm.Binary 1 1)) = SmtType.Bool
    rw [typeof_eq_eq, hTy]
    exact eq_type_bool (by simp) rfl

/-! ## `$bv_to_bool_nary` and `$bv_to_bool_xor` -/

theorem eo_eq_self (t : Term) (h : t ≠ Term.Stuck) : __eo_eq t t = Term.Boolean true := by
  cases t <;> first | exact absurd rfl h | simp [__eo_eq, native_teq]

theorem eo_eq_ne (t g : Term) (ht : t ≠ Term.Stuck) (hg : g ≠ t) :
    __eo_eq t g = Term.Stuck ∨ __eo_eq t g = Term.Boolean false := by
  by_cases hgs : g = Term.Stuck
  · subst hgs; left; cases t <;> rfl
  · right
    rw [__eo_eq.eq_def]
    split
    · exact absurd rfl ht
    · exact absurd rfl hgs
    · simp [native_teq, hg]

/-- The step of `$bv_to_bool_nary` for `bvand`. -/
theorem naryGoal_bvand_step (a : Term)
    (ihTerm : ∀ x, sizeOf x < sizeOf a → TermGoal x)
    (ihNary : ∀ x, sizeOf x < sizeOf a →
      NaryGoal (Term.UOp UserOp.bvand) (Term.UOp UserOp.and) x) :
    NaryGoal (Term.UOp UserOp.bvand) (Term.UOp UserOp.and) a := by
  intro hTy hRTrans
  generalize hr : __bv_to_bool_nary (Term.UOp UserOp.bvand) (Term.UOp UserOp.and) a = r
    at hRTrans ⊢
  have hRNe := ne_stuck_of_translation hRTrans
  rw [__bv_to_bool_nary.eq_def] at hr
  split at hr
  · exact absurd hr.symm hRNe
  · exact absurd hr.symm hRNe
  · exact absurd hr.symm hRNe
  · rename_i _ _ _ g a1 a2 _ _
    by_cases hg : g = Term.UOp UserOp.bvand
    · subst hg
      rw [eo_eq_self _ (by simp)] at hr
      simp only [__eo_ite, native_ite, native_teq, decide_true] at hr
      subst hr
      rw [eo_cons_eq hRNe] at hRTrans ⊢
      rcases bin_args SpineArgsSupport.SpineArgsHead.and hRTrans with ⟨hT1, hT2⟩
      have hTyAB : __smtx_typeof_bv_op_2 (__smtx_typeof (__eo_to_smt a1))
          (__smtx_typeof (__eo_to_smt a2)) = SmtType.BitVec 1 := by
        rw [← typeof_bvand_eq]; exact hTy
      rcases bv_op_2_eq_one hTyAB with ⟨hTy1, hTy2⟩
      rcases ihTerm a1 (by simp <;> omega) hTy1 hT1 with ⟨hTyR1, hEvR1⟩
      rcases ihNary a2 (by simp <;> omega) hTy2 hT2 with ⟨hTyR2, hEvR2⟩
      refine ⟨?_, fun M hM => ?_⟩
      · change __smtx_typeof (SmtTerm.and _ _) = _
        rw [typeof_and_eq, hTyR1, hTyR2]
        rfl
      · change __smtx_model_eval M (SmtTerm.and _ _) =
          __smtx_model_eval_eq (__smtx_model_eval M (SmtTerm.bvand _ _)) _
        rw [RuleProofs.model_eval_and_eq, model_eval_bvand_eq', hEvR1 M hM, hEvR2 M hM]
        rcases eval_bitVal_of_type M hM _ hTy1 with ⟨b1, hb1⟩
        rcases eval_bitVal_of_type M hM _ hTy2 with ⟨b2, hb2⟩
        rw [hb1, hb2, eval_eq_bitVal_one, eval_eq_bitVal_one, bvand_bitVal,
          eval_eq_bitVal_one]
        cases b1 <;> cases b2 <;> rfl
    · rcases eo_eq_ne (Term.UOp UserOp.bvand) g (by simp) hg with hE | hE <;>
        rw [hE] at hr <;> simp only [__eo_ite, native_ite, native_teq] at hr
      · simp at hr; exact absurd hr.symm hRNe
      · simp at hr
        subst hr
        rw [nary_l1_eq (by simp) (by simp) (by simp)] at hRNe
        have hEqNil := eo_requires_arg_eq_of_ne_stuck hRNe
        exact absurd hEqNil (apply_ne_nil (nil_bvand_shape _)).2
  · rename_i a' _ _ _ _ _ _ _
    subst hr
    have haNe : a' ≠ Term.Stuck := ne_stuck_of_translation (translation_of_type hTy (by simp))
    rw [nary_l1_eq (by simp) (by simp) haNe] at hRNe hRTrans ⊢
    have hEqNil := eo_requires_arg_eq_of_ne_stuck hRNe
    rw [requires_eq hRNe] at hRTrans ⊢
    have ha := nil_bvand_val hEqNil hTy
    subst ha
    exact ⟨rfl, fun M _ => rfl⟩

/-- The step of `$bv_to_bool_nary` for `bvor`. -/
theorem naryGoal_bvor_step (a : Term)
    (ihTerm : ∀ x, sizeOf x < sizeOf a → TermGoal x)
    (ihNary : ∀ x, sizeOf x < sizeOf a →
      NaryGoal (Term.UOp UserOp.bvor) (Term.UOp UserOp.or) x) :
    NaryGoal (Term.UOp UserOp.bvor) (Term.UOp UserOp.or) a := by
  intro hTy hRTrans
  generalize hr : __bv_to_bool_nary (Term.UOp UserOp.bvor) (Term.UOp UserOp.or) a = r
    at hRTrans ⊢
  have hRNe := ne_stuck_of_translation hRTrans
  rw [__bv_to_bool_nary.eq_def] at hr
  split at hr
  · exact absurd hr.symm hRNe
  · exact absurd hr.symm hRNe
  · exact absurd hr.symm hRNe
  · rename_i _ _ _ g a1 a2 _ _
    by_cases hg : g = Term.UOp UserOp.bvor
    · subst hg
      rw [eo_eq_self _ (by simp)] at hr
      simp only [__eo_ite, native_ite, native_teq, decide_true] at hr
      subst hr
      rw [eo_cons_eq hRNe] at hRTrans ⊢
      rcases bin_args SpineArgsSupport.SpineArgsHead.or hRTrans with ⟨hT1, hT2⟩
      have hTyAB : __smtx_typeof_bv_op_2 (__smtx_typeof (__eo_to_smt a1))
          (__smtx_typeof (__eo_to_smt a2)) = SmtType.BitVec 1 := by
        rw [← typeof_bvor_eq]; exact hTy
      rcases bv_op_2_eq_one hTyAB with ⟨hTy1, hTy2⟩
      rcases ihTerm a1 (by simp <;> omega) hTy1 hT1 with ⟨hTyR1, hEvR1⟩
      rcases ihNary a2 (by simp <;> omega) hTy2 hT2 with ⟨hTyR2, hEvR2⟩
      refine ⟨?_, fun M hM => ?_⟩
      · change __smtx_typeof (SmtTerm.or _ _) = _
        rw [typeof_or_eq, hTyR1, hTyR2]
        rfl
      · change __smtx_model_eval M (SmtTerm.or _ _) =
          __smtx_model_eval_eq (__smtx_model_eval M (SmtTerm.bvor _ _)) _
        rw [RuleProofs.model_eval_or_eq, model_eval_bvor_eq', hEvR1 M hM, hEvR2 M hM]
        rcases eval_bitVal_of_type M hM _ hTy1 with ⟨b1, hb1⟩
        rcases eval_bitVal_of_type M hM _ hTy2 with ⟨b2, hb2⟩
        rw [hb1, hb2, eval_eq_bitVal_one, eval_eq_bitVal_one, bvor_bitVal,
          eval_eq_bitVal_one]
        cases b1 <;> cases b2 <;> rfl
    · rcases eo_eq_ne (Term.UOp UserOp.bvor) g (by simp) hg with hE | hE <;>
        rw [hE] at hr <;> simp only [__eo_ite, native_ite, native_teq] at hr
      · simp at hr; exact absurd hr.symm hRNe
      · simp at hr
        subst hr
        rw [nary_l1_eq (by simp) (by simp) (by simp)] at hRNe
        have hEqNil := eo_requires_arg_eq_of_ne_stuck hRNe
        exact absurd hEqNil (apply_ne_nil (nil_bvor_shape _)).2
  · rename_i a' _ _ _ _ _ _ _
    subst hr
    have haNe : a' ≠ Term.Stuck := ne_stuck_of_translation (translation_of_type hTy (by simp))
    rw [nary_l1_eq (by simp) (by simp) haNe] at hRNe hRTrans ⊢
    have hEqNil := eo_requires_arg_eq_of_ne_stuck hRNe
    rw [requires_eq hRNe] at hRTrans ⊢
    have ha := nil_bvor_val hEqNil hTy
    subst ha
    exact ⟨rfl, fun M _ => rfl⟩

/-- The step of `$bv_to_bool_xor`. -/
theorem xorGoal_step (a : Term)
    (ihTerm : ∀ x, sizeOf x < sizeOf a → TermGoal x)
    (ihXor : ∀ x, sizeOf x < sizeOf a → XorGoal x) :
    XorGoal a := by
  intro hTy ac hTyAc hRTrans
  generalize hr : __bv_to_bool_xor a ac = r at hRTrans ⊢
  have hRNe := ne_stuck_of_translation hRTrans
  rw [__bv_to_bool_xor.eq_def] at hr
  split at hr
  · exact absurd hr.symm hRNe
  · exact absurd hr.symm hRNe
  · rename_i _ _ a1 a2 _
    subst hr
    have hAcc := xor_acc_translatable _ _ hRTrans
    have hMk := mk_apply_eq (ne_stuck_of_translation hAcc)
    rw [hMk] at hAcc hRTrans ⊢
    have hT1 := (bin_args SpineArgsSupport.SpineArgsHead.xor hAcc).2
    have hTyAB : __smtx_typeof_bv_op_2 (__smtx_typeof (__eo_to_smt a1))
        (__smtx_typeof (__eo_to_smt a2)) = SmtType.BitVec 1 := by
      rw [← typeof_bvxor_eq]; exact hTy
    rcases bv_op_2_eq_one hTyAB with ⟨hTy1, hTy2⟩
    rcases ihTerm a1 (by simp <;> omega) hTy1 hT1 with ⟨hTyR1, hEvR1⟩
    have hTyAcc' : __smtx_typeof (__eo_to_smt
        (Term.Apply (Term.Apply (Term.UOp UserOp.xor) ac) (__bv_to_bool_term a1))) =
        SmtType.Bool := by
      change __smtx_typeof (SmtTerm.xor _ _) = _
      rw [typeof_xor_eq, hTyAc, hTyR1]
      rfl
    rcases ihXor a2 (by simp <;> omega) hTy2 _ hTyAcc' hRTrans with ⟨hTyX, hEvX⟩
    refine ⟨hTyX, fun M hM => ?_⟩
    rw [hEvX M hM]
    change __smtx_model_eval_xor (__smtx_model_eval M (SmtTerm.xor _ _)) _ =
      __smtx_model_eval_xor _
        (__smtx_model_eval_eq (__smtx_model_eval M (SmtTerm.bvxor _ _)) _)
    rw [RuleProofs.model_eval_xor_eq, hEvR1 M hM, model_eval_bvxor_eq']
    rcases eval_bool_of_type M hM _ hTyAc with ⟨bac, hbac⟩
    rcases eval_bitVal_of_type M hM _ hTy1 with ⟨b1, hb1⟩
    rcases eval_bitVal_of_type M hM _ hTy2 with ⟨b2, hb2⟩
    rw [hbac, hb1, hb2, eval_eq_bitVal_one, eval_eq_bitVal_one, bvxor_bitVal,
      eval_eq_bitVal_one]
    cases bac <;> cases b1 <;> cases b2 <;> rfl
  · subst hr
    have hEqNil := eo_requires_arg_eq_of_ne_stuck hRNe
    rw [requires_eq hRNe] at hRTrans ⊢
    have ha := nil_bvxor_val hEqNil hTy
    subst ha
    refine ⟨hTyAc, fun M hM => ?_⟩
    rcases eval_bool_of_type M hM _ hTyAc with ⟨b, hb⟩
    rw [hb]
    cases b <;> rfl

/-! ## `$bv_to_bool_lift` -/

theorem eo_and_true {a b : Term} (h : __eo_and a b = Term.Boolean true) :
    a = Term.Boolean true ∧ b = Term.Boolean true := by
  unfold __eo_and at h
  split at h
  · simp [SmtEval.native_and] at h; simp [h]
  · exfalso
    simp only [__eo_requires, native_ite] at h
    split_ifs at h <;> cases h
  · cases h

theorem bv1_type : __eo_to_smt_type (Term.Apply (Term.UOp UserOp.BitVec) (Term.Numeral 1)) = SmtType.BitVec 1 := by
  rfl

theorem eq_bool_of_translation {x y : Term}
    (h : RuleProofs.eo_has_smt_translation (Term.Apply (Term.Apply (Term.UOp UserOp.eq) x) y)) :
    RuleProofs.eo_has_bool_type (Term.Apply (Term.Apply (Term.UOp UserOp.eq) x) y) := by
  unfold RuleProofs.eo_has_smt_translation at h
  unfold RuleProofs.eo_has_bool_type
  change __smtx_typeof (SmtTerm.eq _ _) ≠ _ at h
  change __smtx_typeof (SmtTerm.eq _ _) = _
  rw [typeof_eq_eq] at h ⊢
  unfold __smtx_typeof_eq __smtx_typeof_guard at h ⊢
  simp only [native_ite, native_Teq] at h ⊢
  by_cases h1 : __smtx_typeof (__eo_to_smt x) = SmtType.None <;>
    by_cases h2 : __smtx_typeof (__eo_to_smt x) = __smtx_typeof (__eo_to_smt y) <;>
      simp_all

theorem eo_ite_cases {c a b r : Term} (h : __eo_ite c a b = r) (hr : r ≠ Term.Stuck) :
    (c = Term.Boolean true ∧ a = r) ∨ (c = Term.Boolean false ∧ b = r) := by
  simp only [__eo_ite, native_ite, native_teq] at h
  by_cases h1 : c = Term.Boolean true
  · left; simp [h1] at h; exact ⟨h1, h⟩
  · by_cases h2 : c = Term.Boolean false
    · right; simp [h2] at h; exact ⟨h2, h⟩
    · simp [h1, h2] at h; exact absurd h.symm hr

/-! ## Application spines -/

theorem appSpineRev_foldl_lt : ∀ (n : Nat) (t : Term), sizeOf t < n →
    (appSpineRev t).2.reverse.foldl Term.Apply (appSpineRev t).1 = t
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, t, h => by
      cases t with
      | Apply f x =>
          simp only [appSpineRev, List.reverse_cons, List.foldl_append, List.foldl_cons,
            List.foldl_nil]
          rw [appSpineRev_foldl_lt n f (by simp at h; omega)]
      | _ => rfl

theorem appSpineRev_head_not_apply_lt : ∀ (n : Nat) (t : Term), sizeOf t < n →
    ∀ f x, (appSpineRev t).1 ≠ Term.Apply f x
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, t, h => by
      cases t with
      | Apply g y =>
          simp only [appSpineRev]
          exact appSpineRev_head_not_apply_lt n g (by simp at h; omega)
      | _ => intro f x h'; cases h'

theorem lift_of_not_apply {h : Term} (hA : ∀ f x, h ≠ Term.Apply f x) (hS : h ≠ Term.Stuck) :
    __bv_to_bool_lift h = h := by
  cases h <;> first | exact absurd rfl hS | exact absurd rfl (hA _ _) | rfl

theorem lift_apply_of_not_eq {F y : Term} (h : ∀ a, F ≠ Term.Apply (Term.UOp UserOp.eq) a) :
    __bv_to_bool_lift (Term.Apply F y) =
      __eo_mk_apply (__bv_to_bool_lift F) (__bv_to_bool_lift y) := by
  rw [__bv_to_bool_lift.eq_def]
  split
  · rename_i heq; cases heq
  · rename_i x z heq; cases heq; exact absurd rfl (h x)
  · rename_i f t _ heq; cases heq; rfl
  · rename_i heq; exact absurd rfl (heq _ _)

theorem foldl_ne_eq_app {h : Term} (hA : ∀ f x, h ≠ Term.Apply f x)
    (hE : h ≠ Term.UOp UserOp.eq) :
    ∀ (ys : List Term) (a : Term), ys.foldl Term.Apply h ≠ Term.Apply (Term.UOp UserOp.eq) a := by
  intro ys
  induction ys using List.reverseRecOn with
  | nil => intro a; exact hA _ _
  | append_singleton zs z _ =>
      intro a heq
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at heq
      injection heq with heq1 _
      cases zs using List.reverseRecOn with
      | nil => exact hE heq1
      | append_singleton ws w _ =>
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at heq1
          cases heq1

theorem lift_foldl {h : Term} (hA : ∀ f x, h ≠ Term.Apply f x) (hS : h ≠ Term.Stuck)
    (hE : h ≠ Term.UOp UserOp.eq) :
    ∀ xs : List Term, __bv_to_bool_lift (xs.foldl Term.Apply h) ≠ Term.Stuck →
      __bv_to_bool_lift (xs.foldl Term.Apply h) = (xs.map __bv_to_bool_lift).foldl Term.Apply h := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro _; exact lift_of_not_apply hA hS
  | append_singleton ys y ih =>
      intro hNe
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hNe ⊢
      rw [List.map_append, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      rw [lift_apply_of_not_eq (foldl_ne_eq_app hA hE ys)] at hNe ⊢
      have hF := eo_mk_apply_left_ne_stuck_of_ne_stuck _ _ hNe
      have hY := eo_mk_apply_right_ne_stuck_of_ne_stuck _ _ hNe
      rw [eo_mk_apply_eq_of_ne_stuck _ _ hF hY, ih hF]

theorem sizeOf_lt_foldl (h : Term) :
    ∀ (xs : List Term) (x : Term), x ∈ xs → sizeOf x < sizeOf (xs.foldl Term.Apply h) := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro x hx; cases hx
  | append_singleton ys y ih =>
      intro x hx
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases List.mem_append.1 hx with hx | hx
      · have := ih x hx; simp <;> omega
      · simp at hx; subst hx; simp <;> omega

theorem forall2_map_of_mem {R : Term → Term → Prop} {g : Term → Term} :
    ∀ xs : List Term, (∀ x ∈ xs, R x (g x)) → List.Forall₂ R xs (xs.map g)
  | [], _ => List.Forall₂.nil
  | x :: xs, h =>
      List.Forall₂.cons (h x (by simp)) (forall2_map_of_mem xs (fun y hy => h y (by simp [hy])))

/-! ## Facts about translations still to be proved -/

/-! ## Arguments of well-typed applications -/

abbrev Tr (t : Term) : Prop := RuleProofs.eo_has_smt_translation t

/-- A generic application: both the function and the argument are well typed. -/
theorem gen_args {F y : Term}
    (hGen : __eo_to_smt (Term.Apply F y) = SmtTerm.Apply (__eo_to_smt F) (__eo_to_smt y))
    (hSel : ∀ s d i j, __eo_to_smt F ≠ SmtTerm.DtSel s d i j)
    (hTest : ∀ s d i, __eo_to_smt F ≠ SmtTerm.DtTester s d i)
    (h : Tr (Term.Apply F y)) : Tr F ∧ Tr y := by
  unfold Tr RuleProofs.eo_has_smt_translation at h
  rw [hGen] at h
  exact apply_args_have_smt_translation_of_non_none
    (generic_apply_type_of_non_datatype_head hSel hTest) h

theorem gen_args_app {f z y : Term}
    (hGen : __eo_to_smt (Term.Apply (Term.Apply f z) y) =
      SmtTerm.Apply (__eo_to_smt (Term.Apply f z)) (__eo_to_smt y))
    (h : Tr (Term.Apply (Term.Apply f z) y)) : Tr (Term.Apply f z) ∧ Tr y :=
  gen_args hGen (fun s d i j => TranslationProofs.eo_to_smt_apply_ne_dt_sel _ _ s d i j)
    (fun s d i => TranslationProofs.eo_to_smt_apply_ne_dt_tester _ _ s d i) h

theorem args1 (h0 x : Term) (hA : ∀ f z, h0 ≠ Term.Apply f z)
    (hD : h0 ≠ Term.UOp UserOp.distinct) (h : Tr (Term.Apply h0 x)) : Tr x := by
  have hs := supported_preservation_term_of_non_none _ h
  cases h0
  case UOp op =>
    cases op
    case distinct => exact absurd rfl hD
    case _at_bvsize => exact bvsize_arg_has_smt_translation_of_has_smt_translation h
    case bvredor => exact bvredor_arg_has_smt_translation_of_has_smt_translation h
    case int_ispow2 => exact int_ispow2_arg_has_smt_translation_of_has_smt_translation h
    case set_is_empty => exact set_is_empty_arg_has_smt_translation_of_has_smt_translation h
    case set_is_singleton =>
      exact set_is_singleton_arg_has_smt_translation_of_has_smt_translation h
    all_goals (cases hs <;> assumption)
  case UOp1 op i => exact apply_uop1_arg_has_smt_translation_of_has_smt_translation h
  case UOp2 op i j => exact apply_uop2_arg_has_smt_translation_of_has_smt_translation h
  case UOp3 op i j k => exact apply_uop3_arg_has_smt_translation_of_has_smt_translation h
  case DtSel s d i j => exact apply_dt_sel_arg_has_smt_translation_of_has_smt_translation h
  case Apply f z => exact absurd rfl (hA f z)
  case DtCons s d i =>
    refine (gen_args rfl ?_ ?_ h).2 <;> intros <;>
      (cases hR : __eo_to_smt_reserved_datatype_name s <;>
        simp [__eo_to_smt, native_ite, hR])
  case Var name T =>
    refine (gen_args rfl ?_ ?_ h).2 <;> intros <;> (cases name <;> simp [__eo_to_smt])
  all_goals (cases hs <;> assumption)

/-- Heads whose first argument is a list. -/
abbrev NotListHead (h0 : Term) : Prop :=
  h0 ≠ Term.UOp UserOp.forall ∧ h0 ≠ Term.UOp UserOp.exists ∧
    h0 ≠ Term.UOp UserOp.lambda ∧ h0 ≠ Term.UOp UserOp.distinct

theorem args2 (h0 x1 x2 : Term) (hA : ∀ f z, h0 ≠ Term.Apply f z) (hS : NotListHead h0)
    (h : Tr (Term.Apply (Term.Apply h0 x1) x2)) : Tr x1 ∧ Tr x2 := by
  by_cases hGen : __eo_to_smt (Term.Apply (Term.Apply h0 x1) x2) =
      SmtTerm.Apply (__eo_to_smt (Term.Apply h0 x1)) (__eo_to_smt x2)
  · rcases gen_args_app hGen h with ⟨hF, hY⟩
    exact ⟨args1 h0 x1 hA hS.2.2.2 hF, hY⟩
  have hs := supported_preservation_term_of_non_none _ h
  cases h0
  case UOp op =>
    cases op
    case «forall» => exact absurd rfl hS.1
    case «exists» => exact absurd rfl hS.2.1
    case lambda => exact absurd rfl hS.2.2.1
    case eq => exact bin_args SpineArgsSupport.SpineArgsHead.eq h
    case xor => exact bin_args SpineArgsSupport.SpineArgsHead.xor h
    case _at_array_deq_diff =>
      exact array_deq_diff_args_have_smt_translation_of_has_smt_translation h
    case _at_from_bools => exact from_bools_args_have_smt_translation_of_has_smt_translation h
    case _at_sets_deq_diff =>
      exact sets_deq_diff_args_have_smt_translation_of_has_smt_translation h
    case _at_strings_itos_result =>
      exact strings_itos_result_args_have_smt_translation_of_has_smt_translation h
    case _at_strings_num_occur =>
      exact strings_num_occur_args_have_smt_translation_of_has_smt_translation h
    case _at_strings_num_occur_re =>
      exact strings_num_occur_re_args_have_smt_translation_of_has_smt_translation h
    case _at_strings_stoi_result =>
      exact strings_stoi_result_args_have_smt_translation_of_has_smt_translation h
    case bvsltbv => exact bvsltbv_args_have_smt_translation_of_has_smt_translation h
    case bvultbv => exact bvultbv_args_have_smt_translation_of_has_smt_translation h
    case set_insert => exact set_insert_args_have_smt_translation_of_non_none h
    case tuple => exact tuple_args_have_smt_translation_of_has_smt_translation h
    all_goals first
      | exact (hGen rfl).elim
      | (cases hs <;> (constructor <;> assumption))
  case UOp1 op i =>
    cases op
    case update => exact (update_index_sel_and_args_have_smt_translation h).2
    case tuple_update => exact (tuple_update_index_nat_valid_and_args_have_smt_translation h).2
    all_goals first
      | exact (hGen rfl).elim
      | (cases hs <;> (constructor <;> assumption))
  all_goals first
    | exact (hGen rfl).elim
    | exact absurd rfl (hA _ _)
    | (cases hs <;> (constructor <;> assumption))

theorem args3 (h0 x1 x2 x3 : Term) (hA : ∀ f z, h0 ≠ Term.Apply f z) (hS : NotListHead h0)
    (h : Tr (Term.Apply (Term.Apply (Term.Apply h0 x1) x2) x3)) : Tr x1 ∧ Tr x2 ∧ Tr x3 := by
  by_cases hGen : __eo_to_smt (Term.Apply (Term.Apply (Term.Apply h0 x1) x2) x3) =
      SmtTerm.Apply (__eo_to_smt (Term.Apply (Term.Apply h0 x1) x2)) (__eo_to_smt x3)
  · rcases gen_args_app hGen h with ⟨hF, hY⟩
    rcases args2 h0 x1 x2 hA hS hF with ⟨h1, h2⟩
    exact ⟨h1, h2, hY⟩
  have hs := supported_preservation_term_of_non_none _ h
  cases h0
  case UOp op =>
    cases op
    case «forall» => exact absurd rfl hS.1
    case «exists» => exact absurd rfl hS.2.1
    case lambda => exact absurd rfl hS.2.2.1
    case ite => exact ite_args h
    case bvite => exact bvite_args_have_smt_translation_of_has_smt_translation h
    all_goals first
      | exact (hGen rfl).elim
      | (cases hs <;> (refine ⟨?_, ?_, ?_⟩ <;> assumption))
  all_goals first
    | exact (hGen rfl).elim
    | exact absurd rfl (hA _ _)
    | (cases hs <;> (refine ⟨?_, ?_, ?_⟩ <;> assumption))

theorem args4 (h0 x1 x2 x3 x4 : Term) (hA : ∀ f z, h0 ≠ Term.Apply f z) (hS : NotListHead h0)
    (h : Tr (Term.Apply (Term.Apply (Term.Apply (Term.Apply h0 x1) x2) x3) x4)) :
    Tr x1 ∧ Tr x2 ∧ Tr x3 ∧ Tr x4 := by
  by_cases hGen : __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.Apply h0 x1) x2) x3) x4) =
      SmtTerm.Apply (__eo_to_smt (Term.Apply (Term.Apply (Term.Apply h0 x1) x2) x3))
        (__eo_to_smt x4)
  · rcases gen_args_app hGen h with ⟨hF, hY⟩
    rcases args3 h0 x1 x2 x3 hA hS hF with ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3, hY⟩
  have hs := supported_preservation_term_of_non_none _ h
  cases h0
  case UOp op =>
    cases op
    case «forall» => exact absurd rfl hS.1
    case «exists» => exact absurd rfl hS.2.1
    case lambda => exact absurd rfl hS.2.2.1
    case _at_strings_replace_all_result =>
      exact strings_replace_all_result_args_have_smt_translation_of_has_smt_translation h
    case _at_strings_replace_re_all_result =>
      exact strings_replace_re_all_result_args_have_smt_translation_of_has_smt_translation h
    all_goals first
      | exact (hGen rfl).elim
      | (cases hs <;> (refine ⟨?_, ?_, ?_, ?_⟩ <;> assumption))
  all_goals first
    | exact (hGen rfl).elim
    | exact absurd rfl (hA _ _)
    | (cases hs <;> (refine ⟨?_, ?_, ?_, ?_⟩ <;> assumption))


/-- No arm of the translation looks five applications deep. -/
theorem tr_apply5 (W a b c d y : Term) :
    __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.Apply (Term.Apply W a) b) c) d) y) =
      SmtTerm.Apply (__eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.Apply W a) b) c) d))
        (__eo_to_smt y) := rfl

theorem foldl_shape4 (h : Term) : ∀ ys : List Term, 4 ≤ ys.length →
    ∃ W a b c d, ys.foldl Term.Apply h =
      Term.Apply (Term.Apply (Term.Apply (Term.Apply W a) b) c) d := by
  intro ys hLen
  match hr : ys.reverse with
  | d :: c :: b :: a :: ws =>
      have hys : ys = ws.reverse ++ [a, b, c, d] := by
        rw [← List.reverse_reverse ys, hr]; simp
      refine ⟨ws.reverse.foldl Term.Apply h, a, b, c, d, ?_⟩
      rw [hys]; simp [List.foldl_append]
  | [] => simp at hr; subst hr; simp at hLen
  | [_] => have := congrArg List.length hr; simp at this; omega
  | [_, _] => have := congrArg List.length hr; simp at this; omega
  | [_, _, _] => have := congrArg List.length hr; simp at this; omega

theorem spine_args_lt : ∀ (n : Nat) (xs : List Term) (h : Term), xs.length < n →
    (∀ f z, h ≠ Term.Apply f z) → NotListHead h → Tr (xs.foldl Term.Apply h) →
    ∀ x ∈ xs, Tr x
  | 0, _, _, hn, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, xs, h, hn, hA, hS, hT => by
      match xs with
      | [] => intro x hx; cases hx
      | [a] =>
          intro x hx; simp at hx; subst hx
          exact args1 h x hA hS.2.2.2 hT
      | [a, b] =>
          rcases args2 h a b hA hS hT with ⟨ha, hb⟩
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      | [a, b, c] =>
          rcases args3 h a b c hA hS hT with ⟨ha, hb, hc⟩
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
      | [a, b, c, d] =>
          rcases args4 h a b c d hA hS hT with ⟨ha, hb, hc, hd⟩
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
      | a :: b :: c :: d :: e :: rest =>
          have hNe : (a :: b :: c :: d :: e :: rest) ≠ [] := by simp
          have hSplit := (List.dropLast_append_getLast hNe).symm
          generalize hys : (a :: b :: c :: d :: e :: rest).dropLast = ys at hSplit
          generalize hy : (a :: b :: c :: d :: e :: rest).getLast hNe = y at hSplit
          have hLen : 4 ≤ ys.length := by rw [← hys]; simp
          rw [hSplit, List.foldl_append, List.foldl_cons, List.foldl_nil] at hT
          rcases foldl_shape4 h ys hLen with ⟨W, a', b', c', d', hW⟩
          rw [hW] at hT
          rcases gen_args_app (tr_apply5 W a' b' c' d' y) hT with ⟨hF, hY⟩
          rw [← hW] at hF
          have ih := spine_args_lt n ys h
            (by have := congrArg List.length hSplit; simp at this hn; omega) hA hS hF
          rw [hSplit]
          intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact ih x hx
          · simp at hx; subst hx; exact hY

/--
The arguments of a well-typed application spine are well typed, for every head
but the binders and `distinct`, whose first argument is a list. This extends
`SpineArgsSupport.spine_args_have_smt_translation` to all operators.
-/
theorem spine_args_translatable (h : Term) (xs : List Term)
    (hA : ∀ f x, h ≠ Term.Apply f x)
    (hSpecial : h ≠ Term.UOp UserOp.forall ∧ h ≠ Term.UOp UserOp.exists ∧
      h ≠ Term.UOp UserOp.lambda ∧ h ≠ Term.UOp UserOp.distinct)
    (hTrans : RuleProofs.eo_has_smt_translation (xs.foldl Term.Apply h)) :
    ∀ x ∈ xs, RuleProofs.eo_has_smt_translation x :=
  spine_args_lt (xs.length + 1) xs h (Nat.lt_succ_self _) hA hSpecial hTrans

/-! ## Degenerate spines -/

theorem appSpineRev_of_foldl {h : Term} (hA : ∀ f x, h ≠ Term.Apply f x) :
    ∀ xs : List Term, appSpineRev (xs.foldl Term.Apply h) = (h, xs.reverse) := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => cases h <;> first | rfl | exact absurd rfl (hA _ _)
  | append_singleton ys y ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [appSpineRev, ih]

/-- A spine headed by `Stuck` is lifted to `Stuck`. -/
theorem lift_foldl_stuck :
    ∀ xs : List Term, xs ≠ [] → __bv_to_bool_lift (xs.foldl Term.Apply Term.Stuck) = Term.Stuck := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro h; exact absurd rfl h
  | append_singleton ys y ih =>
      intro _
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        lift_apply_of_not_eq (foldl_ne_eq_app (h := Term.Stuck) (by intro f x h; cases h)
          (by simp) ys)]
      by_cases hys : ys = []
      · subst hys; rfl
      · rw [ih hys]; rfl

theorem eq_one_none (x : Term) :
    __smtx_typeof (__eo_to_smt (Term.Apply (Term.UOp UserOp.eq) x)) = SmtType.None := by
  rfl

theorem typeof_eq_bool_or_none (T U : SmtType) :
    __smtx_typeof_eq T U = SmtType.Bool ∨ __smtx_typeof_eq T U = SmtType.None := by
  unfold __smtx_typeof_eq __smtx_typeof_guard
  simp only [native_ite, native_Teq]
  by_cases h1 : T = SmtType.None <;> by_cases h2 : T = U <;> simp [h1, h2] <;>
    exact (Classical.em _).symm

theorem typeof_apply_bool_none (U : SmtType) (h : U = SmtType.Bool ∨ U = SmtType.None) (V : SmtType) :
    __smtx_typeof_apply U V = SmtType.None := by
  rcases h with rfl | rfl <;> rfl

theorem eq_spine_long_none : ∀ (n : Nat) (t : Term), sizeOf t < n →
    (appSpineRev t).1 = Term.UOp UserOp.eq → 3 ≤ (appSpineRev t).2.length →
    (∃ F Y, __eo_to_smt t = SmtTerm.Apply F Y) ∧ __smtx_typeof (__eo_to_smt t) = SmtType.None
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, t, hn, hHead, hLen => by
      cases t with
      | Apply t1 y =>
          cases t1 with
          | Apply t2 b =>
              cases t2 with
              | Apply t3 a =>
                  cases t3 with
                  | UOp op =>
                      simp [appSpineRev] at hHead
                      subst hHead
                      refine ⟨⟨_, _, rfl⟩, ?_⟩
                      change __smtx_typeof_apply (__smtx_typeof (SmtTerm.eq _ _)) _ = _
                      rw [typeof_eq_eq]
                      exact typeof_apply_bool_none _ (typeof_eq_bool_or_none _ _) _
                  | Apply t4 z =>
                      have ih := eq_spine_long_none n
                        (Term.Apply (Term.Apply (Term.Apply t4 z) a) b) (by simp at hn ⊢; omega)
                        (by simpa [appSpineRev] using hHead)
                        (by simp [appSpineRev] at hLen ⊢ <;> omega)
                      rcases ih with ⟨⟨F, Y, hFY⟩, hNone⟩
                      have hTr : __eo_to_smt
                          (Term.Apply (Term.Apply (Term.Apply (Term.Apply t4 z) a) b) y) =
                          SmtTerm.Apply (__eo_to_smt (Term.Apply (Term.Apply (Term.Apply t4 z) a) b))
                            (__eo_to_smt y) := by
                        cases t4 with
                        | UOp op =>
                            simp [appSpineRev] at hHead
                            subst hHead; rfl
                        | Apply _ _ => rfl
                        | _ => simp [appSpineRev] at hHead
                      refine ⟨⟨_, _, hTr⟩, ?_⟩
                      rw [hTr, hFY]
                      change __smtx_typeof_apply (__smtx_typeof (SmtTerm.Apply F Y)) _ = _
                      rw [← hFY, hNone]
                      rfl
                  | _ => simp [appSpineRev] at hHead
              | _ => simp [appSpineRev] at hLen
          | _ => simp [appSpineRev] at hLen
      | _ => simp [appSpineRev] at hLen

/-- An application of `=` to other than two arguments has no translation. -/
theorem eq_spine_untranslatable (xs : List Term) (hNe : xs ≠ []) (hLen : xs.length ≠ 2) :
    ¬ RuleProofs.eo_has_smt_translation (xs.foldl Term.Apply (Term.UOp UserOp.eq)) := by
  intro hT
  match xs, hNe, hLen with
  | [], h, _ => exact h rfl
  | [x], _, _ => exact hT (eq_one_none x)
  | [_, _], _, h => exact h rfl
  | x1 :: x2 :: x3 :: rest, _, _ =>
      have hSp := appSpineRev_of_foldl (h := Term.UOp UserOp.eq) (by intro f x h; cases h)
        (x1 :: x2 :: x3 :: rest)
      exact hT (eq_spine_long_none _ _ (Nat.lt_succ_self _) (by rw [hSp])
        (by rw [hSp]; simp)).2

/-! ## Binders -/

theorem typeof_apply_bool_none' (U : SmtType) (h : U = SmtType.Bool ∨ U = SmtType.None)
    (V : SmtType) : __smtx_typeof_apply U V = SmtType.None := by
  rcases h with rfl | rfl <;> rfl

/-- `op` applied to three or more arguments has type `None`, if its applications to two
arguments have type `Bool` or `None` and are translated by no special case. -/
theorem op_spine_long_none (op : UserOp)
    (h3 : ∀ a b c, __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp op) a) b) c) =
      SmtTerm.Apply (__eo_to_smt (Term.Apply (Term.Apply (Term.UOp op) a) b)) (__eo_to_smt c))
    (h4 : ∀ a b c d, __eo_to_smt
      (Term.Apply (Term.Apply (Term.Apply (Term.Apply (Term.UOp op) a) b) c) d) =
      SmtTerm.Apply (__eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp op) a) b) c))
        (__eo_to_smt d))
    (hTy2 : ∀ a b, __smtx_typeof (__eo_to_smt (Term.Apply (Term.Apply (Term.UOp op) a) b)) =
      SmtType.Bool ∨
      __smtx_typeof (__eo_to_smt (Term.Apply (Term.Apply (Term.UOp op) a) b)) = SmtType.None)
    (hSel2 : ∀ a b, (∀ s d i j, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp op) a) b) ≠
        SmtTerm.DtSel s d i j) ∧
      (∀ s d i, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp op) a) b) ≠
        SmtTerm.DtTester s d i)) :
    ∀ (n : Nat) (t : Term), sizeOf t < n →
    (appSpineRev t).1 = Term.UOp op → 3 ≤ (appSpineRev t).2.length →
    (∃ F Y, __eo_to_smt t = SmtTerm.Apply F Y) ∧ __smtx_typeof (__eo_to_smt t) = SmtType.None
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, t, hn, hHead, hLen => by
      cases t with
      | Apply t1 y =>
          cases t1 with
          | Apply t2 b =>
              cases t2 with
              | Apply t3 a =>
                  cases t3 with
                  | UOp op' =>
                      simp [appSpineRev] at hHead
                      subst hHead
                      refine ⟨⟨_, _, h3 a b y⟩, ?_⟩
                      rw [h3, generic_apply_type_of_non_datatype_head (hSel2 a b).1 (hSel2 a b).2]
                      exact typeof_apply_bool_none' _ (hTy2 a b) _
                  | Apply t4 z =>
                      have ih := op_spine_long_none op h3 h4 hTy2 hSel2 n
                        (Term.Apply (Term.Apply (Term.Apply t4 z) a) b) (by simp at hn ⊢; omega)
                        (by simpa [appSpineRev] using hHead)
                        (by simp [appSpineRev] at hLen ⊢ <;> omega)
                      rcases ih with ⟨⟨F, Y, hFY⟩, hNone⟩
                      have hTr : __eo_to_smt
                          (Term.Apply (Term.Apply (Term.Apply (Term.Apply t4 z) a) b) y) =
                          SmtTerm.Apply (__eo_to_smt (Term.Apply (Term.Apply (Term.Apply t4 z) a) b))
                            (__eo_to_smt y) := by
                        cases t4 with
                        | UOp op' =>
                            simp [appSpineRev] at hHead
                            subst hHead; exact h4 z a b y
                        | Apply _ _ => rfl
                        | _ => simp [appSpineRev] at hHead
                      refine ⟨⟨_, _, hTr⟩, ?_⟩
                      rw [hTr, hFY]
                      change __smtx_typeof_apply (__smtx_typeof (SmtTerm.Apply F Y)) _ = _
                      rw [← hFY, hNone]
                      rfl
                  | _ => simp [appSpineRev] at hHead
              | _ => simp [appSpineRev] at hLen
          | _ => simp [appSpineRev] at hLen
      | _ => simp [appSpineRev] at hLen

theorem forall_tr (a b : Term) (ha : a ≠ Term.__eo_List_nil) :
    __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.forall) a) b) =
      SmtTerm.not (__eo_to_smt_exists a (SmtTerm.not (__eo_to_smt b))) := by
  cases a <;> first | exact absurd rfl ha | rfl

theorem exists_tr (a b : Term) (ha : a ≠ Term.__eo_List_nil) :
    __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.exists) a) b) =
      __eo_to_smt_exists a (__eo_to_smt b) := by
  cases a <;> first | exact absurd rfl ha | rfl

theorem exists_rec_shape (a : Term) (B : SmtTerm) (ha : a ≠ Term.__eo_List_nil) :
    __eo_to_smt_exists a B = SmtTerm.None ∨
      ∃ s T C, __eo_to_smt_exists a B = SmtTerm.exists s T C := by
  rw [__eo_to_smt_exists.eq_def]
  split
  · exact absurd rfl ha
  · exact Or.inr ⟨_, _, _, rfl⟩
  · exact Or.inl rfl

theorem exists_type_bool_or_none (s : native_String) (T : SmtType) (C : SmtTerm) :
    __smtx_typeof (SmtTerm.exists s T C) = SmtType.Bool ∨
      __smtx_typeof (SmtTerm.exists s T C) = SmtType.None := by
  have h : __smtx_typeof (SmtTerm.exists s T C) = native_ite (native_Teq (__smtx_typeof C)
      SmtType.Bool) (__smtx_typeof_guard_wf T SmtType.Bool) SmtType.None := rfl
  rw [h]
  unfold __smtx_typeof_guard_wf
  simp only [native_ite, native_Teq]
  by_cases h1 : __smtx_typeof C = SmtType.Bool <;>
    by_cases h2 : __smtx_type_wf T = true <;> simp [h1, h2]

/-- Not a datatype selector or tester. -/
def NotSel (F : SmtTerm) : Prop :=
  (∀ s d i j, F ≠ SmtTerm.DtSel s d i j) ∧ (∀ s d i, F ≠ SmtTerm.DtTester s d i)

theorem notSel_none : NotSel SmtTerm.None := by
  constructor
  · intro s d i j h; cases h
  · intro s d i h; cases h

theorem notSel_not (X : SmtTerm) : NotSel (SmtTerm.not X) := by
  constructor
  · intro s d i j h; cases h
  · intro s d i h; cases h

theorem notSel_exists (s : native_String) (T : SmtType) (C : SmtTerm) :
    NotSel (SmtTerm.exists s T C) := by
  constructor
  · intro s d i j h; cases h
  · intro s d i h; cases h

theorem quant_facts (q : UserOp) (hq : q = UserOp.forall ∨ q = UserOp.exists) (a b : Term) :
    (__smtx_typeof (__eo_to_smt (Term.Apply (Term.Apply (Term.UOp q) a) b)) = SmtType.Bool ∨
      __smtx_typeof (__eo_to_smt (Term.Apply (Term.Apply (Term.UOp q) a) b)) = SmtType.None) ∧
    NotSel (__eo_to_smt (Term.Apply (Term.Apply (Term.UOp q) a) b)) := by
  by_cases ha : a = Term.__eo_List_nil
  · subst ha
    rcases hq with rfl | rfl
    · exact ⟨Or.inr rfl, notSel_none⟩
    · exact ⟨Or.inr rfl, notSel_none⟩
  rcases hq with rfl | rfl
  · rw [forall_tr a b ha]
    refine ⟨?_, notSel_not _⟩
    rw [typeof_not_eq]
    simp only [native_ite, native_Teq]
    by_cases h1 : __smtx_typeof (__eo_to_smt_exists a (__eo_to_smt b).not) = SmtType.Bool <;>
      simp [h1]
  · rw [exists_tr a b ha]
    rcases exists_rec_shape a (__eo_to_smt b) ha with h | ⟨s, T, C, h⟩ <;> rw [h]
    · exact ⟨Or.inr rfl, notSel_none⟩
    · exact ⟨exists_type_bool_or_none s T C, notSel_exists s T C⟩

theorem quant_h3 (q : UserOp) (hq : q = UserOp.forall ∨ q = UserOp.exists) (a b c : Term) :
    __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp q) a) b) c) =
      SmtTerm.Apply (__eo_to_smt (Term.Apply (Term.Apply (Term.UOp q) a) b)) (__eo_to_smt c) := by
  rcases hq with rfl | rfl <;> rfl

theorem quant_h4 (q : UserOp) (hq : q = UserOp.forall ∨ q = UserOp.exists) (a b c d : Term) :
    __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.Apply (Term.UOp q) a) b) c) d) =
      SmtTerm.Apply (__eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp q) a) b) c))
        (__eo_to_smt d) := by
  rcases hq with rfl | rfl <;> rfl

/-- A list of bound variables is not changed by lifting. -/
theorem lift_var_list {xs : Term} {vars : List EoVarKey} (h : EoVarEnv xs vars) :
    __bv_to_bool_lift xs = xs := by
  induction h with
  | nil => rfl
  | @cons s T env vars hEnv ih =>
      have hEnvNe : env ≠ Term.Stuck := by cases hEnv <;> simp
      rw [lift_apply_of_not_eq (by intro a h; cases h),
        lift_apply_of_not_eq (by intro a h; cases h), ih]
      rw [show __bv_to_bool_lift Term.__eo_List_cons = Term.__eo_List_cons from rfl,
        show __bv_to_bool_lift (Term.Var (Term.String s) T) = Term.Var (Term.String s) T from rfl]
      have hInner : __eo_mk_apply Term.__eo_List_cons (Term.Var (Term.String s) T) =
          Term.Apply Term.__eo_List_cons (Term.Var (Term.String s) T) := rfl
      rw [hInner, eo_mk_apply_eq_of_ne_stuck _ _ (by simp) hEnvNe]

theorem lamSpine_foldl (us body : Term) :
    ∀ rest : List Term, TranslationProofs.LamSpine
      (rest.foldl Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.lambda) us) body))
      us body rest.reverse := by
  intro rest
  induction rest using List.reverseRecOn with
  | nil => exact TranslationProofs.LamSpine.lam us body
  | append_singleton ys y ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.reverse_append]
      exact TranslationProofs.LamSpine.app y ih

/-- The quantifiers and `lambda`: their binder list is not lifted. -/
theorem liftGoal_binder (q : UserOp)
    (hq : q = UserOp.forall ∨ q = UserOp.exists ∨ q = UserOp.lambda)
    (xs : List Term) (ih : IH (xs.foldl Term.Apply (Term.UOp q))) :
    LiftGoal (xs.foldl Term.Apply (Term.UOp q)) := by
  intro hTrans hRTrans
  match xs, ih, hTrans, hRTrans with
  | [], _, hTrans, _ =>
      show EqValid (Term.UOp q) (__bv_to_bool_lift (Term.UOp q))
      rw [show __bv_to_bool_lift (Term.UOp q) = Term.UOp q from rfl]
      exact eqValid_refl hTrans
  | [vs], _, hTrans, _ =>
      exact absurd (by rcases hq with rfl | rfl | rfl <;> rfl) hTrans
  | vs :: F :: rest, ih, hTrans, hRTrans =>
      rcases hq with hq | hq | hq
      rotate_left 2
      · -- a lambda has no type
        subst hq
        exact absurd (TranslationProofs.LamSpine.smtx_typeof_none
          (lamSpine_foldl vs F rest)) hTrans
      all_goals
        have hq' : q = UserOp.forall ∨ q = UserOp.exists := by
          first | exact Or.inl hq | exact Or.inr hq
        cases rest with
        | cons a rest' =>
            exfalso
            have hSp := appSpineRev_of_foldl (h := Term.UOp q) (by intro f x h; cases h)
              (vs :: F :: a :: rest')
            exact hTrans (op_spine_long_none q (quant_h3 q hq') (quant_h4 q hq')
              (fun a b => (quant_facts q hq' a b).1) (fun a b => (quant_facts q hq' a b).2)
              _ _ (Nat.lt_succ_self _) (by rw [hSp]) (by rw [hSp]; simp)).2
        | nil =>
            have hEnv : ∃ vars, EoVarEnv vs vars := by
              rcases hq' with rfl | rfl
              · exact eo_var_env_of_forall_has_smt_translation hTrans
              · exact eo_var_env_of_exists_has_smt_translation hTrans
            rcases hEnv with ⟨vars, hEnv⟩
            have hVsNe : vs ≠ Term.Stuck := by cases hEnv <;> simp
            have hqne : ∀ a, Term.Apply (Term.UOp q) vs ≠ Term.Apply (Term.UOp UserOp.eq) a := by
              intro a h
              injection h with h1 _
              injection h1 with h2
              rcases hq' with rfl | rfl <;> cases h2
            have hLift : __bv_to_bool_lift (Term.Apply (Term.Apply (Term.UOp q) vs) F) =
                __eo_mk_apply (Term.Apply (Term.UOp q) vs) (__bv_to_bool_lift F) := by
              rw [lift_apply_of_not_eq hqne, lift_apply_of_not_eq (by intro a h; cases h),
                lift_var_list hEnv, show __bv_to_bool_lift (Term.UOp q) = Term.UOp q from rfl,
                eo_mk_apply_eq_of_ne_stuck _ _ (by simp) hVsNe]
            change RuleProofs.eo_has_smt_translation
              (__bv_to_bool_lift (Term.Apply (Term.Apply (Term.UOp q) vs) F)) at hRTrans
            change EqValid (Term.Apply (Term.Apply (Term.UOp q) vs) F)
              (__bv_to_bool_lift (Term.Apply (Term.Apply (Term.UOp q) vs) F))
            rw [hLift] at hRTrans ⊢
            have hMk := mk_apply_eq (ne_stuck_of_translation hRTrans)
            rw [hMk] at hRTrans ⊢
            have hBody : ∀ G, RuleProofs.eo_has_smt_translation
                (Term.Apply (Term.Apply (Term.UOp q) vs) G) →
                RuleProofs.eo_has_smt_translation G := by
              intro G hG
              rcases hq' with rfl | rfl
              · exact SubstituteTranslatabilitySupport.forall_body_has_smt_translation_of_has_smt_translation
                  vs G hG
              · exact SpineArgsSupport.exists_body_has_smt_translation_of_has_smt_translation
                  vs G hG
            have hVF := ih.lift F (by simp <;> omega) (hBody F hTrans) (hBody _ hRTrans)
            exact eqValid_spine (Term.Apply (Term.UOp q) vs) [F] [__bv_to_bool_lift F] hTrans
              (List.Forall₂.cons hVF List.Forall₂.nil)

/-! ## `distinct` -/

/-- Two typed lists whose elements have related values; their nils may differ. -/
inductive ListRelLift (M : SmtModel) : Term → Term → Prop
  | nil (T T' : Term) :
      ListRelLift M (Term.Apply (Term.UOp UserOp._at__at_TypedList_nil) T)
        (Term.Apply (Term.UOp UserOp._at__at_TypedList_nil) T')
  | cons {x y xs ys : Term} :
      RuleProofs.smt_value_rel (__smtx_model_eval M (__eo_to_smt x))
        (__smtx_model_eval M (__eo_to_smt y)) →
      ListRelLift M xs ys →
      ListRelLift M (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_TypedList_cons) x) xs)
        (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_TypedList_cons) y) ys)

theorem listRelLift_pairs (M : SmtModel) {sx sy : SmtTerm}
    (hs : RuleProofs.smt_value_rel (__smtx_model_eval M sx) (__smtx_model_eval M sy)) :
    ∀ {xs ys : Term}, ListRelLift M xs ys →
      RuleProofs.smt_value_rel (__smtx_model_eval M (__eo_to_smt_distinct_pairs sx xs))
        (__smtx_model_eval M (__eo_to_smt_distinct_pairs sy ys)) := by
  intro xs ys h
  induction h with
  | nil T T' => exact RuleProofs.smt_value_rel_refl _
  | @cons x y xs ys hxy _ ih =>
      change RuleProofs.smt_value_rel
        (__smtx_model_eval M (SmtTerm.and (SmtTerm.not (SmtTerm.eq sx (__eo_to_smt x)))
          (__eo_to_smt_distinct_pairs sx xs)))
        (__smtx_model_eval M (SmtTerm.and (SmtTerm.not (SmtTerm.eq sy (__eo_to_smt y)))
          (__eo_to_smt_distinct_pairs sy ys)))
      rw [RuleProofs.model_eval_and_eq, RuleProofs.model_eval_and_eq]
      apply smt_value_rel_model_eval_and_of_rel
      · rw [RuleProofs.model_eval_not_eq, RuleProofs.model_eval_not_eq,
          smtx_model_eval_eq_term_eq, smtx_model_eval_eq_term_eq]
        apply smt_value_rel_model_eval_not_of_rel
        exact smt_value_rel_model_eval_eq_congr _ _ _ _ hs hxy
      · exact ih

theorem listRelLift_distinct (M : SmtModel) :
    ∀ {xs ys : Term}, ListRelLift M xs ys →
      RuleProofs.smt_value_rel (__smtx_model_eval M (__eo_to_smt_distinct xs))
        (__smtx_model_eval M (__eo_to_smt_distinct ys)) := by
  intro xs ys h
  induction h with
  | nil T T' => exact RuleProofs.smt_value_rel_refl _
  | @cons x y xs ys hxy hTail ih =>
      change RuleProofs.smt_value_rel
        (__smtx_model_eval M (SmtTerm.and (__eo_to_smt_distinct_pairs (__eo_to_smt x) xs)
          (__eo_to_smt_distinct xs)))
        (__smtx_model_eval M (SmtTerm.and (__eo_to_smt_distinct_pairs (__eo_to_smt y) ys)
          (__eo_to_smt_distinct ys)))
      rw [RuleProofs.model_eval_and_eq, RuleProofs.model_eval_and_eq]
      apply smt_value_rel_model_eval_and_of_rel
      · exact listRelLift_pairs M hxy hTail
      · exact ih

theorem elem_type_ne_none_of_distinct {L : Term}
    (h : RuleProofs.eo_has_smt_translation (Term.Apply (Term.UOp UserOp.distinct) L)) :
    __eo_to_smt_typed_list_elem_type L ≠ SmtType.None := by
  intro hNone
  apply h
  change __smtx_typeof (native_ite (native_Teq (__eo_to_smt_typed_list_elem_type L)
    SmtType.None) SmtTerm.None (__eo_to_smt_distinct L)) = SmtType.None
  simp [hNone, native_ite, native_Teq, TranslationProofs.smtx_typeof_none]

theorem elem_type_cons {x xs : Term}
    (h : __eo_to_smt_typed_list_elem_type
      (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_TypedList_cons) x) xs) ≠ SmtType.None) :
    __smtx_typeof (__eo_to_smt x) ≠ SmtType.None ∧
      __eo_to_smt_typed_list_elem_type xs ≠ SmtType.None := by
  change native_ite (native_Teq (__smtx_typeof (__eo_to_smt x))
    (__eo_to_smt_typed_list_elem_type xs)) (__smtx_typeof (__eo_to_smt x)) SmtType.None ≠ _ at h
  simp only [native_ite, native_Teq] at h
  by_cases h1 : __smtx_typeof (__eo_to_smt x) = __eo_to_smt_typed_list_elem_type xs
  · simp [h1] at h; exact ⟨h1 ▸ h, h⟩
  · simp [h1] at h

theorem elem_type_stuck : __eo_to_smt_typed_list_elem_type Term.Stuck = SmtType.None := rfl

theorem notSel_and (A B : SmtTerm) : NotSel (SmtTerm.and A B) :=
  ⟨(by intro s d i j h; cases h), (by intro s d i h; cases h)⟩
theorem notSel_bool (b : Bool) : NotSel (SmtTerm.Boolean b) :=
  ⟨(by intro s d i j h; cases h), (by intro s d i h; cases h)⟩

theorem distinct_facts (a : Term) :
    (__smtx_typeof (__eo_to_smt (Term.Apply (Term.UOp UserOp.distinct) a)) = SmtType.Bool ∨
      __smtx_typeof (__eo_to_smt (Term.Apply (Term.UOp UserOp.distinct) a)) = SmtType.None) ∧
    NotSel (__eo_to_smt (Term.Apply (Term.UOp UserOp.distinct) a)) := by
  have htr : __eo_to_smt (Term.Apply (Term.UOp UserOp.distinct) a) =
      native_ite (native_Teq (__eo_to_smt_typed_list_elem_type a) SmtType.None)
        SmtTerm.None (__eo_to_smt_distinct a) := rfl
  rw [htr]
  by_cases hE : __eo_to_smt_typed_list_elem_type a = SmtType.None
  · have hT : native_Teq (__eo_to_smt_typed_list_elem_type a) SmtType.None = true := by
      simp [native_Teq, hE]
    rw [hT]
    exact ⟨Or.inr rfl, notSel_none⟩
  · have hT : native_Teq (__eo_to_smt_typed_list_elem_type a) SmtType.None = false := by
      simp [native_Teq, hE]
    rw [hT]
    change (__smtx_typeof (__eo_to_smt_distinct a) = SmtType.Bool ∨
      __smtx_typeof (__eo_to_smt_distinct a) = SmtType.None) ∧ NotSel (__eo_to_smt_distinct a)
    rw [__eo_to_smt_distinct.eq_def]
    split
    · refine ⟨?_, notSel_and _ _⟩
      rw [typeof_and_eq]
      simp only [native_ite, native_Teq]
      rename_i x xs
      by_cases h1 : __smtx_typeof (__eo_to_smt_distinct_pairs (__eo_to_smt x) xs) = SmtType.Bool <;>
        by_cases h2 : __smtx_typeof (__eo_to_smt_distinct xs) = SmtType.Bool <;> simp [h1, h2]
    · exact ⟨Or.inl rfl, notSel_bool true⟩
    · exact ⟨Or.inr rfl, notSel_none⟩

theorem distinct_spine_long_none : ∀ (n : Nat) (t : Term), sizeOf t < n →
    (appSpineRev t).1 = Term.UOp UserOp.distinct → 2 ≤ (appSpineRev t).2.length →
    (∃ F Y, __eo_to_smt t = SmtTerm.Apply F Y) ∧ __smtx_typeof (__eo_to_smt t) = SmtType.None
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, t, hn, hHead, hLen => by
      cases t with
      | Apply t1 y =>
          cases t1 with
          | Apply t2 b =>
              cases t2 with
              | UOp op =>
                  simp [appSpineRev] at hHead
                  subst hHead
                  have hTr : __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.distinct) b) y) =
                      SmtTerm.Apply (__eo_to_smt (Term.Apply (Term.UOp UserOp.distinct) b))
                        (__eo_to_smt y) := rfl
                  refine ⟨⟨_, _, hTr⟩, ?_⟩
                  rw [hTr, generic_apply_type_of_non_datatype_head (distinct_facts b).2.1
                    (distinct_facts b).2.2]
                  rcases (distinct_facts b).1 with h | h <;> rw [h] <;> rfl
              | Apply t3 a =>
                  have ih := distinct_spine_long_none n (Term.Apply (Term.Apply t3 a) b)
                    (by simp at hn ⊢; omega) (by simpa [appSpineRev] using hHead)
                    (by simp [appSpineRev] at hLen ⊢ <;> omega)
                  rcases ih with ⟨⟨F, Y, hFY⟩, hNone⟩
                  have hTr : __eo_to_smt (Term.Apply (Term.Apply (Term.Apply t3 a) b) y) =
                      SmtTerm.Apply (__eo_to_smt (Term.Apply (Term.Apply t3 a) b))
                        (__eo_to_smt y) := by
                    cases t3 with
                    | UOp op =>
                        simp [appSpineRev] at hHead
                        subst hHead; rfl
                    | Apply t4 z =>
                        cases t4 with
                        | UOp op =>
                            simp [appSpineRev] at hHead
                            subst hHead; rfl
                        | Apply _ _ => rfl
                        | _ => simp [appSpineRev] at hHead
                    | _ => simp [appSpineRev] at hHead
                  refine ⟨⟨_, _, hTr⟩, ?_⟩
                  rw [hTr, hFY]
                  change __smtx_typeof_apply (__smtx_typeof (SmtTerm.Apply F Y)) _ = _
                  rw [← hFY, hNone]
                  rfl
              | _ => simp [appSpineRev] at hHead
          | _ => simp [appSpineRev] at hLen
      | _ => simp [appSpineRev] at hLen

/-- Lifting a typed list keeps its elements related. -/
theorem distinct_list_rel (t : Term) (ih : IH t) :
    ∀ (n : Nat) (L : Term), sizeOf L < n → sizeOf L < sizeOf t →
      __eo_to_smt_typed_list_elem_type L ≠ SmtType.None →
      __eo_to_smt_typed_list_elem_type (__bv_to_bool_lift L) ≠ SmtType.None →
      ∀ M, model_wf M → ListRelLift M L (__bv_to_bool_lift L)
  | 0, _, hn, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, L, hn, hSize, hElem, hElemL, M, hM => by
      generalize hE : __eo_to_smt_typed_list_elem_type L = E at hElem
      rw [__eo_to_smt_typed_list_elem_type.eq_def] at hE
      split at hE
      · -- the nil of the list
        rename_i T
        have hLift : __bv_to_bool_lift (Term.Apply (Term.UOp UserOp._at__at_TypedList_nil) T) =
            __eo_mk_apply (Term.UOp UserOp._at__at_TypedList_nil) (__bv_to_bool_lift T) := by
          rw [lift_apply_of_not_eq (by intro a h; cases h)]; rfl
        have hNe : __bv_to_bool_lift (Term.Apply (Term.UOp UserOp._at__at_TypedList_nil) T) ≠
            Term.Stuck := by
          intro h; rw [h] at hElemL; exact hElemL rfl
        rw [hLift] at hNe ⊢
        rw [mk_apply_eq hNe]
        exact ListRelLift.nil T _
      · -- an element and the rest of the list
        rename_i x xs
        have hElem' : __eo_to_smt_typed_list_elem_type
            (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_TypedList_cons) x) xs) ≠
            SmtType.None := by
          intro h
          apply hElem
          rw [← hE]
          change __eo_to_smt_typed_list_elem_type
            (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_TypedList_cons) x) xs) = _ at h
          rw [__eo_to_smt_typed_list_elem_type.eq_def] at h
          exact h
        have hLift : __bv_to_bool_lift
            (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_TypedList_cons) x) xs) =
            __eo_mk_apply (__eo_mk_apply (Term.UOp UserOp._at__at_TypedList_cons)
              (__bv_to_bool_lift x)) (__bv_to_bool_lift xs) := by
          rw [lift_apply_of_not_eq (by intro a h; injection h with h1 _; cases h1),
            lift_apply_of_not_eq (by intro a h; cases h)]
          rfl
        have hNe : __bv_to_bool_lift
            (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_TypedList_cons) x) xs) ≠
            Term.Stuck := by
          intro h; rw [h] at hElemL; exact hElemL rfl
        rw [hLift] at hNe hElemL ⊢
        have hInner := mk_apply_left_ne hNe
        rw [mk_apply_eq hNe] at hElemL ⊢
        rw [mk_apply_eq hInner] at hElemL ⊢
        rcases elem_type_cons hElem' with ⟨hX, hXs⟩
        rcases elem_type_cons hElemL with ⟨hLX, hLXs⟩
        have hV := ih.lift x (by simp at hSize ⊢; omega) hX hLX
        exact ListRelLift.cons (((eqValid_iff _ _).1 hV).2 M hM)
          (distinct_list_rel t ih n xs (by simp at hn ⊢; omega) (by simp at hSize ⊢; omega)
            hXs hLXs M hM)
      · exact absurd hE.symm hElem

/-- `distinct`: its argument is a list, whose elements are lifted. -/
theorem liftGoal_distinct (xs : List Term)
    (ih : IH (xs.foldl Term.Apply (Term.UOp UserOp.distinct))) :
    LiftGoal (xs.foldl Term.Apply (Term.UOp UserOp.distinct)) := by
  intro hTrans hRTrans
  match xs, ih, hTrans, hRTrans with
  | [], _, hTrans, _ =>
      show EqValid (Term.UOp UserOp.distinct) (__bv_to_bool_lift (Term.UOp UserOp.distinct))
      rw [show __bv_to_bool_lift (Term.UOp UserOp.distinct) = Term.UOp UserOp.distinct from rfl]
      exact eqValid_refl hTrans
  | [L], ih, hTrans, hRTrans =>
      change RuleProofs.eo_has_smt_translation (Term.Apply (Term.UOp UserOp.distinct) L) at hTrans
      change RuleProofs.eo_has_smt_translation
        (__bv_to_bool_lift (Term.Apply (Term.UOp UserOp.distinct) L)) at hRTrans
      change EqValid (Term.Apply (Term.UOp UserOp.distinct) L)
        (__bv_to_bool_lift (Term.Apply (Term.UOp UserOp.distinct) L))
      have hLift : __bv_to_bool_lift (Term.Apply (Term.UOp UserOp.distinct) L) =
          __eo_mk_apply (Term.UOp UserOp.distinct) (__bv_to_bool_lift L) := by
        rw [lift_apply_of_not_eq (by intro a h; cases h)]; rfl
      rw [hLift] at hRTrans ⊢
      have hMk := mk_apply_eq (ne_stuck_of_translation hRTrans)
      rw [hMk] at hRTrans ⊢
      have hBool : __smtx_typeof (__eo_to_smt (Term.Apply (Term.UOp UserOp.distinct) L)) =
          SmtType.Bool := distinct_has_bool_type_of_translation L hTrans
      have hBoolL : __smtx_typeof (__eo_to_smt
          (Term.Apply (Term.UOp UserOp.distinct) (__bv_to_bool_lift L))) = SmtType.Bool :=
        distinct_has_bool_type_of_translation _ hRTrans
      refine (eqValid_iff _ _).2 ⟨⟨?_, ?_⟩, fun M hM => ?_⟩
      · rw [hBool]; simp
      · rw [hBool, hBoolL]
      · rw [eo_to_smt_distinct_eq_of_translation L hTrans,
          eo_to_smt_distinct_eq_of_translation _ hRTrans]
        exact listRelLift_distinct M (distinct_list_rel _ ih _ L (Nat.lt_succ_self _)
          (by simp <;> omega) (elem_type_ne_none_of_distinct hTrans)
          (elem_type_ne_none_of_distinct hRTrans) M hM)
  | L :: a :: rest, _, hTrans, _ =>
      exfalso
      have hSp := appSpineRev_of_foldl (h := Term.UOp UserOp.distinct) (by intro f x h; cases h)
        (L :: a :: rest)
      exact hTrans (distinct_spine_long_none _ _ (Nat.lt_succ_self _) (by rw [hSp])
        (by rw [hSp]; simp)).2

/-! ## The generic case -/

/--
The generic case of `$bv_to_bool_lift`: an application `(f x)` that is not an
equality is lifted argument by argument, so it keeps its value by congruence.
-/
theorem liftGoal_apply (f x : Term) (ih : IH (Term.Apply f x))
    (hNotEq : ∀ a, f = Term.Apply (Term.UOp UserOp.eq) a → False)
    (hTrans : RuleProofs.eo_has_smt_translation (Term.Apply f x))
    (hRTrans : RuleProofs.eo_has_smt_translation
      (__eo_mk_apply (__bv_to_bool_lift f) (__bv_to_bool_lift x))) :
    EqValid (Term.Apply f x) (__eo_mk_apply (__bv_to_bool_lift f) (__bv_to_bool_lift x)) := by
  have hLiftEq : __bv_to_bool_lift (Term.Apply f x) =
      __eo_mk_apply (__bv_to_bool_lift f) (__bv_to_bool_lift x) :=
    lift_apply_of_not_eq (fun a h => hNotEq a h)
  rw [← hLiftEq] at hRTrans ⊢
  -- the spine of `(f x)`: a head `h` applied to `xs`
  have hFold := appSpineRev_foldl_lt _ (Term.Apply f x) (Nat.lt_succ_self _)
  have hA := appSpineRev_head_not_apply_lt _ (Term.Apply f x) (Nat.lt_succ_self _)
  generalize hh : (appSpineRev (Term.Apply f x)).1 = h at hFold hA
  generalize hxs : (appSpineRev (Term.Apply f x)).2.reverse = xs at hFold
  have hNe : xs ≠ [] := by
    rw [← hxs]; simp [appSpineRev]
  rw [← hFold] at ih hTrans hRTrans ⊢
  by_cases hS : h = Term.Stuck
  · subst hS
    exact absurd (lift_foldl_stuck xs hNe) (ne_stuck_of_translation hRTrans)
  by_cases hDeg : h = Term.UOp UserOp.eq ∧ xs.length ≠ 2
  · rw [hDeg.1] at hTrans
    exact absurd hTrans (eq_spine_untranslatable xs hNe hDeg.2)
  have hE : h ≠ Term.UOp UserOp.eq := by
    intro hE
    have hLen : xs.length = 2 := by
      by_contra hLen; exact hDeg ⟨hE, hLen⟩
    match xs, hLen with
    | [a, b], _ =>
        subst hE
        have : Term.Apply (Term.Apply (Term.UOp UserOp.eq) a) b = Term.Apply f x := hFold
        injection this with hf _
        exact hNotEq a hf.symm
  by_cases hB : h = Term.UOp UserOp.forall ∨ h = Term.UOp UserOp.exists ∨
      h = Term.UOp UserOp.lambda
  · rcases hB with rfl | rfl | rfl
    · exact liftGoal_binder UserOp.forall (Or.inl rfl) xs ih hTrans hRTrans
    · exact liftGoal_binder UserOp.exists (Or.inr (Or.inl rfl)) xs ih hTrans hRTrans
    · exact liftGoal_binder UserOp.lambda (Or.inr (Or.inr rfl)) xs ih hTrans hRTrans
  by_cases hD : h = Term.UOp UserOp.distinct
  · subst hD
    exact liftGoal_distinct xs ih hTrans hRTrans
  have hSpecial : h ≠ Term.UOp UserOp.forall ∧ h ≠ Term.UOp UserOp.exists ∧
      h ≠ Term.UOp UserOp.lambda ∧ h ≠ Term.UOp UserOp.distinct :=
    ⟨fun e => hB (Or.inl e), fun e => hB (Or.inr (Or.inl e)),
      fun e => hB (Or.inr (Or.inr e)), hD⟩
  have hLift := lift_foldl hA hS hE xs (ne_stuck_of_translation hRTrans)
  rw [hLift] at hRTrans ⊢
  have hArgs := spine_args_translatable h xs hA hSpecial hTrans
  have hLArgs := spine_args_translatable h (xs.map __bv_to_bool_lift) hA hSpecial hRTrans
  apply eqValid_spine h xs _ hTrans
  apply forall2_map_of_mem
  intro y hy
  exact ih.lift y (sizeOf_lt_foldl h xs y hy) (hArgs y hy)
    (hLArgs _ (List.mem_map_of_mem hy))

theorem liftGoal_step (t : Term) (ih : IH t) : LiftGoal t := by
  intro hTrans hRTrans
  generalize hr : __bv_to_bool_lift t = r at hRTrans ⊢
  have hRNe := ne_stuck_of_translation hRTrans
  rw [__bv_to_bool_lift.eq_def] at hr
  split at hr
  · exact absurd hr.symm hRNe
  · rename_i x y
    have hBool := eq_bool_of_translation hTrans
    rcases RuleProofs.eo_eq_operands_same_smt_type_of_has_bool_type x y hBool with
      ⟨hTyXY, hXNN⟩
    rcases bin_args SpineArgsSupport.SpineArgsHead.eq hTrans with ⟨hTx, hTy'⟩
    rcases eo_ite_cases hr hRNe with ⟨hc, hA⟩ | ⟨hc, hB⟩
    · -- an equality between bit-vectors of size 1: lifted to Booleans
      rcases eo_and_true hc with ⟨hc1, _⟩
      have hTyEo : __eo_typeof x = Term.Apply (Term.UOp UserOp.BitVec) (Term.Numeral 1) :=
        (eq_of_eo_eq_true _ _ hc1).symm
      have hTyX : __smtx_typeof (__eo_to_smt x) = SmtType.BitVec 1 := by
        rw [RuleProofs.eo_to_smt_well_typed_and_typeof_implies_smt_type x _ _ rfl hXNN hTyEo]
        exact bv1_type
      have hTyY : __smtx_typeof (__eo_to_smt y) = SmtType.BitVec 1 := hTyXY ▸ hTyX
      subst hA
      have hMk := mk_apply_eq hRNe
      rw [hMk] at hRTrans ⊢
      have h1 := mk_apply_left_ne hRNe
      have hMk1 := mk_apply_eq h1
      rw [hMk1] at hRTrans ⊢
      rcases bin_args SpineArgsSupport.SpineArgsHead.eq hRTrans with ⟨hTTx, hTTy⟩
      rcases ih.term x (by simp <;> omega) hTyX hTTx with ⟨hTyRx, hEvRx⟩
      rcases ih.term y (by simp <;> omega) hTyY hTTy with ⟨hTyRy, hEvRy⟩
      apply eqValid_of_eval_eq hTrans
      · change __smtx_typeof (SmtTerm.eq _ _) = __smtx_typeof (SmtTerm.eq _ _)
        rw [typeof_eq_eq, typeof_eq_eq, hTyX, hTyY, hTyRx, hTyRy,
          eq_type_bool (by simp) rfl, eq_type_bool (by simp) rfl]
      · intro M hM
        change __smtx_model_eval M (SmtTerm.eq _ _) = __smtx_model_eval M (SmtTerm.eq _ _)
        rw [RuleProofs.model_eval_eq_eq, RuleProofs.model_eval_eq_eq, hEvRx M hM, hEvRy M hM]
        rcases eval_bitVal_of_type M hM _ hTyX with ⟨bx, hbx⟩
        rcases eval_bitVal_of_type M hM _ hTyY with ⟨by', hby⟩
        rw [hbx, hby, eval_eq_bitVal, eval_eq_bitVal_one, eval_eq_bitVal_one]
        cases bx <;> cases by' <;> rfl
    · -- another equality: congruence
      subst hB
      have hMk := mk_apply_eq hRNe
      rw [hMk] at hRTrans ⊢
      have h1 := mk_apply_left_ne hRNe
      have hMk1 := mk_apply_eq h1
      rw [hMk1] at hRTrans ⊢
      rcases bin_args SpineArgsSupport.SpineArgsHead.eq hRTrans with ⟨hTLx, hTLy⟩
      have hVx := ih.lift x (by simp <;> omega) hTx hTLx
      have hVy := ih.lift y (by simp <;> omega) hTy' hTLy
      exact eqValid_spine (Term.UOp UserOp.eq) [x, y]
        [__bv_to_bool_lift x, __bv_to_bool_lift y] hTrans
        (List.Forall₂.cons hVx (List.Forall₂.cons hVy List.Forall₂.nil))
  · rename_i _ f x hNotEq
    subst hr
    exact liftGoal_apply f x ih hNotEq hTrans hRTrans
  · subst hr
    exact eqValid_refl hTrans

/-! ## The induction -/

theorem goals_lt : ∀ (n : Nat) (t : Term), sizeOf t < n →
    LiftGoal t ∧ TermGoal t ∧
      NaryGoal (Term.UOp UserOp.bvand) (Term.UOp UserOp.and) t ∧
      NaryGoal (Term.UOp UserOp.bvor) (Term.UOp UserOp.or) t ∧ XorGoal t
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, t, h => by
      have ih : IH t :=
        { lift := fun x hx => (goals_lt n x (by omega)).1
          term := fun x hx => (goals_lt n x (by omega)).2.1
          bvand := fun x hx => (goals_lt n x (by omega)).2.2.1
          bvor := fun x hx => (goals_lt n x (by omega)).2.2.2.1
          xor := fun x hx => (goals_lt n x (by omega)).2.2.2.2 }
      exact ⟨liftGoal_step t ih, termGoal_step t ih,
        naryGoal_bvand_step t ih.term ih.bvand, naryGoal_bvor_step t ih.term ih.bvor,
        xorGoal_step t ih.term ih.xor⟩

/-- Lifting a well-typed term does not change its value. -/
theorem lift_valid (a : Term)
    (hTrans : RuleProofs.eo_has_smt_translation a)
    (hLTrans : RuleProofs.eo_has_smt_translation (__bv_to_bool_lift a)) :
    EqValid a (__bv_to_bool_lift a) :=
  (goals_lt (sizeOf a + 1) a (Nat.lt_succ_self _)).1 hTrans hLTrans

end BvToBoolSupport
