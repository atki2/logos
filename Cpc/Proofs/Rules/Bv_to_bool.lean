module

public import Cpc.Proofs.RuleSupport.BvToBoolSupport
import all Cpc.Proofs.RuleSupport.BvToBoolSupport

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option maxHeartbeats 10000000

/-!
The rule `bv_to_bool` proves `(= a b)` when `b` is `__bv_to_bool_lift a`. It
is sound since lifting does not change the value of a term
(`BvToBoolSupport.lift_valid`).
-/

private theorem bv_to_bool_shape
    (A : Term)
    (h : __eo_prog_bv_to_bool A ≠ Term.Stuck) :
    ∃ lhs rhs,
      A = Term.Apply (Term.Apply (Term.UOp UserOp.eq) lhs) rhs := by
  unfold __eo_prog_bv_to_bool at h
  split at h
  · exact ⟨_, _, rfl⟩
  · exact absurd rfl h

/-- The arm of `__eo_prog_bv_to_bool` that applies the rule. -/
private theorem prog_bv_to_bool_main_eq (F F2 : Term) :
    __eo_prog_bv_to_bool (Term.Apply (Term.Apply (Term.UOp UserOp.eq) F) F2) =
      __eo_requires (__bv_to_bool_lift F) F2
        (Term.Apply (Term.Apply (Term.UOp UserOp.eq) F) F2) := by
  simp only [__eo_prog_bv_to_bool]

public theorem cmd_step_bv_to_bool_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.bv_to_bool args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.bv_to_bool args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.bv_to_bool args premises) :=
by
  intro hCmdTrans _hPremBool hResultTy
  have hProgNe :
      __eo_cmd_step_proven s CRule.bv_to_bool args premises ≠ Term.Stuck :=
    term_ne_stuck_of_typeof_bool hResultTy
  cases args with
  | nil =>
      change Term.Stuck ≠ Term.Stuck at hProgNe
      exact False.elim (hProgNe rfl)
  | cons A argsTail =>
      cases argsTail with
      | cons A2 argsRest =>
          change Term.Stuck ≠ Term.Stuck at hProgNe
          exact False.elim (hProgNe rfl)
      | nil =>
          cases premises with
          | cons n rest =>
              change Term.Stuck ≠ Term.Stuck at hProgNe
              exact False.elim (hProgNe rfl)
          | nil =>
              have hATrans : RuleProofs.eo_has_smt_translation A := by
                simpa [RuleProofs.eo_has_smt_translation,
                  eoHasSmtTranslation, cmdTranslationOk,
                  cArgListTranslationOk] using hCmdTrans.args.1
              change StepRuleProperties M [] (__eo_prog_bv_to_bool A)
              change __eo_typeof (__eo_prog_bv_to_bool A) = Term.Bool at hResultTy
              have hProgNe' : __eo_prog_bv_to_bool A ≠ Term.Stuck := by
                exact hProgNe
              rcases bv_to_bool_shape A hProgNe' with ⟨lhs, rhs, hShape⟩
              subst A
              let lifted := __bv_to_bool_lift lhs
              let orig := Term.Apply (Term.Apply (Term.UOp UserOp.eq) lhs) rhs
              have hReqNe : __eo_requires lifted rhs orig ≠ Term.Stuck := by
                simpa [__eo_prog_bv_to_bool, lifted, orig] using hProgNe'
              have hLiftedEq : lifted = rhs :=
                support_eo_requires_cond_eq_of_non_stuck hReqNe
              have hLiftedNe : lifted ≠ Term.Stuck :=
                eo_requires_cond_ne_stuck hReqNe
              have hRhsNe : rhs ≠ Term.Stuck := by
                rw [← hLiftedEq]
                exact hLiftedNe
              have hProgEq :
                  __eo_prog_bv_to_bool
                      (Term.Apply (Term.Apply (Term.UOp UserOp.eq) lhs) rhs) =
                    orig := by
                rw [prog_bv_to_bool_main_eq]
                change __eo_requires lifted rhs orig = orig
                simp [__eo_requires, hLiftedEq, hRhsNe, native_ite,
                  native_teq, native_not, SmtEval.native_not]
              have hOrigTy : __eo_typeof orig = Term.Bool := by
                simpa [hProgEq, orig] using hResultTy
              have hOrigBool : RuleProofs.eo_has_bool_type orig :=
                RuleProofs.eo_typeof_bool_implies_has_bool_type
                  orig hATrans hOrigTy
              rcases
                  RuleProofs.eo_eq_operands_same_smt_type_of_has_bool_type
                    lhs rhs hOrigBool with
                ⟨hSameTy, hLhsNN⟩
              have hRhsTrans : RuleProofs.eo_has_smt_translation rhs := by
                unfold RuleProofs.eo_has_smt_translation
                rw [← hSameTy]
                exact hLhsNN
              have hValid : BvToBoolSupport.EqValid lhs rhs := by
                rw [← hLiftedEq] at hRhsTrans ⊢
                exact BvToBoolSupport.lift_valid lhs hLhsNN hRhsTrans
              exact
                { facts_of_true := by
                    intro _premisesTrue
                    rw [hProgEq]
                    exact hValid.2 M hM
                  has_smt_translation := by
                    rw [hProgEq]
                    exact
                      RuleProofs.eo_has_smt_translation_of_has_bool_type
                        orig hOrigBool }
