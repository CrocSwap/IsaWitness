/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.ModelIface.Step.Kit.ArchAliases
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionEntryAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.RegisterAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.ConcreteTranslationGraph5
public import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.UserView.ConcretePacAgreement
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.RegisterAgreement IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
public section

@[expose] def reads : List Loc :=
  (ConcreteTranslationScope.reads ++ ExceptionEntryAgreement.reads) ++ regimeReads ++
      Mem.CallFootprintCore.allPStateLocs ++
    [.bBitVec_64 .APDAKeyHi_EL1,
     .bBitVec_64 .APDAKeyLo_EL1,
     .bBitVec_64 .APDBKeyHi_EL1,
     .bBitVec_64 .APDBKeyLo_EL1,
     .bBitVec_64 .APGAKeyHi_EL1,
     .bBitVec_64 .APGAKeyLo_EL1,
     .bBitVec_64 .APIAKeyHi_EL1,
     .bBitVec_64 .APIAKeyLo_EL1,
     .bBitVec_64 .APIBKeyHi_EL1,
     .bBitVec_64 .APIBKeyLo_EL1,
     .bBitVec_64 .HCR_EL2,
     .bBitVec_64 .SCR_EL3,
     .bBitVec_64 .SCTLR_EL1,
     .bBitVec_64 .SCTLR_EL2,
     .bBitVec_64 .SCTLR_EL3,
     .bBitVec_64 .TCR_EL1,
     .bBitVec_64 .TCR_EL2,
     .field .RC]

def Agreement {α : Type} (p : SailM α) := ActionRequires reads p

theorem fromRequires {α : Type} {p : SailM α} (h : ActionRequires reads p) : Agreement p := h

theorem toRequires {α : Type} {p : SailM α} (h : Agreement p) : ActionRequires reads p := h

theorem closed : ClosedRL (Agree reads) @Agreement := actionRequires_closed reads

private theorem entryIn (l : Loc) (h : l ∈ ExceptionEntryAgreement.reads) : l ∈ reads :=
  List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))

private theorem regimeIn (l : Loc) (h : l ∈ regimeReads) : l ∈ reads :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

theorem pstateIn (l : Loc) (h : l ∈ Mem.CallFootprintCore.allPStateLocs) : l ∈ reads :=
  List.mem_append_left _ (List.mem_append_right _ h)

theorem Leaf.ArmFull.Functions.AArch64_TakeException (el : BitVec 2) (record : ExceptionRecord)
    (ret : BitVec 64) (off : Int) : Agreement (AArch64_TakeException el record ret off) := by
  apply fromRequires
  unfold ActionRequires
  intro V mem
  exact ExceptionEntryAgreement.takeException_agreement (fun l h => mem l (entryIn l h)) el record
      ret off

theorem Leaf.ArmFull.Functions.EL2Enabled (u : Unit) : Agreement (EL2Enabled u) := by
  cases u
  apply fromRequires
  unfold ActionRequires
  intro V mem
  exact el2Enabled_agreement (fun l h => mem l (regimeIn l h))

theorem Leaf.ArmFull.Functions.IsFeatureImplemented (f : Feature) : Agreement
    (IsFeatureImplemented f) :=
  by
  apply fromRequires
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (regimeIn _ (by decide))) f

theorem readConstants : Agreement (ArmFull.readReg Register.RC : SailM (Vector (BitVec 64) 5)) :=
  wholeRead (.field .RC) Register.RC (List.mem_append_right _ (by decide)) (fun _ _ => rfl)

theorem useTranslation {α : Type} {p : SailM α}
    (h : ConcreteTranslationAgreement.Agreement p) : Agreement p := by
  apply fromRequires
  unfold ActionRequires
  intro V mem
  exact actionRequires_run (ConcreteTranslationAgreement.toRequires h) (fun l hl => mem l
    (List.mem_append_left _
     (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hl)))))

open Lean Elab Tactic Meta in
elab "use_pac_translation" : tactic => withMainContext do
  let target ← instantiateMVars (← (← getMainGoal).getType)
  let (_, action, _) ← goalProgram target
  let some head := action.getAppFn.constName? | throwError "no model head"
  let proof := `IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf ++ head
  unless (← getEnv).contains proof do throwError "no checked translation leaf for {head}"
  evalTactic (← `(tactic| apply useTranslation; ev_known_i
                  IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf))

macro "pac_body_step" : tactic => `(tactic| first
  | (ev_head __IMPDEF_boolean; unfold __IMPDEF_boolean ImpDefBool;
      simp (config := {decide := true}) only [↓reduceIte])
  | (ev_head __IMPDEF_integer; unfold __IMPDEF_integer ImpDefInt;
      simp (config := {decide := true}) only [↓reduceIte])
  | (ev_head __IMPDEF_bits; unfold __IMPDEF_bits ImpDefBits;
      simp (config := {decide := true}) only [↓reduceIte])
  | (ev_head ArmFull.readReg; exact readConstants)
  | ((first | ev_head ArmFull.readReg | ev_head ArmFull.writeReg
                  | ev_head PreSail.readReg | ev_head PreSail.writeReg);
      apply fromRequires;
      raw_register_with pstate_subset pstateIn resolving
        (first | exact List.mem_append_right _ (by decide)
               | exact regimeIn _ (by decide)
               | decide))
  | rl_heads closed resolving (intro _ _ _; rfl)
  | ev_known_i IsaWitness.Std.UserView.ConcretePacAgreement.Leaf
  | use_pac_translation
  | rl_prims closed resolving (intro _ _ _; rfl)
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

macro "pac_step" : tactic => `(tactic| repeat' pac_body_step)


#scoped_call_slice ArmFull.Functions.AuthIA using Agreement as
    IsaWitness.Std.UserView.ConcretePacAgreement.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf] inlining
  [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_bits] take 55 by pac_step

end
end IsaWitness.Std.UserView.ConcretePacAgreement
