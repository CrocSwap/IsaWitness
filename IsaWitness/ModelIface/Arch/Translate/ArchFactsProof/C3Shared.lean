/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Shared.El10
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Shared.El20
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.Basic
public import IsaWitness.ModelIface.Arch.Translate.Internal.Facts

/-!
# The two VA halves share the stage 1 walk controls

`AArch64_S1TTWParamsEL10` / `…EL20` compute `ee`, `ha`, `hd` from `SCTLR_ELx`, `TCR_ELx` (and
`HCR_EL2.E2H`) and
FEAT_HAFDBS only, in either VA half; the configurations `cfgAt` selects for two VAs of one state
therefore agree on
them, and on the regime, which does not depend on the VA.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate
    IsaWitness.Std.Translate.Proof

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std.ArchFacts
set_option autoImplicit false

omit hMF in
/-- The stage 1 controls (`ee`, `ha`, `hd`) of a V1 regime, given FEAT_HAFDBS (`b`). -/
def ctlOf (r : Regime) (s0 : State) (b : Bool) : BitVec 1 × BitVec 1 × BitVec 1 :=
  match r with
  | .Regime_EL10 =>
    (_get_SCTLR_EL1_Type_EE (Register.SCTLR_EL1.get s0.regs),
      (if b then _get_TCR_EL1_Type_HA (Register.TCR_EL1.get s0.regs) else 0#1),
      (if b then _get_TCR_EL1_Type_HD (Register.TCR_EL1.get s0.regs) else 0#1))
  | _ =>
    (_get_SCTLR_EL2_Type_EE (Register.SCTLR_EL2.get s0.regs),
      (if b then BitVec.slice (Register.TCR_EL2.get s0.regs) (Sail.Int.toNatChecked
        (if _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s0.regs) == 0#1 then 21 else 39)) 1 else
            0#1),
      (if b then BitVec.slice (Register.TCR_EL2.get s0.regs) (Sail.Int.toNatChecked
        (if _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s0.regs) == 0#1 then 22 else 40)) 1 else
            0#1))

set_option maxRecDepth 100000 in
theorem getS1TTWParams_ctl (r : Regime) (hr : isV1Regime r = true) (va : BitVec 64) (s0 :
    State) (b : Bool)
    (hA : EvalTo (HaveAccessFlagUpdateExt ()) s0 b) (hD : EvalTo (HaveDirtyBitModifierExt ()) s0 b)
        :
    OkR (AArch64_GetS1TTWParams r .SS_NonSecure va) s0 (fun a => (a.ee, a.ha, a.hd) = ctlOf r s0 b)
        := by
  cases r <;> simp only [isV1Regime, Bool.false_eq_true] at hr
  · unfold AArch64_GetS1TTWParams
    iterate 4 okr_step
    exact (el20_ctl _ s0 b hA hD).mono fun a h => by simp only [ctlOf, h.1, h.2.1, h.2.2]
  · unfold AArch64_GetS1TTWParams
    iterate 4 okr_step
    exact (el10_ctl _ s0 b hA hD).mono fun a h => by simp only [ctlOf, h.1, h.2.1, h.2.2]

/-- The two VA halves of one state share the walk controls an update depends on. -/
theorem cfgAtSharedWalkControls : CfgAtSharedWalkControls := by
  intro s va va' c c' h h'
  obtain ⟨wp, f⟩ := cfgAt_facts h
  obtain ⟨wp', f'⟩ := cfgAt_facts h'
  have hreg : c.regime = c'.regime := Option.some.inj (f.regime.symm.trans f'.regime)
  have k := (getS1TTWParams_ctl c.regime f.v1 va s _ (hafdbs_eval s) (dbm_eval s)).runVal f.wpRun
      rfl
  have k' := (getS1TTWParams_ctl c'.regime f'.v1 va' s _ (hafdbs_eval s) (dbm_eval s)).runVal
      f'.wpRun rfl
  rw [← hreg, ← k] at k'
  simp only [Prod.mk.injEq] at k'
  obtain ⟨hee, hha, hhd⟩ := k'
  exact ⟨hreg, by rw [f.ee, f'.ee, hee], by rw [f.ha, f'.ha, hha], by rw [f.hd, f'.hd, hhd]⟩

end IsaWitness.Std.ArchFacts
