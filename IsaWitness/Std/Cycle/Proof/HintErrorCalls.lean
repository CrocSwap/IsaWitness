/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.BtiErrorCalls
public import IsaWitness.Std.Cycle.Proof.S3UserSysHint
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScoped
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3WithWriteV2
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame

/-!
# Error calls of the EL0 hints (burn-5, pipeline A40 system ErrorCalls)

`hint_errorOK`: a hint is a terminal call (`PartTakenTerm`); its run satisfies the terminal `ErrorCalls` obligation
for every hint but `ESB`, `WFE`, `WFI` (residuals, taken as the premise `rest`). `WFET` / `WFIT` are outside the
scope (`PartTakenQ`); the pure hints and `SEVL`, `BTI`, `CHKFEAT` always return.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- A terminal call whose run returns meets the terminal obligation. -/
theorem runOK2_true_of_ok {α : Type} {Iw E : State → Prop} {m : SailM α} {u : State}
    (h : ∃ v t, m u = .ok v t) : RunOK2 (fun _ => True) Iw E (m u) := by
  obtain ⟨v, t, e⟩ := h
  rw [e]
  exact (runOK2_ok v t).2 trivial

private theorem chkfeat_ok {W : Footprint} {r u : State} (hi : ExecInvP W r u) :
    ∃ v t, (Call.userSys (.hint .SystemHintOp_CHKFEAT)).run u = .ok v t := by
  have hNoGcs : featureAt u.regs .FEAT_GCS = false := noGcs_of_execFrame hi.1.1.1.2.1
  have hHaveGcs : HaveGCS () u = .ok false u := by
    unfold HaveGCS IsFeatureImplemented
    simp only [bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply]
    change EStateM.Result.ok (featureAt u.regs .FEAT_GCS) u = EStateM.Result.ok false u
    rw [hNoGcs]
  have hRead : X_read 16 64 u = _ := IsaWitness.Std.Regs.x_read64_spec 16 u (by omega)
  have hWrite : ∀ v, X_set 16 64 v u = _ := fun v => IsaWitness.Std.Regs.x_write64_spec 16 v u (by omega)
  refine ⟨(), ?_, ?_⟩
  rotate_left
  change (do
    let w__8 ← X_read 16 64
    let w__9 ← AArch64_ChkFeat w__8
    X_set 16 64 w__9) u = _
  simp only [bind, EStateM.bind, hRead]
  unfold AArch64_ChkFeat
  simp only [bind, EStateM.bind, pure, EStateM.pure, hHaveGcs, Bool.false_eq_true, ↓reduceIte]
  exact hWrite _

/-- **Hints.** -/
theorem hint_errorOK {W : Footprint} {r u : State} (h : SystemHintOp) (hi : ExecInvP W r u)
    (hq : ErrorCallQ u (.userSys (.hint h)))
    (rest : h = .SystemHintOp_ESB ∨ h = .SystemHintOp_WFE ∨ h = .SystemHintOp_WFI →
      RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r) ((Call.userSys (.hint h)).run u)) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r) ((Call.userSys (.hint h)).run u) := by
  have hQ : PartTakenQ u (.userSys (.hint h)) := hq.scope
  cases h with
  | SystemHintOp_ESB => exact rest (.inl rfl)
  | SystemHintOp_WFE => exact rest (.inr (.inl rfl))
  | SystemHintOp_WFI => exact rest (.inr (.inr rfl))
  | SystemHintOp_WFET => exact absurd hQ (by simp [PartTakenQ])
  | SystemHintOp_WFIT => exact absurd hQ (by simp [PartTakenQ])
  | SystemHintOp_CHKFEAT => exact runOK2_true_of_ok (chkfeat_ok hi)
  | _ => exact runOK2_true_of_ok ⟨_, _, rfl⟩

end
end IsaWitness.Std.Cycle.Proof
