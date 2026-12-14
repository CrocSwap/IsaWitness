/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L2.FaultRun

@[expose] public noncomputable section

/-! # L6 Lane L5B (`M3`): `WideErrorCalls` — projected `ErrorCalls` for LS64 calls (Row 248) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.L6.L2

namespace IsaWitness.Cycle.Proof.L6.L5B
set_option autoImplicit false

def wideCallKinds : List CallKind := [.load64B, .store64B, .store64BRet]

/-- None of the LS64 wide memory calls are terminal under `PartTakenTerm`. -/
theorem wide_not_partTakenTerm {α : Type} (a : Call α) (hk : a.kind ∈ wideCallKinds) :
    ¬ PartTakenTerm a := by
  cases a with
  | mem op =>
    cases op <;> simp [Call.kind, Mem.Call.kind, wideCallKinds, PartTakenTerm] at hk ⊢
  | sys op => cases op <;> simp [Call.kind, wideCallKinds] at hk
  | userSys op => cases op <;> simp [Call.kind, wideCallKinds] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind, wideCallKinds] at hk
  | _ => simp [Call.kind, wideCallKinds] at hk

private theorem feat_of_execInvP {W : Footprint} {r u : State} (hi : ExecInvP W r u)
    (f : Feature) : featureAt u.regs f = featureAt r.regs f := by
  have h : u.regs.FeatureImpl = r.regs.FeatureImpl := by
    have ha := hi.1.1.2 (.field .FeatureImpl) (by decide)
    exact (congrArg Regs.FeatureImpl ha).symm
  unfold featureAt
  rw [h]

/-- **D1167 `WideErrorCalls` (Row 248)**: projected `L2.ErrorCalls` (with `ExecInvP`,
`projRegs`, and `TakenRegs`) for `[.load64B, .store64B, .store64BRet]` under `PartTakenQ`
when `FEAT_LS64`, `FEAT_LS64_V`, and `FEAT_LS64_ACCDATA` are off at `r` (no assumed
`RunOK2` handlers). -/
theorem wideErrorCalls {W : Footprint} {r : State}
    (hLs64 : featureAt r.regs .FEAT_LS64 = false)
    (hLs64V : featureAt r.regs .FEAT_LS64_V = false)
    (hLs64Acc : featureAt r.regs .FEAT_LS64_ACCDATA = false) :
    L2.ErrorCalls @PartTakenQ W wideCallKinds r @PartTakenTerm := by
  intro α a u hk hi hq
  have hf : featureAt u.regs .FEAT_LS64 = false :=
    (feat_of_execInvP hi .FEAT_LS64).trans hLs64
  have hfV : featureAt u.regs .FEAT_LS64_V = false :=
    (feat_of_execInvP hi .FEAT_LS64_V).trans hLs64V
  have hfA : featureAt u.regs .FEAT_LS64_ACCDATA = false :=
    (feat_of_execInvP hi .FEAT_LS64_ACCDATA).trans hLs64Acc
  cases a with
  | mem op =>
    cases op with
    | load64B _ _ =>
      change featureAt u.regs .FEAT_LS64 = true at hq
      rw [hf] at hq; cases hq
    | store64B _ _ _ =>
      change featureAt u.regs .FEAT_LS64 = true at hq
      rw [hf] at hq; cases hq
    | store64BRet _ _ _ =>
      change featureAt u.regs .FEAT_LS64_V = true ∨ featureAt u.regs .FEAT_LS64_ACCDATA = true at hq
      rw [hfV, hfA] at hq; simp at hq
    | _ => simp [Call.kind, Mem.Call.kind, wideCallKinds] at hk
  | sys op => cases op <;> simp [Call.kind, wideCallKinds] at hk
  | userSys op => cases op <;> simp [Call.kind, wideCallKinds] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind, wideCallKinds] at hk
  | _ => simp [Call.kind, wideCallKinds] at hk

end IsaWitness.Cycle.Proof.L6.L5B
