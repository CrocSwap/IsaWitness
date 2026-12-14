/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5B.ErrorCallsDefs

@[expose] public noncomputable section

/-! # L6 Lane L5B (`M3`): `WideErrorCalls` — projected `ErrorCalls` for LS64 calls (Row 248) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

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

/-- Projected `ErrorCalls` for `[.load64B, .store64B, .store64BRet]` over arbitrary states `u`
satisfying `ExecInvP W r u` from per-operation handlers (no terminal branch needed since
`PartTakenTerm` is `False` for all LS64 calls). -/
theorem wideErrorCalls {Q : ∀ {α : Type}, State → Call α → Prop} {E : State → Prop}
    {W : Footprint} {r : State}
    (hLd : ∀ (va : BitVec 64) (acc : AccessDescriptor) u, ExecInvP W r u →
      Q u (.mem (.load64B va acc)) →
      RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) E
        ((Call.mem (.load64B va acc)).run u))
    (hSt : ∀ (va : BitVec 64) (v : BitVec 512) (acc : AccessDescriptor) u, ExecInvP W r u →
      Q u (.mem (.store64B va v acc)) →
      RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) E
        ((Call.mem (.store64B va v acc)).run u))
    (hStR : ∀ (va : BitVec 64) (v : BitVec 512) (acc : AccessDescriptor) u, ExecInvP W r u →
      Q u (.mem (.store64BRet va v acc)) →
      RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) E
        ((Call.mem (.store64BRet va v acc)).run u)) :
    ErrorCalls @Q E W wideCallKinds r @PartTakenTerm := by
  intro α a u hk hi hq
  refine ⟨fun _ => ?_, fun hTerm => absurd hTerm (wide_not_partTakenTerm a hk)⟩
  cases a with
  | mem op =>
    cases op with
    | load64B va acc => exact hLd va acc u hi hq
    | store64B va v acc => exact hSt va v acc u hi hq
    | store64BRet va v acc => exact hStR va v acc u hi hq
    | _ => simp [Call.kind, Mem.Call.kind, wideCallKinds] at hk
  | sys op => cases op <;> simp [Call.kind, wideCallKinds] at hk
  | userSys op => cases op <;> simp [Call.kind, wideCallKinds] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind, wideCallKinds] at hk
  | _ => simp [Call.kind, wideCallKinds] at hk

end IsaWitness.Cycle.Proof.L6.L5B
