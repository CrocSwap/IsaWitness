/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.CycleEnd.Kit
public import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.RL.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
/-!
# `CycleEnd.Keep`: `EDECR` frames for the `__CycleEnd` call graph (D2278(3), piece 3)

`KeepE p`: every run of `p` leaves `EDECR` unchanged. It is closed under the `ClosedRL` rules
(`keepClosed`), and a register write keeps it when the written register is not `EDECR`
(`keep_writeReg`, discharged per write by `rfl` or `simp`). The guarded proofs use it to carry
`PmeOff` from the start of `__CycleEnd` to the `EDECR.PME` test in `CheckForPMUOverflow`.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Debug.CycleEnd
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
@[expose] public section

/-- The `EDECR` value of a state. -/
def edecrP (s : St) : BitVec 32 := (Register.EDECR).get s.regs

/-- Every run of `p` leaves `EDECR` unchanged. -/
@[irreducible] def KeepE {α : Type} (p : SailM α) : Prop := Preserves edecrP p

theorem keepE_iff {α : Type} (p : SailM α) : KeepE p ↔ Preserves edecrP p := by
  unfold KeepE; exact Iff.rfl

theorem keepClosed : ClosedRL Eq @KeepE := by
  refine {
    pure := fun _ => (keepE_iff _).2 fun _ => rfl
    bind := fun p f hp hf => (keepE_iff _).2 fun s => by
      have h1 := (keepE_iff _).1 hp s
      simp only [bind, EStateM.bind, stateOf] at h1 ⊢
      cases hps : p s with
      | error e u => rw [hps] at h1; exact h1
      | ok v u => rw [hps] at h1; exact ((keepE_iff _).1 (hf v) u).trans h1
    throw := fun _ => (keepE_iff _).2 fun _ => rfl
    readReg := fun _ _ => (keepE_iff _).2 fun _ => rfl
    logEvent := fun _ => (keepE_iff _).2 fun _ => rfl
    occLabel := fun _ => (keepE_iff _).2 fun _ => rfl
    chooseAt := fun _ _ => (keepE_iff _).2 fun _ => rfl
    choose := fun _ => (keepE_iff _).2 fun _ => rfl
    writeByte := fun _ _ => (keepE_iff _).2 fun _ => rfl
    tryCatch := fun p f hp hf => (keepE_iff _).2 fun s => by
      have h1 := (keepE_iff _).1 hp s
      simp only [EStateM.tryCatch, stateOf] at h1 ⊢
      cases hps : p s with
      | ok v u => rw [hps] at h1; exact h1
      | error e u => rw [hps] at h1; exact ((keepE_iff _).1 (hf e) u).trans h1
  }

/-- A write keeps `EDECR` when the written register is not `EDECR`. -/
theorem keep_writeReg {α : Type} (r : RegisterRef Regs α) (v : α)
    (h : ∀ regs, (Register.EDECR).get (r.set v regs) = (Register.EDECR).get regs) :
    KeepE (PreSail.writeReg r v) :=
  (keepE_iff _).2 fun s => by
    simp only [PreSail.writeReg_apply, stateOf, edecrP, h]

/-- One step of the `KeepE` closure. -/
macro "keep_step" : tactic => `(tactic| repeat'
  first
  | ((first | ev_head ArmFull.writeReg | ev_head PreSail.writeReg);
      refine keep_writeReg _ _ (fun regs => ?_);
      first
      | rfl
      | (simp only [Register.EDECR, Regs.ref_BitVec_32, RegMap.set]
         congr 1; funext k; by_cases h1 : k = .EDECR <;> simp_all [RegMap.set])
      | (simp [Register.EDECR, RegMap.set]))
  | rl_heads keepClosed resolving (intro _ _ h; rw [h])
  | ev_known_i IsaWitness.Std.Debug.CycleEnd.KeepAuto
  | rl_prims keepClosed resolving (intro _ _ h; rw [h])
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

#scoped_call_slice ArmFull.Functions.CheckForPMUOverflow using KeepE
  as IsaWitness.Std.Debug.CycleEnd.KeepAuto
  reusing []
  inlining [ArmFull.Functions.Halt]
  take 200 callees_only by keep_step

#scoped_call_slice ArmFull.Functions.AArch64_PMUCycle using KeepE
  as IsaWitness.Std.Debug.CycleEnd.KeepAuto
  reusing []
  inlining [ArmFull.Functions.Halt,
    ArmFull.Functions.CheckForPMUOverflow]
  take 200 callees_only by keep_step

#scoped_call_slice ArmFull.Functions.AArch32_PMUCycle using KeepE
  as IsaWitness.Std.Debug.CycleEnd.KeepAuto
  reusing []
  inlining [ArmFull.Functions.Halt,
    ArmFull.Functions.CheckForPMUOverflow,
    ArmFull.Functions.AArch64_PMUCycle]
  take 200 callees_only by keep_step

#scoped_call_slice ArmFull.Functions.__CycleEnd using KeepE
  as IsaWitness.Std.Debug.CycleEnd.KeepAuto
  reusing []
  inlining [ArmFull.Functions.Halt,
    ArmFull.Functions.CheckForPMUOverflow,
    ArmFull.Functions.AArch64_PMUCycle,
    ArmFull.Functions.AArch32_PMUCycle]
  take 200 callees_only by keep_step

end
end IsaWitness.Std.Debug.CycleEnd
