/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.SveAccess.Check
public import IsaWitness.Std.Kit.SveAccess.Modes
public import IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Kit.SveAccess.Check
import all IsaWitness.Std.Kit.SveAccess.Modes
public import IsaWitness.Std.Kit.SveAccess.Control
import all IsaWitness.Std.Model.AlwaysErr
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.ReadyBtiStep

public section
namespace IsaWitness.Std.Forms.Sve
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SveAccess
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

private theorem faultPreserves {p : Prog} (fault : AlwaysErr p.run) : PreservesRegs p := by
  intro s t success
  obtain ⟨e, bad, err⟩ := fault.err s
  rw [err] at success
  cases success

private theorem ae_enterTrap (kind : Exception) (code : BitVec 25) (target : BitVec 2) :
    AlwaysErr (enterTrap kind code target).run := by
  have terminal : AlwaysErr (do
      let record ← ExceptionSyndrome kind
      let pc ← ThisInstrAddr 64
      AArch64_TakeException target {record with syndrome := code} pc 0 : SailM Unit) := by
    ae_auto [ae_take]
  constructor
  intro s
  rw [enterTrap_run]
  exact terminal.err s

private theorem checkSVE_preserves : PreservesRegs (checkSVE .done) := by
  apply checkSVE_closed (P := PreservesRegs)
  · constructor
    · intro check yes no hy hn s t ran
      rw [Prog.run_test] at ran
      split at ran
      · exact hy s t ran
      · exact hn s t ran
    · exact fun h => bump_preserves _ h
  · intro kind code target
    exact faultPreserves (ae_enterTrap kind code target)
  · exact fpTrap_preserves
  · exact raise_preserves _
  · exact done_preserves


/-- On a successful access check all register-dependent facts, including VL,
remain valid for the instruction body. Traps short-circuit the body. -/
theorem afterAccess (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (on : (featureAt s.regs .FEAT_SVE || featureAt s.regs .FEAT_SME) = true)
    (body : SailM Unit) (p : Prog)
    (h : ∀ t : State, t.regs = s.regs → body t = p.run t) :
    (CheckSVEEnabled () >>= fun _ => body) s = (checkSVE p).run s := by
  have access := fun q => checkSVE_run_of_modes originalAccess_run streamingAccess_run q s cfg on
  rw [← access p]
  simp only [bind, EStateM.bind]
  cases hc : CheckSVEEnabled () s with
  | error => rfl
  | ok v t =>
    have done := (access .done).symm
    simp only [bind, EStateM.bind, hc, Prog.run_done] at done
    exact h t (checkSVE_preserves s t done)

end IsaWitness.Std.Forms.Sve
end
