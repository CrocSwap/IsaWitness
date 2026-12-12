/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Cntb.Defs
public import IsaWitness.Std.Forms.Sve.Cntb.Finish
import all IsaWitness.Std.Kit.SveAccess.Check
import all IsaWitness.Std.Kit.SveAccess.Modes
import all IsaWitness.Std.Forms.Sve.Cntb.Defs
public import IsaWitness.Std.Kit.SveAccess.Control
import all IsaWitness.Std.Model.AlwaysErr
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.ReadyBtiStep

public section
namespace IsaWitness.Std.Forms.Sve.Cntb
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

private theorem bindOk {α β : Type} {m : SailM α} {s t : State} {value : α}
    (later : α → SailM β) (checked : m s = .ok value t) :
    (m >>= later) s = later value t := by
  simp only [bind, EStateM.bind, checked]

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

private theorem exec_bind_finish (x : Fields) (check : SailM Unit) (s : State)
    (preserves : ∀ t, check s = .ok () t → ReadyBtiStep.ExecutionConfig t.regs) :
    (check >>= fun _ => do
      let count ← DecodePredCount x.pattern 8
      X_set x.rd.toNat 64 (integer_subrange (count *i (x.imm4.toNat + 1)) 63 0)) s =
      (check >>= fun _ => (finish x.imm4 x.pattern x.rd).run) s := by
  simp only [bind, EStateM.bind]
  cases checked : check s with
  | error e t => rfl
  | ok result t =>
    cases result
    have run := finish_run x.imm4 x.pattern x.rd t (preserves t checked)
    simpa only [bind, EStateM.bind] using run.symm

theorem exec_eq_of_access (x : Fields) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (access : ∀ next : Prog,
      (CheckSVEEnabled () >>= fun _ => next.run) s = (checkSVE next).run s) :
    execBody x s = (checkSVE (finish x.imm4 x.pattern x.rd)).run s := by
  let next := finish x.imm4 x.pattern x.rd
  have model := access next
  have identity := access .done
  have dst : Sail.Int.toNatChecked (x.rd.toNat : Int) = x.rd.toNat := rfl
  have imm : Sail.Int.toNatChecked ((x.imm4.toNat : Int) +i 1) = x.imm4.toNat + 1 := rfl
  have applies : ∀ t, CheckSVEEnabled () s = .ok () t → ReadyBtiStep.ExecutionConfig t.regs := by
    intro t checked
    have ran : (checkSVE .done).run s = .ok () t :=
      identity.symm.trans ((bindOk _ checked).trans (Prog.run_done t))
    exact (checkSVE_preserves s t ran).symm ▸ cfg
  unfold execBody execute_CNTB_R_S__
  rw [dst, imm]
  have finishEq := exec_bind_finish x (CheckSVEEnabled ()) s applies
  exact finishEq.trans model

theorem exec_eq (x : Fields) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (on : available s.regs = true) :
    execBody x s = (checkSVE (finish x.imm4 x.pattern x.rd)).run s :=
  exec_eq_of_access x s cfg (fun next => checkSVE_run_of_modes originalAccess_run streamingAccess_run next s cfg on)

end IsaWitness.Std.Forms.Sve.Cntb
end
