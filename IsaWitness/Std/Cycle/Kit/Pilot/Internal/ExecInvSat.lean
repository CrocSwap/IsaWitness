/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame

/-! # Satisfiability of the program-prefix lemma's hypotheses -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- A state satisfying the execution invariant against itself (the pilot state). -/
theorem execInv_pilot : ∃ s : State, ExecInv s s := by
  have nonSecure : NonSecureCycle (witState witMemMapped).regs :=
    ((UserView.cycleExecReady_iff _).mp
      (UserView.prefetch_to_exec ((UserView.cyclePreFetchReady_iff _).mpr
        ⟨witState_stepReady witMemMapped, witMapped_fetchScope⟩))).2
  exact ⟨_, execInv_start _ ((cycleExecReady_iff _).2 ⟨witState_stepReady witMemMapped, nonSecure⟩)
    ⟨witRegs_syncCfg, thisInstrA64_iff.2 rfl⟩ witRegs_kernelCfg rfl⟩

/-- Satisfiability of the hypotheses of `prog_runOK_execInv`: the pilot state, a write footprint and a data write
list inside `s3DataLocs`, an allowed SEE raise kind, and a program with a choice site (a Boolean draw at site 0,
then `done`), so the draw premise `p.DrawsSafe` is exercised. -/
theorem prog_runOK_execInv_sat :
    ∃ (sX : State) (W : Footprint) (ws : List Loc) (cs : List CallKind) (rks : List RaiseKind) (p : Prog),
      W.Pairwise Exception.Disj ∧ (∀ l ∈ ws, l ∈ W) ∧ (∀ l ∈ ws, l ∈ s3DataLocs) ∧
      (∀ {α : Type} (c : Call α) s, c.kind ∈ cs → ExecInvW W sX s → True →
        RunOK2 (ExecInvW W sX) (ExecW sX) (fun _ => True) ((c.run : SailM α) s)) ∧
      (∀ (e : exception) s, RaiseKind.of e ∈ rks → ExecInvW W sX s →
        RunOK2 (ExecInvW W sX) (ExecW sX) (fun _ => True) (.error (.User e) s : EStateM.Result _ State Unit)) ∧
      p.ViewQuiet Exception.Iesb.entryReadLocs ∧ p.Writes ws ∧ p.Calls cs ∧ p.Raises rks ∧ p.DrawsSafe ∧
      p.CallArgs (fun _ _ => True) (fun _ => True) ∧ ExecInvW W sX sX ∧
      (∃ (site : Nat) (k : Bool → Prog), p = .choose site .bool k) := by
  obtain ⟨sX, h0⟩ := execInv_pilot
  refine ⟨sX, [.gpr 0], [.gpr 0], [], [.see], .choose 0 .bool (fun _ => .done), by simp, fun l hl => hl, ?_, ?_, ?_,
    Prog.ViewQuiet.choose fun _ => Prog.ViewQuiet.done, .choose fun _ => .done, .choose fun _ => .done,
    .choose fun _ => .done, Prog.DrawsSafe.choose (by unfold Undef.Safe; trivial) (fun _ => Prog.DrawsSafe.done),
    Prog.CallArgs.choose fun _ => Prog.CallArgs.done, execInvW_iff.2 ⟨h0, Exception.restore_self _ _⟩,
    0, _, rfl⟩
  · decide +kernel
  · intro _ _ _ h; cases h
  · intro e s hk hs
    refine raiseOK2_untaken (fun _ h => execW_of_execInv (execInvW_iff.1 h).1) e s ?_ hs
    simp only [List.mem_singleton] at hk
    simp [hk]

/-- The witness is a genuine instance. -/
example : True := by
  obtain ⟨sX, W, ws, cs, rks, p, hWd, hwW, hws, hc, hr, hq, hw, hcs, hrs, hd, ha, h0, _⟩ :=
    prog_runOK_execInv_sat
  have _ := prog_runOK_execInv (Q := fun _ _ => True) sX W hWd hwW hws hc hr p hq hw hcs hrs hd ha sX h0
  trivial

end

/-- Satisfiability of the guard-forgetting `CallArgs` rules (`call_true`, `setRegs_true`): the continuation
hypothesis is met by `.done` (the call-site condition is then trivial under the trivial `Q`). -/
public theorem callArgs_true_rules_sat : ∃ k : Prog, Prog.CallArgs (fun _ _ => True) (fun _ => True) k :=
  ⟨.done, .done⟩


end IsaWitness.Std.Cycle.Proof
