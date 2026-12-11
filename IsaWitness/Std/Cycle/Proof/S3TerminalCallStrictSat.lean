/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3TerminalCallStrict
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat

/-! # Satisfiability of the `S3TerminalCallStrict` hypotheses (on the ADD-immediate pilot, as `S3ExecInvSat`) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- Satisfiability of the hypotheses of `prog_runOK_quietTS_args` (a program with a choice site). -/
theorem prog_runOK_quietTS_args_sat :
    ∃ (Is Iw E : State → Prop) (R ws : List Loc) (cs : List CallKind) (rks : List RaiseKind) (p : Prog) (s : State),
      (∀ s, Is s → Iw s) ∧
      (∀ (g : State → Regs → Regs) (fp : Footprint), (∀ l ∈ fp, l ∈ ws) →
        (∀ r ∈ R, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false) → (∀ s, fp.Frames (g s)) →
        ∀ s, Is s → Is {s with regs := g s s.regs}) ∧
      (∀ (g : State → Regs → Regs) (fp : Footprint), (∀ l ∈ fp, l ∈ ws) → (∀ s, fp.Frames (g s)) →
        ∀ s, Iw s → Iw {s with regs := g s s.regs}) ∧
      (∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags → Is s → Is t) ∧
      (∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags → Iw s → Iw t) ∧
      (∀ {α : Type} (c : Call α) s, c.kind ∈ cs → Is s → True → ¬ False → RunOK2 Is Iw E ((c.run : SailM α) s)) ∧
      (∀ {α : Type} (c : Call α) s, c.kind ∈ cs → Is s → True → False → RunOK2 Iw Iw E ((c.run : SailM α) s)) ∧
      (∀ (e : exception) s, RaiseKind.of e ∈ rks → Is s →
        RunOK2 Is Iw E (.error (.User e) s : EStateM.Result _ State Unit)) ∧
      p.ViewQuietTS R (fun _ => False) ∧ p.Writes ws ∧ p.Calls cs ∧ p.Raises rks ∧ p.DrawsSafe ∧
      p.CallArgs (fun _ _ => True) (fun _ => True) ∧ Is s ∧
      (∃ (site : Nat) (k : Bool → Prog), p = .choose site .bool k) := by
  refine ⟨fun _ => True, fun _ => True, fun _ => True, [], [], [], [], .choose 0 .bool (fun _ => .done), default,
    fun _ _ => trivial, fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ => trivial, ?_, ?_, ?_, Prog.ViewQuietTS.choose_iff.2 fun _ => Prog.ViewQuietTS.done,
    .choose fun _ => .done, .choose fun _ => .done, .choose fun _ => .done,
    Prog.DrawsSafe.choose (by unfold Undef.Safe; trivial) (fun _ => Prog.DrawsSafe.done), Prog.CallArgs.choose fun _ => Prog.CallArgs.done,
    trivial, 0, _, rfl⟩
  · intro _ _ _ h; cases h
  · intro _ _ _ h; cases h
  · intro _ _ h; cases h

/-- Satisfiability of the hypotheses of `prog_runOK_execInvTS` (on the pilot, a program with a choice site). -/
theorem prog_runOK_execInvTS_sat :
    ∃ (sX : State) (W : Footprint) (ws : List Loc) (cs : List CallKind) (rks : List RaiseKind) (p : Prog),
      W.Pairwise Exception.Disj ∧ (∀ l ∈ ws, l ∈ W) ∧ (∀ l ∈ ws, l ∈ s3DataLocs) ∧
      (∀ {α : Type} (c : Call α) s, c.kind ∈ cs → ExecInvW W sX s → True → ¬ False →
        RunOK2 (ExecInvW W sX) (ExecW sX) (fun _ => True) ((c.run : SailM α) s)) ∧
      (∀ {α : Type} (c : Call α) s, c.kind ∈ cs → ExecInvW W sX s → True → False →
        RunOK2 (ExecW sX) (ExecW sX) (fun _ => True) ((c.run : SailM α) s)) ∧
      (∀ (e : exception) s, RaiseKind.of e ∈ rks → ExecInvW W sX s →
        RunOK2 (ExecInvW W sX) (ExecW sX) (fun _ => True) (.error (.User e) s : EStateM.Result _ State Unit)) ∧
      p.ViewQuietTS Exception.Iesb.entryReadLocs (fun _ => False) ∧ p.Writes ws ∧ p.Calls cs ∧ p.Raises rks ∧
      p.DrawsSafe ∧ p.CallArgs (fun _ _ => True) (fun _ => True) ∧ ExecInvW W sX sX ∧
      (∃ (site : Nat) (k : Bool → Prog), p = .choose site .bool k) := by
  obtain ⟨sX, h0⟩ := execInv_pilot
  refine ⟨sX, [.gpr 0], [.gpr 0], [], [.see], .choose 0 .bool (fun _ => .done), by simp, fun l hl => hl, ?_, ?_, ?_,
    ?_, Prog.ViewQuietTS.choose_iff.2 fun _ => Prog.ViewQuietTS.done, .choose fun _ => .done,
    .choose fun _ => .done, .choose fun _ => .done, Prog.DrawsSafe.choose (by unfold Undef.Safe; trivial) (fun _ => Prog.DrawsSafe.done),
    Prog.CallArgs.choose fun _ => Prog.CallArgs.done, execInvW_iff.2 ⟨h0, Exception.restore_self _ _⟩, 0, _, rfl⟩
  · decide +kernel
  · intro _ _ _ h; cases h
  · intro _ _ _ h _; cases h
  · intro e s hk hs
    refine raiseOK2_untaken (fun _ h => execW_of_execInv (execInvW_iff.1 h).1) e s ?_ hs
    simp only [List.mem_singleton] at hk
    simp [hk]

/-- The witnesses are genuine instances. -/
example : True := by
  obtain ⟨Is, Iw, E, R, ws, cs, rks, p, s, h1, h2, h3, h4, h5, h7, h8, h9, hq, hw, hc, hr, hd, ha, hs, _⟩ :=
    prog_runOK_quietTS_args_sat
  have _ := prog_runOK_quietTS_args (Q := fun _ _ => True) (Term := fun _ => False) h1 h2 h3 h4 h5 h7 h8 h9
    p hq hw hc hr hd _ ha s hs trivial
  obtain ⟨sX, W, ws, cs, rks, p, hWd, hwW, hws, hc, hcT, hr, hq, hw, hcs, hrs, hd, ha, h0, _⟩ :=
    prog_runOK_execInvTS_sat
  have _ := prog_runOK_execInvTS (Q := fun _ _ => True) (Term := fun _ => False) sX W hWd hwW hws hc hcT hr p
    hq hw hcs hrs hd ha sX h0
  trivial

end


end IsaWitness.Std.Cycle.Proof
