/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S7Inventory
public import IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S7Inventory

/-!
# S3: `NotEsbCall` and the call-kind route (decision 150, cleanup 3.5)

`noEsb_inventory`: every `fullInventory` witness other than `ESB`'s has programs whose calls all satisfy
`NotEsbCall`. Forms without a `userSys` call kind close by their declared call kinds (`calls_ok`).
-/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

public section

/-- The call is not the hint-`ESB` call. -/
@[expose] def NotEsbCall : ∀ {α : Type}, State → Call α → Prop
  | _, _, .userSys (.hint .SystemHintOp_ESB) => False
  | _, _, _ => True

theorem notEsbCall_of_kind {α : Type} (u : State) (c : Call α) (h : c.kind ≠ .userSys) : NotEsbCall u c := by
  unfold NotEsbCall
  split
  · exact absurd rfl h
  · trivial

/-- Declared call kinds bound every call: a condition implied by the kind holds at every call. -/
theorem callArgs_of_calls {Q : ∀ {α : Type}, State → Call α → Prop} {cs : List CallKind}
    (hQ : ∀ {α : Type} (u : State) (c : Call α), c.kind ∈ cs → Q u c) {p : Prog} (h : p.Calls cs) :
    ∀ {G : Regs → Prop}, p.CallArgs Q G := by
  induction h with
  | done => intro G; simp only [Prog.CallArgs]
  | setRegs _ ih => intro G; simp only [Prog.CallArgs]; exact ih
  | bump _ ih => intro G; simp only [Prog.CallArgs]; exact ih
  | skip _ ih => intro G; simp only [Prog.CallArgs]; exact ih
  | peek _ ih => intro G; simp only [Prog.CallArgs]; exact fun v => ih v
  | choose _ ih => intro G; simp only [Prog.CallArgs]; exact fun v => ih v
  | test _ _ iht ihe => intro G; simp only [Prog.CallArgs]; exact ⟨iht, ihe⟩
  | call hk _ ih => intro G; simp only [Prog.CallArgs]; exact ⟨fun s _ => hQ s _ (hk s), fun v => ih v⟩
  | raise => intro G; simp only [Prog.CallArgs]

/-- Every program of the witness makes no hint-`ESB` call. -/
@[expose] def NoEsbProgs {f : Form} (w : FormWitness f) : Prop :=
  ∀ c ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs NotEsbCall (fun _ => True)

theorem noEsb_of_calls {f : Form} {w : FormWitness f} (h : CallKind.userSys ∉ w.effects.calls) : NoEsbProgs w :=
  fun c hc real _ x => callArgs_of_calls (fun u call hk => notEsbCall_of_kind u call (fun he => h (he ▸ hk)))
    (w.effects.calls_ok c hc real x)

end

end IsaWitness.Std.Cycle.Proof
