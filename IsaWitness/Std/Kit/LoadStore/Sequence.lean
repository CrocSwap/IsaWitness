/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.Run

@[expose] public section

/-! Success-only sequencing for memory instructions that write registers and then sample SPE. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.Prog

def thenProg (first next : Prog) : Prog :=
  match first with
  | .done => next
  | .setRegs g fp frame p => .setRegs g fp frame (p.thenProg next)
  | .bump site p => .bump site (p.thenProg next)
  | .skip sites p => .skip sites (p.thenProg next)
  | .peek read p => .peek read (fun a => (p a).thenProg next)
  | .choose site generator p => .choose site generator (fun a => (p a).thenProg next)
  | .test cond yes no => .test cond (yes.thenProg next) (no.thenProg next)
  | .call invoke p => .call invoke (fun a => (p a).thenProg next)
  | .raise e => .raise e

theorem thenProg_run (first next : Prog) (s : State) :
    (first.thenProg next).run s = (first.run >>= fun _ => next.run) s := by
  induction first generalizing s with
  | done => rfl
  | setRegs g fp frame p ih => simpa only [thenProg, run_setRegs, Bind.bind, EStateM.bind] using ih _
  | bump site p ih => simpa only [thenProg, run_bump, Bind.bind, EStateM.bind] using ih _
  | skip sites p ih => simpa only [thenProg, run_skip, Bind.bind, EStateM.bind] using ih _
  | peek read p ih => simpa only [thenProg, run_peek, Bind.bind, EStateM.bind] using ih (read s.regs) s
  | choose site generator p ih =>
    rcases h : generator.run (nextLabel site s) (bumpState site s) with ⟨a, t⟩ | ⟨e, t⟩
    · simpa only [thenProg, run_choose, h, Bind.bind, EStateM.bind] using ih a t
    · simp only [thenProg, run_choose, h, Bind.bind, EStateM.bind]
  | test cond yes no y n =>
    cases h : cond s
    · simpa only [thenProg, run_test, h, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind] using n s
    · simpa only [thenProg, run_test, h, Bool.true_eq, ↓reduceIte, Bind.bind, EStateM.bind] using y s
  | call invoke p ih =>
    rcases h : (invoke s).run s with ⟨a, t⟩ | ⟨e, t⟩
    · simpa only [thenProg, run_call, h, Bind.bind, EStateM.bind] using ih a t
    · simp only [thenProg, run_call, h, Bind.bind, EStateM.bind]
  | raise e => rfl

theorem thenProg_reads {ls : List Loc} {first next : Prog} (hfirst : first.Reads ls) (hnext : next.Reads ls) :
    (first.thenProg next).Reads ls := by
  induction hfirst with
  | done => exact hnext
  | setRegs agree h ih => exact .setRegs agree ih
  | bump h ih => exact .bump ih
  | skip agree h ih => exact .skip agree ih
  | peek agree h ih => exact .peek agree ih
  | choose h ih => exact .choose ih
  | test agree hy hn y n => exact .test agree y n
  | call agree h ih => exact .call agree ih
  | raise agree => exact .raise agree

theorem thenProg_writes {ws : List Loc} {first next : Prog} (hfirst : first.Writes ws) (hnext : next.Writes ws) :
    (first.thenProg next).Writes ws := by
  induction hfirst with
  | done => exact hnext
  | setRegs member h ih => exact .setRegs member ih
  | bump h ih => exact .bump ih
  | skip h ih => exact .skip ih
  | peek h ih => exact .peek ih
  | choose h ih => exact .choose ih
  | test hy hn y n => exact .test y n
  | call h ih => exact .call ih
  | raise => exact .raise

theorem thenProg_calls {cs : List CallKind} {first next : Prog} (hfirst : first.Calls cs) (hnext : next.Calls cs) :
    (first.thenProg next).Calls cs := by
  induction hfirst with
  | done => exact hnext
  | setRegs h ih => exact .setRegs ih
  | bump h ih => exact .bump ih
  | skip h ih => exact .skip ih
  | peek h ih => exact .peek ih
  | choose h ih => exact .choose ih
  | test hy hn y n => exact .test y n
  | call kind h ih => exact .call kind ih
  | raise => exact .raise

theorem thenProg_choiceSites {ks : List Nat} {first next : Prog}
    (hfirst : first.ChoiceSites ks) (hnext : next.ChoiceSites ks) : (first.thenProg next).ChoiceSites ks := by
  induction hfirst with
  | done => exact hnext
  | setRegs h ih => exact .setRegs ih
  | bump h ih => exact .bump ih
  | skip h ih => exact .skip ih
  | peek h ih => exact .peek ih
  | choose site h ih => exact .choose site ih
  | test hy hn y n => exact .test y n
  | call h ih => exact .call ih
  | raise => exact .raise


end IsaWitness.Std.Prog
