/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Translate.Internal.Spec
public import IsaWitness.Std.Kit.Translate.Internal.Equiv
public import IsaWitness.Std.Arch.Translate.Internal.PropsUpd

/-!
# S3 write side: `TakenMem` bookkeeping definitions

Definitions only (charter H6). The step lemmas are in `IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv`.
- `DescStep`: one descriptor's flag-only change.
- `WalkRel`: two walk results related up to `DescStep`.
- `OkWritePage`: an address in the page of an ok write translation.
- `TakenInv`: the bookkeeping invariant from an instruction's start state to an intermediate state.
-/

public section

open Sail ArmFull IsaWitness.Std

namespace IsaWitness.Std.Cycle
set_option autoImplicit false

/-- One descriptor's change from `s` to a later state, as hardware AF/dirty updates make it: flag bits only; AF only
set, and only with hardware AF management; AP[2] only changed on a DBM-writable descriptor. -/
def DescStep (c : Translate.Cfg) (d d' : BitVec 64) : Prop :=
  Translate.FlagsOnly d d' ∧ (d.toNat.testBit 10 = true → d'.toNat.testBit 10 = true) ∧
  (c.ha = false → d'.toNat.testBit 10 = d.toNat.testBit 10) ∧
  (c.dbmWritable d.toNat = true ∨ d'.toNat.testBit 7 = d.toNat.testBit 7)

/-- Two walk results with the same reads, the same fault, or the same leaf up to a `DescStep` of its value. -/
def WalkRel (c : Translate.Cfg) (p p' : (List Nat × Except (Translate.FaultKind × Nat) (Nat × Nat × BitVec 64 × Translate.TablePerms))) : Prop :=
  p'.1 = p.1 ∧ ((∃ e, p.2 = .error e ∧ p'.2 = .error e) ∨
    ∃ l a d d' t, p.2 = .ok (l, a, d, t) ∧ p'.2 = .ok (l, a, d', t) ∧ DescStep c d d')

/-- `a` lies in the 4 KiB page of an ok write translation from `s`. -/
def OkWritePage (s : State) (a : Nat) : Prop :=
  ∃ (va : BitVec 64) (c : Translate.Cfg) (acc : Translate.Access), Translate.cfgAt s va = some c ∧
    acc.write = true ∧ ∃ alt ∈ (Translate.translate c (Translate.memOf s) acc va).alts,
      ∃ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp ∧ a / 4096 = pa / 4096

/-- The bookkeeping invariant from the instruction's start `s` to an intermediate state `e` (see the module doc). -/
def TakenInv (s e : State) : Prop :=
  e.tags = s.tags ∧
  (∀ a : Nat, e.mem.get? a ≠ s.mem.get? a →
    OkWritePage s a ∨
    ∃ (va : BitVec 64) (c : Translate.Cfg) (acc : Translate.Access), Translate.cfgAt s va = some c ∧
      ∃ d ∈ (Translate.translate c (Translate.memOf s) acc va).reads, d ≤ a ∧ a < d + 8) ∧
  (∀ (va : BitVec 64) (c : Translate.Cfg) (acc : Translate.Access), Translate.cfgAt s va = some c →
    ∀ d ∈ (Translate.translate c (Translate.memOf s) acc va).reads,
      DescStep c (Translate.readDesc (Translate.memOf s) c.ee d) (Translate.readDesc (Translate.memOf e) c.ee d)) ∧
  (∀ a : Nat, (s.mem.get? a).isSome → (e.mem.get? a).isSome)

end IsaWitness.Std.Cycle
