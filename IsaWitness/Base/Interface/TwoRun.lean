/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.FormSchema

@[expose] public noncomputable section

/-!
# `IsaWitness.Base.Interface.TwoRun`: two-run relations over effect programs (D1634)

Definitions only. Two states are low-equivalent under a labelling `Lab` when they agree on its
public register locations, on its public physical bytes and on the draw state (`choiceState`,
`choiceOcc`). A pair of computations is related (`PairAt`, `PairM`) when, from low-equivalent
states, both succeed or both fail with the same error, both append event lists that are equal after
an event projection `er` (instantiated with the observer's write-value erasure), and the end states
are low-equivalent under the output labelling. The two computations may differ: after a read of a
secret value, the two runs continue with different values. Labels change along a program: a load
of a secret value removes its destination from the public locations.
-/

namespace IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

/-- A labelling: the public register locations, the public physical bytes, and a register
invariant both runs satisfy at this program point (e.g. no pending branch-target fault). -/
structure Lab where
  pub : List Loc
  pubMem : Nat → Prop
  inv : Regs → Prop := fun _ => True

/-- Low equivalence under `L`. The draw state is always public: the runs draw the same values
(claim condition `CC-TR-UNKNOWN`, `OraclePublic`). -/
structure Low (L : Lab) (s s' : State) : Prop where
  regs : Agree L.pub s.regs s'.regs
  choice : s.choiceState = s'.choiceState
  occ : s.choiceOcc = s'.choiceOcc
  mem : ∀ pa, L.pubMem pa → s.mem.get? pa = s'.mem.get? pa
  inv : L.inv s.regs
  inv' : L.inv s'.regs

/-- `L` with every public location that overlaps `ws` made secret (a write of possibly secret
data to `ws`). -/
def Lab.drop (L : Lab) (ws : List Loc) : Lab :=
  { L with pub := L.pub.filter (fun l => ws.all (fun w => !w.overlaps l)) }

/-- `L` is at least as strong as `L'`. -/
def Lab.Le (L L' : Lab) : Prop := ∀ s s' : State, Low L s s' → Low L' s s'

/-- The runs `s → t` and `s' → t'` appended event lists that are equal after `er`. -/
def SameObs (er : Event → Event) (s t s' t' : State) : Prop :=
  ∃ es es', t.events.toList = s.events.toList ++ es ∧ t'.events.toList = s'.events.toList ++ es' ∧
    es.map er = es'.map er

/-- Related results: both normal with related values, or both the same error; the end states
are low-equivalent (`L'` on a normal end, `Le` on an error). -/
def ResRel {ε α β : Type} (er : Event → Event) (Le L' : Lab) (V : α → β → Prop) (s s' : State) :
    EStateM.Result ε State α → EStateM.Result ε State β → Prop
  | .ok a t, .ok b t' => V a b ∧ SameObs er s t s' t' ∧ Low L' t t'
  | .error e t, .error e' t' => e = e' ∧ SameObs er s t s' t' ∧ Low Le t t'
  | _, _ => False

/-- The computations are related from the states `s` and `s'`. -/
def PairAt {ε α β : Type} (er : Event → Event) (Le L' : Lab) (V : α → β → Prop)
    (m : EStateM ε State α) (m' : EStateM ε State β) (s s' : State) : Prop :=
  ResRel er Le L' V s s' (m s) (m' s')

/-- The computations are related from every pair of `L`-low-equivalent states. -/
def PairM {ε α β : Type} (er : Event → Event) (L Le L' : Lab) (V : α → β → Prop)
    (m : EStateM ε State α) (m' : EStateM ε State β) : Prop :=
  ∀ s s', Low L s s' → PairAt er Le L' V m m' s s'

/-- Two effect programs are related (a two-run rule for a program). -/
def ProgPair (er : Event → Event) (L Le L' : Lab) (p q : Prog) : Prop :=
  PairM er L Le L' (fun _ _ => True) p.run q.run

/-- Two-run fact for the model calls of kinds `cs`: the same call from `L`-low states gives the
same result, the same erased events and `L`-low states (a model fact per call kind; a premise of
the rules whose programs make such calls). -/
def CallsPair (er : Event → Event) (cs : List CallKind) (L : Lab) : Prop :=
  ∀ {α : Type} (c : Call α), c.kind ∈ cs → PairM er L L L Eq c.run c.run

/-- Two-run fact for value draws: the same draw from `L`-low states gives the same value. -/
def UndefPair (er : Event → Event) (L : Lab) : Prop :=
  ∀ {α : Type} (u : Undef α) (l : ChoiceLabel), PairM er L L L Eq (u.run l) (u.run l)

/-- The precondition `P` of a step is decided by the public registers of `L` (a premise of the
progress clause: whether a step happens must not depend on secrets). -/
def ReadyPub (pub : List Loc) (P : State → Prop) : Prop :=
  ∀ s s' : State, Agree pub s.regs s'.regs → (P s ↔ P s')

/-- Two-run fact for a memory read at a public address (OPEN model obligation; a premise of the
load rules). From `L`-low states, `Mem_read va n acc` faults in both runs with the same error or
succeeds in both; the read value is unconstrained (it may be secret); the erased events are equal;
`L` is kept (a read writes no register, and a hardware access-flag update is the same in both
runs). The release conditions (alignment, release walk controls, GCS) belong in `L.inv`. -/
def MemReadPair (er : Event → Event) (L : Lab) : Prop :=
  ∀ (va : BitVec 64) (n : Nat) (acc : AccessDescriptor),
    PairM er L L L (fun _ _ => True) (Call.mem (Mem.Call.read va n acc)).run
      (Call.mem (Mem.Call.read va n acc)).run

/-- Two-run fact for a memory write of possibly different values at a public address (OPEN model
obligation; a premise of the store rules). The output label `L'` says which memory stays public
after the write (the caller chooses it, typically dropping the written region from `pubMem`). -/
def MemWritePair (er : Event → Event) (L L' : Lab) : Prop :=
  ∀ (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (v v' : BitVec (n * 8)),
    PairM er L L L' (fun _ _ => True) (Call.mem (Mem.Call.write va n acc v)).run
      (Call.mem (Mem.Call.write va n acc v')).run

/-- CLAIM CONDITION `CC-TR-UNKNOWN` (a modeling assumption of every two-run rule; it cannot be
proved inside the model, and it is not an axiom): UNKNOWN and IMPLEMENTATION DEFINED values the
hardware chooses are chosen independently of secret data. In the model those values are oracle
draws from the choice state, and `Low` makes the choice state and its counters PUBLIC (equal in
both runs), so both runs draw the same values. Architecturally an UNKNOWN value must not reveal
data inaccessible at the current exception level, but within EL0 a choice could still correlate
with an EL0 secret; a claim built on these rules holds only where that does not happen.
`OraclePublic L` states the assumption as it enters the rules; `Std.TwoRun.oraclePublic` shows that
every `Low` relation builds it in. -/
def OraclePublic (L : Lab) : Prop :=
  ∀ s s' : State, Low L s s' → s.choiceState = s'.choiceState ∧ s.choiceOcc = s'.choiceOcc

end IsaWitness.Std.TwoRun
