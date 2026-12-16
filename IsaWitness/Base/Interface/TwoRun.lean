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

/-- Low equivalence under `L`. The draw state is always public: the runs draw the same values. -/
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


/-! ## State-Invariant Two-Run Layer (D1678, Additive)

Extends `Lab` (`inv : Regs → Prop`) to `SLab` carrying a full `State → Prop`
invariant `sinv` (such as `TablesPublic L.pubMem`, which depends on `s.mem`).
Every existing `Lab` embeds via `SLab.ofLab`.
-/

/-- State-invariant labelling: `Lab` plus a full `State → Prop` invariant
    `sinv` (e.g. `TablesPublic`, page-table/memory invariants). -/
structure SLab where
  lab : Lab
  sinv : State → Prop := fun _ => True

/-- Embed a register-only `Lab` into `SLab` with trivial `sinv`. -/
def SLab.ofLab (L : Lab) : SLab :=
  { lab := L, sinv := fun _ => True }

/-- Drop public locations overlapping `ws` while preserving `sinv`. -/
def SLab.drop (S : SLab) (ws : List Loc) : SLab :=
  { S with lab := S.lab.drop ws }

/-- State-invariant low equivalence: `Low S.lab s s'` plus `S.sinv s` and
    `S.sinv s'`. -/
def SLow (S : SLab) (s s' : State) : Prop :=
  Low S.lab s s' ∧ S.sinv s ∧ S.sinv s'

/-- `S` is at least as strong as `S'`. -/
def SLab.Le (S S' : SLab) : Prop :=
  ∀ s s' : State, SLow S s s' → SLow S' s s'

/-- State-invariant related results. -/
def SResRel {ε α β : Type} (er : Event → Event) (Se S' : SLab) (V : α → β → Prop)
    (s s' : State) : EStateM.Result ε State α → EStateM.Result ε State β → Prop
  | .ok a t, .ok b t' => V a b ∧ SameObs er s t s' t' ∧ SLow S' t t'
  | .error e t, .error e' t' => e = e' ∧ SameObs er s t s' t' ∧ SLow Se t t'
  | _, _ => False

/-- State-invariant pairing at a specific state pair `(s, s')`. -/
def SPairAt {ε α β : Type} (er : Event → Event) (Se S' : SLab) (V : α → β → Prop)
    (m : EStateM ε State α) (m' : EStateM ε State β) (s s' : State) : Prop :=
  SResRel er Se S' V s s' (m s) (m' s')

/-- State-invariant pairing from every `SLow S` pair. -/
def SPairM {ε α β : Type} (er : Event → Event) (S Se S' : SLab) (V : α → β → Prop)
    (m : EStateM ε State α) (m' : EStateM ε State β) : Prop :=
  ∀ s s', SLow S s s' → SPairAt er Se S' V m m' s s'

/-- State-invariant two-run rule for effect programs. -/
def SProgPair (er : Event → Event) (S Se S' : SLab) (p q : Prog) : Prop :=
  SPairM er S Se S' (fun _ _ => True) p.run q.run

/-- State-invariant model-call pairing for call kinds `cs`. -/
def SCallsPair (er : Event → Event) (cs : List CallKind) (S : SLab) : Prop :=
  ∀ {α : Type} (c : Call α), c.kind ∈ cs → SPairM er S S S Eq c.run c.run

/-- State-invariant draw pairing for `Undef` draws. -/
def SUndefPair (er : Event → Event) (S : SLab) : Prop :=
  ∀ {α : Type} (u : Undef α) (l : ChoiceLabel), SPairM er S S S Eq (u.run l) (u.run l)

/-- Precondition `P` is decided by `SLow S` (generalizing `ReadyPub` to
    state-level invariants). -/
def SReadyPub (S : SLab) (P : State → Prop) : Prop :=
  ∀ s s' : State, SLow S s s' → (P s ↔ P s')

/-- State-invariant memory-read pairing at a public address (D1678 target:
    discharged when `memReadLocs ⊆ S.lab.pub` and `S.sinv` carries
    `TablesPublic S.lab.pubMem`). -/
def SMemReadPair (er : Event → Event) (S : SLab) : Prop :=
  ∀ (va : BitVec 64) (n : Nat) (acc : AccessDescriptor),
    SPairM er S S S (fun _ _ => True) (Call.mem (Mem.Call.read va n acc)).run
      (Call.mem (Mem.Call.read va n acc)).run

/-- State-invariant memory-write pairing at a public address. -/
def SMemWritePair (er : Event → Event) (S S' : SLab) : Prop :=
  ∀ (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (v v' : BitVec (n * 8)),
    SPairM er S S S' (fun _ _ => True) (Call.mem (Mem.Call.write va n acc v)).run
      (Call.mem (Mem.Call.write va n acc v')).run

/-- State-invariant invariant `P` is insensitive to `choiceOcc` updates. -/
def SInvOccIndep (P : State → Prop) : Prop :=
  ∀ (s : State) (f : Std.ExtHashMap Nat Nat → Std.ExtHashMap Nat Nat),
    P s → P { s with choiceOcc := f s.choiceOcc }

end IsaWitness.Std.TwoRun
