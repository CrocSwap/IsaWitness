/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.WriteBack.Forward
public import IsaWitness.Release.WriteBack.Words
@[expose] public section
open IsaWitness.Std.MemModel
namespace IsaWitness.Release.WriteBack
open Bridge Bridge.Thread
open Conformance (RunEv)
set_option autoImplicit false

/-- Disjoint ranges for different sums, then the step distinguishes equal sums. -/
def accessId (step acc : Nat) : Nat := (step + acc) * (step + acc) + step

/-- A mark identifies the step and the access within its log uniquely. -/
theorem accessId_inj {i a j b : Nat} (h : accessId i a = accessId j b) : i = j ∧ a = b := by
  have lt (x y z t : Nat) (e : x + y < z + t) : accessId x y < accessId z t := by
    have u := Nat.mul_le_mul e e
    simp only [Nat.succ_eq_add_one, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at u
    unfold accessId
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  have e : i + a = j + b := Nat.le_antisymm
    (Nat.le_of_not_lt fun l => Nat.ne_of_lt (lt _ _ _ _ l) h.symm)
    (Nat.le_of_not_lt fun l => Nat.ne_of_lt (lt _ _ _ _ l) h)
  unfold accessId at h
  rw [e] at h
  omega

def read4 (m : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat) : Option Nat := do
  let a ← m[pa]?
  let b ← m[pa+1]?
  let c ← m[pa+2]?
  let d ← m[pa+3]?
  return a.toNat + 256*b.toNat + 65536*c.toNat + 16777216*d.toNat

/-- Replay preceding writes. Count even malformed fetches to detect ambiguity. -/
def fetches : List Sail.ConcurrencyInterfaceV1.Event → Std.ExtHashMap Nat (BitVec 8) → List (Option Nat)
  | [], _ => []
  | e :: es, m =>
    let tail := fetches es (applyEvent m e)
    match e with
    | .memRead pa n _ (.AK_ifetch _) _ => (if n = 4 then read4 m pa else none) :: tail
    | _ => tail

def fetched (x : HwTrace) : Option Nat :=
  match fetches x.log x.mem with
  | [v] => v
  | _ => none

/-- Same byte pairing as rmwB, lifted to the entire read access. -/
def partner (x : HwTrace) (acc : Nat) : Bool :=
  decide (∃ i j : Fin x.bs.length, x.bs[i].acc = acc ∧ i < j ∧ x.bs[i].isWrite = false ∧
    x.bs[j].isWrite = true ∧ x.bs[i].atomic = true ∧ x.bs[j].atomic = true ∧
    x.bs[i].inst = x.bs[j].inst ∧ x.bs[i].addr = x.bs[j].addr)

/-- Missing or ambiguous fetch, absent byte or unknown word keeps the optional write
with Release false. The weak direction for whole fresh accesses is relax_allowed. -/
def byteMark (step : Nat) (x : HwTrace) (i : Fin x.bs.length) : Option (Nat × Bool) :=
  let r := x.bs[i]
  if r.atomic && !r.isWrite && !partner x r.acc then
    some (accessId step r.acc, ((fetched x).bind decodeRelease).getD false)
  else none

def stepMarks (n : Nat) (s : RunStep) : Failures s.toIface.evType :=
  match s with
  | .atomic .. => fun _ => none
  | .cycle x => fun e => match e.val with
    | .inl k => byteMark n x k
    | .inr _ => none

def marks (T : RunTrace) : Failures (RunEv T.toIface)
  | .init _ => none
  | .step i e => stepMarks i.val T.steps[stepFinOf T i] (toIface_step_get T i ▸ e)

namespace Computed
open Conformance

abbrev Runs := RunTrace → (Nat → Nat) → Prop

def MT (C : ChipMemConfig) (runs : Runs) :=
  ∀ T t, runs T t → Allowed C.variant (mt T.toIface t) (marks T)

def MTA (C : ChipMemConfig) (runs : Runs) :=
  ∀ T t, runs T t → Ordered C.variant (mt T.toIface t) (marks T) (atomicBoundaryOrderMT T.toIface)

def MTB (C : ChipMemConfig) (runs : Runs) :=
  ∀ T t, runs T t → Ordered C.variant (mt T.toIface t) (marks T) (boundaryOrderMT T.toIface t)

def MTX (C : ChipMemConfig) (runs : Runs) :=
  ∀ T t, runs T t → Allowed C.variant (exclusive T.toIface t) (marks T)

def BarRun (v : Variant) (T : RunTrace) (t : Nat → Nat) (bs : Nat → List BarrierKind) :=
  WriteBack.BarRun v T.toIface t bs (marks T)

def V2B (C : ChipMemConfig) (runs : RunTrace → Prop) :=
  ∀ T, runs T → Ordered C.variant (single T.toIface) (marks T) (boundaryOrder T.toIface)

end Computed
end IsaWitness.Release.WriteBack
