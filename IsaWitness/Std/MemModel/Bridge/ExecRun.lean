/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.ExecSC
public section
/-!
# B3: the observed run is a Sail run (`UserCycleSCRun`, derived)

The hardware's ISA fidelity is a deployment premise (named premise, Doug D1684; a hypothesis of
the theorems below, no axiom), stated in observable form (reviewer-2): `HwISA p x s0 m'` says the
hardware ran the Sail program `p` from its initial architectural state `s0` (registers etc.) with
SOME memory `m'`, the run logging `x.log`, its explicit read bytes (replayed from `m'`) being the
observations `x.obs`, and its other reads reading the bytes `x.mem` has there, all read bytes
being present in both memories (`Side`). It does not assume `m' = x.mem`.

`Side`'s scope (reviewer-2 MED-2): instruction fetches and translation-table walks are not events
of the cat port, so no consistency axiom constrains them; `Side` assumes they read the trace's
memory. That excludes self- or cross-modifying code without the IC + ISB protocol, and stale-TLB
or walk-incoherence effects.

`userCycleSCRun`: from `HwISA`, a `Cat.Consistent` execution realizing `x` (B3c:
`obs_eq_replay`) and `ReadLogged p`, the Sail run of `p` from `s0` with the trace's memory is
that run: the same result and final state up to the memory replay, and it logs `x.log`
(`UserCycleSCRun`, the full run equality; reviewer-2 MED-1).

OPEN (oracle form, raised with Doug): "the hardware, answering each read with its observation,
executes exactly Sail's run" needs a read-oracle (or value-carrying log) semantics of the model,
since a read's value is not observable in a run. Estimate: a model-side hook in the vendored
runtime (`readBytes` consulting an oracle) plus a closure property over the `__TopLevel` cone
with the R0 builder (11.7k functions, about 40 s): about 3 to 5 pieces after the hook exists.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)

namespace IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false
open Thread

/-- The read value of a byte access (`none` for a write). -/
@[expose] def rv (b : BAcc) : Option (BitVec 8) := if b.isWrite then none else some b.val

/-- The observations of a hardware run, per byte access. -/
@[expose] def obsList (x : HwTrace) : List (Option (BitVec 8)) :=
  List.ofFn fun i : Fin x.bs.length => if x.bs[i].isWrite then none else some (x.obs i)

/-- Side conditions on the reads of a log run from two memories: bytes of classified reads are
present in both, and other reads (instruction fetches, unclassified kinds) read equal bytes. -/
@[expose] def Side (cls : AccCls) : Mem → Mem → List Sail.ConcurrencyInterfaceV1.Event → Prop
  | _, _, [] => True
  | m1, m2, e :: es =>
    (match e with
      | .memRead pa n _ (.AK_ifetch _) _ => ∀ i, i < n → m1.get? (pa + i) = m2.get? (pa + i)
      | .memRead pa n _ kd _ =>
        if (cls kd).isSome then
          ∀ i, i < n → (m1.get? (pa + i)).isSome ∧ (m2.get? (pa + i)).isSome
        else ∀ i, i < n → m1.get? (pa + i) = m2.get? (pa + i)
      | _ => True) ∧ Side cls (applyEvent m1 e) (applyEvent m2 e) es

/-- **HwISA** (deployment premise, Doug D1684): the hardware ran `p` from its initial state `s0`
with memory `m'`, logging `x.log`, its explicit read bytes being the observations, and its other
reads agreeing with `x.mem` (`Side`; scope in the module doc). -/
@[expose] def HwISA {α : Type} (p : M α) (x : HwTrace) (s0 : St) (m' : Mem) : Prop :=
  newEvents {s0 with mem := m'} (p {s0 with mem := m'}) = x.log ∧
    (bytesOfLog armCls x.log m' 0 0).map rv = obsList x ∧ Side armCls m' x.mem x.log

/-- **UserCycleSCRun**: the Sail run of `p` from `s0` with the trace's memory is the hardware's
run (same result and final state, memory replayed from `x.mem`), and it logs the trace's log. -/
@[expose] def UserCycleSCRun {α : Type} (p : M α) (x : HwTrace) (s0 : St) (m' : Mem) : Prop :=
  p {s0 with mem := x.mem} = withMem (replayWrites x.log x.mem) (p {s0 with mem := m'}) ∧
    newEvents {s0 with mem := x.mem} (p {s0 with mem := x.mem}) = x.log

theorem rv_reads_both (m : Mem) (pa n : Nat) (k : Explicit_access_kind) (acc inst : Nat) (flag scalable nt : Bool) :
    (bytesOfAccess false (readList m pa n) k acc inst flag scalable nt).map rv =
      (List.range n).map fun i => some (m.getD (pa + i) 0) := by
  simp [bytesOfAccess, readList, rv, Function.comp_def]

theorem rv_reads_marked (m : Mem) (pa n : Nat) (k : Explicit_access_kind) (acc inst : Nat) (flag : Bool) :
    (bytesOfAccess false (readList m pa n) k acc inst flag).map rv =
      (List.range n).map fun i => some (m.getD (pa + i) 0) :=
  rv_reads_both m pa n k acc inst flag false false

theorem rv_reads (m : Mem) (pa n : Nat) (k : Explicit_access_kind) (acc inst : Nat) :
    (bytesOfAccess false (readList m pa n) k acc inst).map rv =
      (List.range n).map fun i => some (m.getD (pa + i) 0) :=
  rv_reads_marked m pa n k acc inst false

theorem rv_writes_scalable (l : List (Nat × BitVec 8)) (k : Explicit_access_kind) (acc inst : Nat) (sc : Bool) :
    (bytesOfAccess true l k acc inst false sc).map rv = l.map fun _ => none := by
  simp [bytesOfAccess, rv, Function.comp_def]

theorem rv_writes (l : List (Nat × BitVec 8)) (k : Explicit_access_kind) (acc inst : Nat) :
    (bytesOfAccess true l k acc inst).map rv = l.map fun _ => none :=
  rv_writes_scalable l k acc inst false

theorem getD_agree {m1 m2 : Mem} {a : Nat} (h1 : (m1.get? a).isSome) (h2 : (m2.get? a).isSome)
    (h : m1.getD a 0 = m2.getD a 0) : m1.get? a = m2.get? a := by
  simp only [Std.ExtHashMap.get?_eq_getElem?] at h1 h2 ⊢
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?] at h
  cases e1 : m1[a]? <;> cases e2 : m2[a]? <;> simp_all

/-- Equal explicit read values and the side conditions give `ReadsAgree`. -/
theorem readsAgree_of_rv (cls : AccCls) : ∀ (log : List Sail.ConcurrencyInterfaceV1.Event)
    (m1 m2 : Mem) (acc inst : Nat),
    (bytesOfLog cls log m1 acc inst).map rv = (bytesOfLog cls log m2 acc inst).map rv →
    Side cls m1 m2 log → ReadsAgree m1 m2 log
  | [], _, _, _, _, _, _ => trivial
  | e :: es, m1, m2, acc, inst, hv, ⟨hs, hrest⟩ => by
    cases e with
    | memRead pa n va kd tag =>
      cases kd with
      | AK_ifetch u =>
        exact ⟨hs, readsAgree_of_rv cls es _ _ acc (inst + 1) hv hrest⟩
      | AK_explicit k0 =>
        simp only [bytesOfLog] at hv
        simp only at hs
        split at hv
        · rename_i k hk
          rw [hk] at hs; simp only [Option.isSome_some, ite_true] at hs
          rw [List.map_append, List.map_append, rv_reads_both, rv_reads_both] at hv
          obtain ⟨h1, h2⟩ := List.append_inj hv (by simp)
          refine ⟨fun i hi => getD_agree (hs i hi).1 (hs i hi).2 ?_,
            readsAgree_of_rv cls es _ _ _ _ h2 hrest⟩
          have := congrArg (fun l => l[i]?) h1
          simpa [hi] using this
        · rename_i hk
          rw [hk] at hs; simp only [Option.isSome_none] at hs
          exact ⟨hs, readsAgree_of_rv cls es _ _ _ _ hv hrest⟩
      | AK_ttw u =>
        simp only [bytesOfLog] at hv
        simp only at hs
        split at hv
        · rename_i k hk
          rw [hk] at hs; simp only [Option.isSome_some, ite_true] at hs
          rw [List.map_append, List.map_append, rv_reads_both, rv_reads_both] at hv
          obtain ⟨h1, h2⟩ := List.append_inj hv (by simp)
          refine ⟨fun i hi => getD_agree (hs i hi).1 (hs i hi).2 ?_,
            readsAgree_of_rv cls es _ _ _ _ h2 hrest⟩
          have := congrArg (fun l => l[i]?) h1
          simpa [hi] using this
        · rename_i hk
          rw [hk] at hs; simp only [Option.isSome_none] at hs
          exact ⟨hs, readsAgree_of_rv cls es _ _ _ _ hv hrest⟩
      | AK_arch a =>
        simp only [bytesOfLog] at hv
        simp only at hs
        split at hv
        · rename_i k hk
          rw [hk] at hs; simp only [Option.isSome_some, ite_true] at hs
          rw [List.map_append, List.map_append, rv_reads_both, rv_reads_both] at hv
          obtain ⟨h1, h2⟩ := List.append_inj hv (by simp)
          refine ⟨fun i hi => getD_agree (hs i hi).1 (hs i hi).2 ?_,
            readsAgree_of_rv cls es _ _ _ _ h2 hrest⟩
          have := congrArg (fun l => l[i]?) h1
          simpa [hi] using this
        · rename_i hk
          rw [hk] at hs; simp only [Option.isSome_none] at hs
          exact ⟨hs, readsAgree_of_rv cls es _ _ _ _ hv hrest⟩
    | memWrite pa n va kd val tag =>
      cases val with
      | none => exact ⟨trivial, readsAgree_of_rv cls es _ _ acc inst hv hrest⟩
      | some v =>
        simp only [bytesOfLog] at hv
        split at hv
        · rw [List.map_append, List.map_append] at hv
          obtain ⟨-, h2⟩ := List.append_inj hv (by simp [bytesOfAccess])
          exact ⟨trivial, readsAgree_of_rv cls es _ _ _ _ h2 hrest⟩
        · exact ⟨trivial, readsAgree_of_rv cls es _ _ _ _ hv hrest⟩
    | _ => exact ⟨trivial, readsAgree_of_rv cls es _ _ acc inst hv hrest⟩

/-- B3c in list form: the read values of the trace's bytes are the observations. -/
theorem rv_eq_obs (v : Variant) (x : HwTrace) (ex : CandidateExec (BEv x.bs))
    (hR : RealizesTrace x ex) (hc : Cat.Consistent v ex)
    (hcov : ∀ e ∈ x.log, Covered armCls e) (hrange : ∀ e ∈ x.log, InRange e) :
    x.bs.map rv = obsList x := by
  apply List.ext_getElem (by simp [obsList])
  intro i h1 h2
  have hi : i < x.bs.length := by simpa using h1
  simp only [List.getElem_map, obsList, List.getElem_ofFn, rv, Fin.getElem_fin]
  by_cases hw : x.bs[i].isWrite = true
  · simp [hw]
  · have hr : x.bs[i].isWrite = false := by simpa using hw
    have := obs_eq_replay v x ex hR hc hcov hrange ⟨i, hi⟩ (by simpa using hr)
    simp only [Fin.getElem_fin] at this
    simp [hr, this]

/-- **The observed run is a Sail run.** Under `HwISA p x s0 m'`, a `Cat.Consistent` execution
realizing `x`, and `ReadLogged p`, the Sail run of `p` from `s0` with `x.mem` is the hardware's
run (`UserCycleSCRun`). -/
theorem userCycleSCRun {α : Type} (p : M α) (hp : ReadLogged p) (v : Variant) (x : HwTrace)
    (ex : CandidateExec (BEv x.bs)) (hR : RealizesTrace x ex) (hc : Cat.Consistent v ex)
    (hcov : ∀ e ∈ x.log, Covered armCls e) (hrange : ∀ e ∈ x.log, InRange e)
    (s0 : St) (m' : Mem) (hisa : HwISA p x s0 m') : UserCycleSCRun p x s0 m' := by
  obtain ⟨hlog, hobs, hside⟩ := hisa
  let s : St := {s0 with mem := m'}
  have hagree : ReadsAgree s.mem x.mem (newEvents s (p s)) := by
    rw [hlog]
    exact readsAgree_of_rv armCls x.log m' x.mem 0 0
      (hobs.trans (rv_eq_obs v x ex hR hc hcov hrange).symm) hside
  have hrun := hp.2 s x.mem hagree
  rw [hlog] at hrun
  have hs : ({s with mem := x.mem} : St) = {s0 with mem := x.mem} := rfl
  rw [hs] at hrun
  refine ⟨hrun, ?_⟩
  rw [hrun]
  unfold newEvents
  rw [finSt_withMem]
  exact hlog

end IsaWitness.Std.MemModel.Bridge
