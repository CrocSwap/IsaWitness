/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Result
public import IsaWitness.Release.TwoRun.CalleeSummary.Meta.Bounds
public import IsaWitness.Release.Export.SvebAbiView
public import IsaWitness.Release.Export.UserCallView

@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Release.Export
open IsaWitness.Release.Export.UserCallView
open IsaWitness.Std.UserView.Abi (VA View addr)
open IsaWitness.Release.Export.CalleeSummary.Alloc (tpidr)
set_option autoImplicit false

private theorem available {v : View} {p : VA} {n u : Nat}
    (h : IsaWitness.Std.UserView.Abi.readLE v p n = some u) :
    ∀ j < n, v.mem (addr p j) = some ((v.mem (addr p j)).getD 0#8) := by
  induction n generalizing p u with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [IsaWitness.Std.UserView.Abi.readLE] at h
    cases hp : v.mem p with
    | none => simp [hp] at h
    | some b =>
      cases ht : IsaWitness.Std.UserView.Abi.readLE v (addr p 1) n with
      | none => simp [hp, ht] at h
      | some t =>
        intro j hj
        cases j with
        | zero => simp [addr, hp]
        | succ j =>
          have step : addr p (j+1) = addr (addr p 1) j := by
            simp [addr, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)]
          rw [step]
          exact ih ht j (by omega)

/-- On a successful view read, the warm trace's byte-map interpretation uses exactly
the observed bytes, never the default for an absent byte. -/
theorem view_word {v : View} {p x : VA} (h : Meta.rd64 v p = some x) :
    readLE (fun a => (v.mem a).getD 0#8) p 8 = x := by
  unfold Meta.rd64 at h
  cases hv : IsaWitness.Std.UserView.Abi.readLE v p 8 with
  | none => simp [hv] at h
  | some u =>
    have eq := SvebAbiView.read64_of_bytes (readLE (fun a => (v.mem a).getD 0#8) p 8) v 0 p
      (fun i hi => by
        rw [available hv i hi]
        simpa [addr] using field_readLE (fun a => (v.mem a).getD 0#8) p 8 i hi)
    change IsaWitness.Std.UserView.Abi.read64 v p = some x at h
    rw [h] at eq
    simpa using (Option.some.inj eq).symm

theorem view_count {v : View} {p : VA} {u : Nat}
    (h : IsaWitness.Std.UserView.Abi.readLE v p 4 = some u) :
    (readLE (fun a => (v.mem a).getD 0#8) p 4).toNat = u := by
  have eq := SvebAbiView.readLE_of_bytes (readLE (fun a => (v.mem a).getD 0#8) p 4) v 4 0 p
    (fun i hi => by
      rw [available h i hi]
      simpa [addr] using field_readLE (fun a => (v.mem a).getD 0#8) p 4 i hi)
  rw [h] at eq
  simpa using (Option.some.inj eq).symm

/-- Match the actual TLS pointer, slot, page, chain and count to the five reads of
the selected trajectory. The shape depends only on the allocator's view. -/
theorem chosen_fields (lb : VA) (s : State) {heap a nx : VA} {q : Meta.PageS}
    (size : (userCallView s).gpr 0 = 40#64)
    (tls : Meta.rd64 (userCallView s).toView (addr (userCallView s).tpidr 40) = some heap)
    (slot : Meta.rd64 (userCallView s).toView (addr heap 320) = some q.g.base)
    (page : Meta.PageMeta (userCallView s).toView q.g q.free q.loc q.alloc)
    (head : Meta.rd64 (userCallView s).toView (addr q.g.base 8) = some a)
    (nz : a ≠ 0#64) (link : Meta.rd64 (userCallView s).toView a = some nx) :
    let e := chosen lb s
    e.size = 40#64 ∧ e.heap = heap ∧ e.pg = q.g.base ∧ e.base = a ∧ e.next = nx ∧
      e.used.toNat = q.alloc.length := by
  let m : ByteMap := fun x => ((userCallView s).mem x).getD 0#8
  let e := chosen lb s
  have sz : e.size = 40#64 := by
    change ((userCallView s).gpr 0 |>.setWidth 32 |>.setWidth 64) = _
    rw [size]
    rfl
  have heapEq : e.heap = heap := by
    change (readLE m (addr (userCallView s).tpidr 32) 16).extractLsb' 64 64 = _
    have eq := readLE_slice m 16 8 8 (addr (userCallView s).tpidr 32) (by decide)
    have step : addr (userCallView s).tpidr 32 + BitVec.ofNat 64 8 =
        addr (userCallView s).tpidr 40 := by unfold addr; rw [BitVec.add_assoc]; rfl
    rw [step] at eq
    exact eq.symm.trans (view_word tls)
  have sl : e.slot = addr heap 320 := by
    unfold Ent.slot Ent.rounded
    rw [heapEq, sz, BitVec.add_assoc]
    rfl
  have pg : e.pg = q.g.base := by
    change readLE m e.slot 8 = _
    rw [sl]
    exact view_word slot
  have base : e.base = a := by
    change readLE m (addr e.pg 8) 8 = _
    rw [pg]
    exact view_word head
  refine ⟨sz, heapEq, pg, base, ?_, ?_⟩
  · change (if e.base = 0#64 then 0#64 else readLE m e.base 8) = _
    rw [base, ite_eq_right nz]
    exact view_word link
  · change (readLE m (addr e.pg 16) 4).toNat = _
    rw [pg]
    exact view_count page.2.2.2.2.2.2.2.2

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
end
