/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.MachineViewCode

@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Machine
open IsaWitness.Std.Cycle IsaWitness.Std.Release IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Release.Export.Waypoint IsaWitness.Release.Export.ReadReadyView
set_option autoImplicit false
variable {tg : Bool}
set_option maxRecDepth 20000

private def dataCheck (c : Cfg) (x : BitVec 64) : Bool :=
  !x.getLsbD 55 && readCheck x (Example.mem x) c &&
  (okResult (translate c b ⟨false,false,true,true⟩ x)).isSome &&
  match (translate c b ⟨false,true,false,true⟩ x).leaf with
  | some (_,_,d,_) => !(c.attrs ⟨false,true,false,true⟩ d.toNat).device
  | none => false

private theorem data_of {x : BitVec 64} {c : Cfg}
    (hc : cfgAt (stateFor tg) 0 = some c) (h : dataCheck c x) :
    x.getLsbD 55 = false ∧ el0ReadByte? (stateFor tg) x = some (Example.mem x) ∧
    (el0Write? (stateFor tg) x).isSome ∧ NormalLeaf (stateFor tg) x := by
  simp only [dataCheck,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨lo,r⟩,w⟩,n⟩ := h
  have hx := (cfgAt_sameVARange (stateFor tg) _ 0#64 (lo.trans (by decide))).trans hc
  refine ⟨lo,read_of hx r,?_,?_⟩
  · unfold el0Write?
    rw [hx,mem]
    exact w
  · intro c' hc' l a d t hl
    rw [hx] at hc'
    cases hc'
    rw [mem] at hl
    rw [hl] at n
    simpa only [Bool.not_eq_true'] using n

private def checkRanges (rs : List (BitVec 64 × Nat)) (c : Cfg) : Bool :=
  rs.all fun r => (List.range r.2).all fun i => dataCheck c (r.1 + BitVec.ofNat 64 i)

set_option maxHeartbeats 1800000 in
private theorem ranges_ok : (cfgAt (stateFor tg) 0).any
    (checkRanges (Example.e.loads ++ Example.e.stores)) := by cases tg <;> decide +kernel

theorem data (r : BitVec 64 × Nat) (hr : r ∈ Example.e.loads ++ Example.e.stores)
    (i : Nat) (hi : i < r.2) :
    let x := r.1 + BitVec.ofNat 64 i
    x.getLsbD 55 = false ∧ el0ReadByte? (stateFor tg) x = some (Example.mem x) ∧
      (el0Write? (stateFor tg) x).isSome ∧ NormalLeaf (stateFor tg) x := by
  have h := ranges_ok (tg := tg)
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (total (tg := tg) 0)
  rw [hc] at h
  change checkRanges _ c = true at h
  exact data_of hc (List.all_eq_true.mp (List.all_eq_true.mp h r hr) i (List.mem_range.mpr hi))

def regions : List (BitVec 64 × Nat) :=
  [(Example.B1,64),(Example.B2,64),(Example.PG,32),(0x200000#64,0x80),
    (Example.B + mapSlot,8),(Example.L1,8),(Example.L2 + 0x80#64,8)]

set_option maxHeartbeats 2500000 in
private theorem mirrorCheck : (cfgAt (stateFor tg) 0).any (fun c =>
    regions.all fun r => (List.range r.2).all fun i =>
      let x := r.1 + BitVec.ofNat 64 i
      !x.getLsbD 55 && readCheck x (Example.mem x) c) := by cases tg <;> decide +kernel

theorem heapBytes (a : BitVec 64) (n : Nat) (hr : (a,n) ∈
    regions) (x : BitVec 64)
    (hx : Rep.InRegion a n x) : el0ReadByte? (stateFor tg) x = some (Example.mem x) := by
  have h := mirrorCheck (tg := tg)
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (total (tg := tg) 0)
  rw [hc] at h
  simp only [Option.any,List.all_eq_true,List.mem_range,Bool.and_eq_true,Bool.not_eq_true'] at h
  unfold Rep.InRegion at hx
  have ok := h (a,n) hr (x.toNat - a.toNat) (by dsimp; omega)
  have eq : a + BitVec.ofNat 64 (x.toNat - a.toNat) = x := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  dsimp only at ok
  rw [eq] at ok
  exact read_of ((cfgAt_sameVARange (stateFor tg) x 0#64 (ok.1.trans (by decide))).trans hc) ok.2

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Machine
