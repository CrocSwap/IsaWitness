/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.MachineStart
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.CodeImage
public import IsaWitness.Release.Export.ReadReadyView

@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Machine
open IsaWitness.Std.Cycle IsaWitness.Std.Release IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Release.Export.Waypoint IsaWitness.Release.Export.ReadReadyView
set_option autoImplicit false
set_option maxRecDepth 20000

private def readCheck (x : BitVec 64) (v : BitVec 8) (c : Cfg) : Bool :=
  match okResult (translate c b ⟨false,true,false,true⟩ x) with
  | some (p, none) => !isMMIO p && decide (0x20000 ≤ p ∧ p < leafEnd) && b p == v
  | _ => false

private theorem read_of {x : BitVec 64} {v : BitVec 8} {c : Cfg}
    (hc : cfgAt stA x = some c) (h : readCheck x v c) : el0ReadByte? stA x = some v := by
  unfold readCheck at h
  split at h
  · rename_i p hr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hm,hp⟩,rfl⟩ := h
    unfold el0ReadByte?
    rw [hc,mem]
    simp only [Bind.bind, Option.bind, hr, need, hm, Bool.not_false, ite_true, applyUpdate]
    rw [stA, EntryW11.initial_mem, get?_mkMem, ite_eq_left ((in_ram p).mpr (.inr hp))]
  · cases h

private def codeCheck (o : BitVec 64) (im : Nat → BitVec 8) (c : Cfg) (i : Nat) : Bool :=
  let x := base + o + BitVec.ofNat 64 i
  !x.getLsbD 55 && readCheck x (im i) c &&
    (okResult (translate c b ⟨true,false,false,true⟩ x)).isSome

set_option maxHeartbeats 1800000 in
private theorem codeDec_ok :
    (cfgAt stA 0).any (fun c => (List.range decLen).all (codeCheck entry imgDec c)) := by
  decide +kernel

set_option maxHeartbeats 1800000 in
private theorem codeMf_ok :
    (cfgAt stA 0).any (fun c => (List.range mfLen).all (codeCheck mfEntry imgMf c)) := by
  decide +kernel

private theorem code_of {o : BitVec 64} {im : Nat → BitVec 8} {n : Nat}
    (h : (cfgAt stA 0).any (fun c => (List.range n).all (codeCheck o im c))) :
    Step.CodeImg (seeReset stA) (base + o) n im := by
  rw [reset]
  intro i hi
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (total 0)
  rw [hc] at h
  have ok := List.all_eq_true.mp (show (List.range n).all (codeCheck o im c) = true from h)
    i (List.mem_range.mpr hi)
  simp only [codeCheck,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨lo,r⟩,f⟩ := ok
  have hx := (cfgAt_sameVARange stA _ 0#64 (lo.trans (by decide))).trans hc
  refine ⟨read_of hx r, ?_, fun c' hc' => readsBacked _ c' hc' _⟩
  unfold el0FetchPA?
  rw [hx,mem]
  cases hr : okResult (translate c b ⟨true,false,false,true⟩
    (base + o + BitVec.ofNat 64 i)) with
  | none => rw [hr] at f; cases f
  | some p => simp [hr]

theorem codeDec : Step.CodeImg (seeReset stA) (base + entry) decLen imgDec := code_of codeDec_ok

theorem codeMf : Step.CodeImg (seeReset stA) (base + mfEntry) mfLen imgMf := code_of codeMf_ok

private def dataCheck (c : Cfg) (x : BitVec 64) : Bool :=
  !x.getLsbD 55 && readCheck x (Example.mem x) c &&
  (okResult (translate c b ⟨false,false,true,true⟩ x)).isSome &&
  match (translate c b ⟨false,true,false,true⟩ x).leaf with
  | some (_,_,d,_) => !(c.attrs ⟨false,true,false,true⟩ d.toNat).device
  | none => false

private theorem data_of {x : BitVec 64} {c : Cfg}
    (hc : cfgAt stA 0 = some c) (h : dataCheck c x) :
    x.getLsbD 55 = false ∧ el0ReadByte? stA x = some (Example.mem x) ∧
    (el0Write? stA x).isSome ∧ NormalLeaf stA x := by
  simp only [dataCheck,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨lo,r⟩,w⟩,n⟩ := h
  have hx := (cfgAt_sameVARange stA _ 0#64 (lo.trans (by decide))).trans hc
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
private theorem ranges_ok : (cfgAt stA 0).any
    (checkRanges (Example.e.loads ++ Example.e.stores)) := by decide +kernel

theorem data (r : BitVec 64 × Nat) (hr : r ∈ Example.e.loads ++ Example.e.stores)
    (i : Nat) (hi : i < r.2) :
    let x := r.1 + BitVec.ofNat 64 i
    x.getLsbD 55 = false ∧ el0ReadByte? stA x = some (Example.mem x) ∧
      (el0Write? stA x).isSome ∧ NormalLeaf stA x := by
  have h := ranges_ok
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (total 0)
  rw [hc] at h
  change checkRanges _ c = true at h
  exact data_of hc (List.all_eq_true.mp (List.all_eq_true.mp h r hr) i (List.mem_range.mpr hi))

def regions : List (BitVec 64 × Nat) :=
  [(Example.B1,64),(Example.B2,64),(Example.PG,32),(0x200000#64,0x80),
    (Example.B + mapSlot,8),(Example.L1,8),(Example.L2 + 0x80#64,8)]

set_option maxHeartbeats 2500000 in
private theorem mirrorCheck : (cfgAt stA 0).any (fun c =>
    regions.all fun r => (List.range r.2).all fun i =>
      let x := r.1 + BitVec.ofNat 64 i
      !x.getLsbD 55 && readCheck x (Example.mem x) c) := by decide +kernel

theorem heapBytes (a : BitVec 64) (n : Nat) (hr : (a,n) ∈
    regions) (x : BitVec 64)
    (hx : Rep.InRegion a n x) : el0ReadByte? stA x = some (Example.mem x) := by
  have h := mirrorCheck
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (total 0)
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
  exact read_of ((cfgAt_sameVARange stA x 0#64 (ok.1.trans (by decide))).trans hc) ok.2

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Machine
