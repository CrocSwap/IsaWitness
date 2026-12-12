/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.LaneSplitBody
import all IsaWitness.Chip.GB10.LaneSplitBody
import all IsaWitness.Chip.GB10.LaneSplitBase
import all IsaWitness.Chip.GB10.LaneSplitLow
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Cycle.ChainWalk
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Kit.UserView.Defs
import all IsaWitness.Std.Cycle.OutcomeDefs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
open IsaWitness.Std.Forms.SimdStructure IsaWitness.Std.Forms.AddSubShift
namespace IsaWitness.Chip.GB10.LaneSplit
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1800000
@[expose] public def word : BitVec 32 := Ld2Lane.encode fields

private def imageWords : List (Nat × BitVec 64) :=
  [(0, tbl 0x1000), (0x1000, tbl 0x2000), (0x2000, tbl 0x3000),
   (0x3000, page 0x20000), (0x20000, word.zeroExtend 64)]

private noncomputable def image : State := { beforeX with mem := memOfList imageWords }

private theorem imageGet (x : Nat) : image.mem.get? x = lookupList imageWords x := get?_memOfList _ x

private theorem imageMem : memOf image = fun a => (lookupList imageWords a).getD 0 := by
  funext a
  show image.mem.getD a 0 = _
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, imageGet]


private theorem backed (x : Nat) (h : x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000)) :
    Cycle.BackedRam image x := by
  refine ⟨?_, ?_⟩
  · rw [imageGet]; apply lookupList_isSome
    unfold baseLookup; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; rfl
  · unfold isMMIO
    have hx : x >>> 16 = 0 ∨ x >>> 16 = 2 := by rw [shr16]; omega
    rcases hx with hx | hx <;> rw [hx] <;> decide

private theorem cfg_half (va : BitVec 64) :
    cfgAt image va = cfgAt image 0#64 ∨ cfgAt image va = cfgAt image 0xFFFF000000000000#64 := by
  cases h : va.getLsbD 55
  · exact Or.inl (cfgAt_sameVARange _ _ _ (by rw [h]; decide))
  · exact Or.inr (cfgAt_sameVARange _ _ _ (by rw [h]; decide))

private theorem layout_of_ok (c : Translate.Cfg)
    (hc : chainOk (fun a => (lookupList imageWords a).getD 0) c = true) :
    Cycle.ChainLayout c (memOf image) tbM tbM 0x20000 := by
  rw [imageMem]
  simp only [chainOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc] at hc
  obtain ⟨g, ia, b0, t00, t01, n0, t10, t11, n1, t20, t21, n2, lf, nc⟩ := hc
  refine Cycle.chainLayout_iff.2 ⟨?_, ia, (by rw [b0]; rfl), ?_, ?_, ?_, ?_, ⟨lf, nc⟩, (by decide)⟩
  · revert g; cases c.tgx <;> intro g <;> first | rfl | cases g
  · intro l hl; simp only [tbM]; omega
  · intro l hl; simp only [tbM]; omega
  · intro l hl a h1 h2 h3 hne
    have hz : readDesc (fun a => (lookupList imageWords a).getD 0) c.ee a = 0#64 := by
      apply readDesc_zero
      intro i hi
      have hmiss : ∀ p ∈ imageWords, ¬ (p.1 ≤ a + i ∧ a + i < p.1 + 8) := by
        intro p hp
        simp only [imageWords, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [tbM] at h1 h2 hne <;> omega
      rw [lookupList_miss _ _ hmiss]
      unfold baseLookup; split <;> rfl
    rw [hz]; decide
  · intro l hl
    have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨t00, t01, n0⟩
    · exact ⟨t10, t11, n1⟩
    · exact ⟨t20, t21, n2⟩
private theorem chain_lo :
    (cfgAt image 0#64).any (chainOk (fun a => (lookupList imageWords a).getD 0)) = true := by
  decide +kernel

private theorem chain_hi :
    (cfgAt image 0xFFFF000000000000#64).any (chainOk (fun a => (lookupList imageWords a).getD 0)) = true := by
  decide +kernel


private theorem atZero : Cycle.readWordLE image.mem 0x20000 = word := by
  simp only [Cycle.readWordLE, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, imageGet]
  decide +kernel

public theorem imageSat : ∃ s : State, Cycle.readWordLE s.mem 0x20000 = word ∧
    rd64 1#5 s.regs = 0xff8#64 ∧ (projRegs s).vlow 0 = 1#128 :=
  ⟨image,atZero,by decide +kernel,by decide +kernel⟩

end IsaWitness.Chip.GB10.LaneSplit

