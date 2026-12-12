/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrEntrySat
public import IsaWitness.Chip.GB10.SveFetchFrame
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.Ld1bBrReady
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryMemory
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Cycle.ChainWalk
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SimdReg.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.SveFetchExample
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private def instruction (u : Bool) : BitVec 32 :=
  if u then 0xa4004000#32 else 0x0420e3e0#32

private def descs (u : Bool) : List (Nat × BitVec 64) :=
  [(0, tbl 0x1000), (0x1000, tbl 0x2000), (0x2000, tbl 0x3000), (0x3000, page 0x20000), (0x20000, (instruction u).zeroExtend 64)]

private noncomputable def st (u : Bool) : State := { CntbRegistry.start with regs := Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs, mem := memOfList (descs u) }

private theorem get?_st {u : Bool} (x : Nat) : (st u).mem.get? x = lookupList (descs u) x := get?_memOfList _ x

private theorem memOf_st {u : Bool} : memOf (st u) = fun a => (lookupList (descs u) a).getD 0 := by
  funext a
  show (st u).mem.getD a 0 = _
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, get?_st]


private theorem backed {u : Bool} (x : Nat) (h : x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000)) :
    Cycle.BackedRam (st u) x := by
  refine ⟨?_, ?_⟩
  · rw [get?_st]; apply lookupList_isSome
    unfold baseLookup; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; rfl
  · unfold isMMIO
    have hx : x >>> 16 = 0 ∨ x >>> 16 = 2 := by rw [shr16]; omega
    rcases hx with hx | hx <;> rw [hx] <;> decide

private theorem cfg_half {u : Bool} (va : BitVec 64) :
    cfgAt (st u) va = cfgAt (st u) 0#64 ∨ cfgAt (st u) va = cfgAt (st u) 0xFFFF000000000000#64 := by
  cases h : va.getLsbD 55
  · exact Or.inl (cfgAt_sameVARange _ _ _ (by rw [h]; decide))
  · exact Or.inr (cfgAt_sameVARange _ _ _ (by rw [h]; decide))

private theorem layout_of_ok {u : Bool} (c : Translate.Cfg)
    (hc : chainOk (fun a => (lookupList (descs u) a).getD 0) c = true) :
    Cycle.ChainLayout c (memOf (st u)) tbM tbM 0x20000 := by
  rw [memOf_st]
  simp only [chainOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc] at hc
  obtain ⟨g, ia, b0, t00, t01, n0, t10, t11, n1, t20, t21, n2, lf, nc⟩ := hc
  refine Cycle.chainLayout_iff.2 ⟨?_, ia, (by rw [b0]; rfl), ?_, ?_, ?_, ?_, ⟨lf, nc⟩, (by decide)⟩
  · revert g; cases c.tgx <;> intro g <;> first | rfl | cases g
  · intro l hl; simp only [tbM]; omega
  · intro l hl; simp only [tbM]; omega
  · intro l hl a h1 h2 h3 hne
    have hz : readDesc (fun a => (lookupList (descs u) a).getD 0) c.ee a = 0#64 := by
      apply readDesc_zero
      intro i hi
      have hmiss : ∀ p ∈ descs u, ¬ (p.1 ≤ a + i ∧ a + i < p.1 + 8) := by
        intro p hp
        cases u <;> simp only [descs, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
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
private theorem chain_lo {u : Bool} :
    (cfgAt (st u) 0#64).any (chainOk (fun a => (lookupList (descs u) a).getD 0)) = true := by
  cases u <;> decide +kernel

private theorem chain_hi {u : Bool} :
    (cfgAt (st u) 0xFFFF000000000000#64).any (chainOk (fun a => (lookupList (descs u) a).getD 0)) = true := by
  cases u <;> decide +kernel

end IsaWitness.Chip.GB10.SveFetchExample
