/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.L6.L3A.W11L.Ram
public import IsaWitness.Release.Export.SvebViewKeep
public import IsaWitness.Release.Export.LtbWitness
/-!
# [X] The post-seal lessThanBit entry state at a realistic signer launch (Doug D2081/D2083)

The signer loaded at `lb = 0x10000` (`mmap_min_addr`, a valid user base): the card is at `lb +
0x1a5240 = 0x1b5240`, on VA page `0x1b5000`, the one page `W11L`'s single-leaf tables map (PA
`0x20000`). Everything the card window needs is on that page: object A at `0x1b5000` (limbs at
`+8`), object B at `0x1b5040` (disjoint), the seal frame record at `x29 = 0x1b5100` (saved LR `lb +
0x12e91c = 0x13e91c` at `+8`), the main thread's `struct rseq` at `0x1b5140` (32-aligned), and the
card's 35 words at page offset `0x240`. The return address `x30 = lb + 0x1b7e10 = 0x1c7e10` follows
the signer's call `bl 0x1a5240` at image offset `0x1b7e0c` (signer `07fea54d`). The EL0 ID registers
are GB10's measured ones, as `LtbSealWitnessM`. Model-level non-vacuity witness (0 executed steps).
-/


@[expose] public noncomputable section
set_option autoImplicit false
namespace IsaWitness.Release.Export.LtbSealWitnessL
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.L6.L3A IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions

/-- The load base: `mmap_min_addr`. -/
def lbL : BitVec 64 := 0x10000#64

/-- The saved LR of the seal frame record: `lbL + 0x12e91c`. -/
def sealLR : BitVec 64 := 0x13e91c#64

theorem sealLR_eq : sealLR = lbL + 0x12e91c#64 := by decide
theorem card_eq : lbL + 0x1a5240#64 = 0x1b5240#64 := by decide

/-- The mapped page's bytes: the seal record's saved LR at `0x108..0x10f`, the card's words
little-endian at `0x240..0x2cb`, else zero. -/
def pageByte (o : Nat) : BitVec 8 :=
  if 0x108 ≤ o ∧ o < 0x110 then sealLR.extractLsb' ((o - 0x108) * 8) 8
  else if 0x240 ≤ o ∧ o < 0x2cc then
    (LtbWitness.cardWord ((o - 0x240) / 4)).extractLsb' ((o - 0x240) % 4 * 8) 8
  else 0

/-- Physical memory: W11's table pages; the code page holds the card. -/
def byteC (x : Nat) : BitVec 8 := if x / 4096 = 32 then pageByte (x % 4096) else W11L.byte x

/-- The entry state: W11 with the sealed card page, PC at the card and `SSBS = 1`. -/
def stS : State :=
  { W11L.st with
    regs := { W11L.st.regs with
      _PC := 0x1b5240#64
      gpr := (((W11L.st.regs.gpr.set 0 0x1b5000#64).set 1 0x1b5040#64).set 29 0x1b5100#64).set 30
        0x1c7e10#64
      bank_BitVec_64 := (W11L.st.regs.bank_BitVec_64.set .CTR_EL0 0x9444c004#64).set .CNTFRQ_EL0
        1000000000#64
      PSTATE := { W11L.st.regs.PSTATE with SSBS := 1#1 } }
    mem := W11L.ram.foldl (fun m x => m.insert x (byteC x)) ∅ }

private theorem lookup_aux (x : Nat) (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)) :
    (l.foldl (fun a j => a.insert j (byteC j)) m).get? x =
      if x ∈ l then some (byteC x) else m.get? x := by
  revert m
  induction l with
  | nil => intro m; simp
  | cons a l ih =>
    intro m
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases h : a = x
    · subst a; simp [Std.ExtHashMap.get?_eq_getElem?]
    · simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, h, Ne.symm h]

theorem lookup (x : Nat) :
    stS.mem.get? x = if x ∈ W11L.ram then some (byteC x) else none := by
  unfold stS
  dsimp only
  rw [lookup_aux, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]

theorem mem : memOf stS = byteC := by
  funext x
  change stS.mem.getD x 0 = _
  simp only [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, lookup]
  split
  · rfl
  · rename_i h
    rw [W11L.in_ram] at h
    change 0#8 = byteC x
    have h32 : ¬ x / 4096 = 32 := by omega
    simp only [byteC, h32, ite_false]
    unfold W11L.byte W11L.word W11L.leafSlot
    split
    · omega
    · split
      · repeat' first | split | omega | simp
      · rfl

theorem backed (x : Nat) (h : x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000)) :
    BackedRam stS x := by
  refine ⟨?_, ?_⟩
  · rw [lookup, ite_eq_left ((W11L.in_ram x).mpr h)]; rfl
  · unfold isMMIO
    have hx : x >>> 16 = 0 ∨ x >>> 16 = 2 := by rw [Nat.shiftRight_eq_div_pow]; omega
    rcases hx with hx | hx <;> rw [hx] <;> decide

/-- The table pages are W11's: below the code page the two memories agree. -/
theorem byteC_tables (x : Nat) (h : x < 0x20000) : byteC x = W11L.byte x := by
  have h32 : ¬ x / 4096 = 32 := by omega
  simp only [byteC, h32, ite_false]

theorem pc : stS.regs._PC = 0x1b5240#64 := by decide +kernel
theorem el : stS.regs.PSTATE.EL = 0#2 := by decide +kernel
theorem btype : stS.regs.PSTATE.BTYPE = 0#2 := by decide +kernel
theorem il : stS.regs.PSTATE.IL = 0#1 := by decide +kernel
theorem btypeNext : Register.BTypeNext.get stS.regs = 0#2 := by decide +kernel
theorem ssbs : stS.regs.PSTATE.SSBS = 1#1 := by decide +kernel
theorem dit : stS.regs.PSTATE.DIT = 0#1 := by decide +kernel
theorem x0 : stS.regs.gpr[0] = 0x1b5000#64 := by decide +kernel
theorem x1 : stS.regs.gpr[1] = 0x1b5040#64 := by decide +kernel
theorem x29 : stS.regs.gpr[29] = 0x1b5100#64 := by decide +kernel
theorem x30 : stS.regs.gpr[30] = 0x1c7e10#64 := by decide +kernel

/-- The per-byte check (W11's `chk` over `byteC`): the EL0 read of VA `0x1b5000 + i` hits PA
`0x20000 + i` with no update, the fetch is mapped, and the output size is below 56 bits. -/
def chkC (i : Nat) : Option Cfg → Bool
  | some cc => (match okResult (translate cc byteC ⟨false, true, false, true⟩
      (BitVec.ofNat 64 (0x1b5000 + i))) with
      | some (pa, u) => pa == 0x20000 + i && u.isNone
      | none => false) &&
    (okResult (translate cc byteC ⟨true, false, false, true⟩
      (BitVec.ofNat 64 (0x1b5000 + i)))).isSome &&
    decide (cc.oaBits < 56)
  | none => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
/-- The check holds for every offset of the page's used range `[0, 0x300)` (one configuration). -/
theorem chkAll : (List.range 0x300).all (fun i => chkC i (cfgAt stS 0#64)) = true := by
  decide +kernel

/-- The page's VAs are in the lower half, where the configuration is that of VA 0. -/
theorem cfgAt_low (i : Nat) (hi : i < 0x300) :
    cfgAt stS (BitVec.ofNat 64 (0x1b5000 + i)) = cfgAt stS 0#64 :=
  IsaWitness.Release.Export.SvebViewKeep.cfgAt_sameHalf stS _ _ (by
    simp only [BitVec.getLsbD_ofNat]
    simp [Nat.testBit_lt_two_pow (show 0x1b5000 + i < 2 ^ 55 by omega)])

/-- **The page's EL0 view at `stS`.** VA `0x1b5000 + i` (`i < 0x300`) reads the page's byte `i`
and is fetchable. -/
theorem readByte (i : Nat) (hi : i < 0x300) :
    el0ReadByte? stS (BitVec.ofNat 64 (0x1b5000 + i)) = some (pageByte i) ∧
      (el0FetchPA? stS (BitVec.ofNat 64 (0x1b5000 + i))).isSome := by
  have hc : chkC i (cfgAt stS (BitVec.ofNat 64 (0x1b5000 + i))) = true := by
    rw [cfgAt_low i hi]
    have := chkAll
    rw [List.all_eq_true] at this
    exact this i (List.mem_range.mpr hi)
  unfold el0ReadByte? el0FetchPA?
  rcases h : cfgAt stS (BitVec.ofNat 64 (0x1b5000 + i)) with _ | cc
  · rw [h] at hc; cases hc
  rw [h] at hc
  simp only [chkC, Bool.and_eq_true] at hc
  obtain ⟨⟨hr, hf⟩, -⟩ := hc
  rw [mem]
  rcases hR : okResult (translate cc byteC ⟨false, true, false, true⟩
      (BitVec.ofNat 64 (0x1b5000 + i))) with _ | ⟨pa, u⟩
  · rw [hR] at hr; cases hr
  rw [hR] at hr
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hr
  obtain ⟨rfl, rfl⟩ := hr
  rcases hF : okResult (translate cc byteC ⟨true, false, false, true⟩
      (BitVec.ofNat 64 (0x1b5000 + i))) with _ | ⟨pf, uf⟩
  · rw [hF] at hf; cases hf
  have hb := backed (0x20000 + i) (.inr ⟨by omega, by omega⟩)
  have hpg : byteC (0x20000 + i) = pageByte i := by
    have h32 : (0x20000 + i) / 4096 = 32 := by omega
    have hmod : (0x20000 + i) % 4096 = i := by omega
    simp only [byteC, h32, hmod, ite_true]
  refine ⟨?_, ?_⟩
  · simp only [Option.bind_eq_bind, Option.bind_some, hR, need, applyUpdate]
    rw [show isMMIO (0x20000 + i) = false from hb.2]
    simp only [Bool.not_false, ite_true, Option.bind_some, lookup]
    simp only [(W11L.in_ram (0x20000 + i)).mpr (.inr ⟨by omega, by omega⟩), ↓reduceIte, hpg]
  · simp [hF]

end IsaWitness.Release.Export.LtbSealWitnessL
