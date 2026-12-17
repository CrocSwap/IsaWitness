/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.L6.L3A.W11.Ram
public import IsaWitness.Release.Export.SvebViewKeep
/-!
# Variant of `IscSealWitness.stS` with an EL0-writable card page

Word 0 is `0xa9942408` (`stp x8, x9, [x0, #0x140]!`), and the level-3 leaf byte at `0x3000` is
`0x43` instead of `0xc3` (AP = 01: EL0 read/write), so the one mapped page is EL0 read/write and
executable. A model-level witness for the store arms (D2049 (B)); the store goes to the zero area
`[0x140, 0x148)`. Otherwise as `stS`.

## Original description

A concrete post-seal isCanonical entry state (D2049-3 non-vacuity, export)

`stS`: the W11 witness with the 57 words of the signer's compiled `Scalar.isCanonical` (image
07fea54d, VA `0x1b8e38`, 228 bytes) at offset `0x48` of the code page (`[0x48, 0x12c)`),
PC = `0x48`, SSBS = 1, every GPR 0 as at a Linux launch (so `x0 = pa = 0`, `SP = 0`, `x30 = 0`),
and GB10's measured EL0 ID registers (as `LtbSealWitnessM`). The code page's bytes `8..15` hold
`sealLR = 0x48 + 0x12e91c`. With `x29 = 0` the frame-pointer chain is the one record at VA 0,
whose saved-LR slot is VA `8`: so the entry is post-seal (`Sealed 0x48 0x12e91c`). The same 8
bytes are limb `l0` of the argument object (header `0..7`, limbs `8..71`), the other limbs 0.
Bytes `[0x12c, 0x180)` are zero: room for a registered rseq area (`[0x140, 0x15c)`, `rseq_cs`
reading 0) disjoint from the code and the argument object (reviewer-3 C1).
Model-level, not Linux-realizable (VA 0 is below `mmap_min_addr`; D-SEALMARK). A non-vacuity
witness only, deliberately degenerate: one object on the code page, overlapping the record. A copy
of `LtbSealWitnessM` with the page swapped (sve-byte); the system side is in `IscVarWbSys`
and `IscVarWbStart`, re-run from the `LtbSealWitnessM` proofs.
-/


@[expose] public noncomputable section
set_option autoImplicit false
namespace IsaWitness.Release.Export.IscVarWb
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.L6.L3A IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions

/-- The 57 code words of `Scalar.isCanonical` in 07fea54d (VA `0x1b8e38`), in order. -/
def iscWord : Nat → BitVec 32
  | 0 => 0xa9942408#32
  | 1 => 0xa941ac0a#32
  | 2 => 0xa942b40c#32
  | 3 => 0xaa09010f#32
  | 4 => 0xaa0b0150#32
  | 5 => 0xaa1001f0#32
  | 6 => 0xa943bc0e#32
  | 7 => 0xaa0d0191#32
  | 8 => 0xaa0e0231#32
  | 9 => 0xaa110210#32
  | 10 => 0xaa0f0210#32
  | 11 => 0xf2607e1f#32
  | 12 => 0x54000060#32
  | 13 => 0x2a1f03e0#32
  | 14 => 0xd65f03c0#32
  | 15 => 0xa9bc7bfd#32
  | 16 => 0xf9000bf7#32
  | 17 => 0xa90257f6#32
  | 18 => 0xa9034ff4#32
  | 19 => 0x910003fd#32
  | 20 => 0x52800500#32
  | 21 => 0xaa098114#32
  | 22 => 0xaa0b8155#32
  | 23 => 0xaa0d8196#32
  | 24 => 0xaa0f81d7#32
  | 25 => 0x94055f8b#32
  | 26 => 0xa900d414#32
  | 27 => 0xd000150a#32
  | 28 => 0x79400809#32
  | 29 => 0xf946cd4a#32
  | 30 => 0x52800028#32
  | 31 => 0xaa0003f3#32
  | 32 => 0x29002408#32
  | 33 => 0xf9400141#32
  | 34 => 0xa901dc16#32
  | 35 => 0x97ffb0df#32
  | 36 => 0xb9400268#32
  | 37 => 0xaa0003f4#32
  | 38 => 0x71000509#32
  | 39 => 0x54000081#32
  | 40 => 0xaa1303e0#32
  | 41 => 0x94041b96#32
  | 42 => 0x14000004#32
  | 43 => 0x7100091f#32
  | 44 => 0x5400012b#32
  | 45 => 0xb9000269#32
  | 46 => 0xf100069f#32
  | 47 => 0x1a9f17e0#32
  | 48 => 0xa9434ff4#32
  | 49 => 0xf9400bf7#32
  | 50 => 0xa94257f6#32
  | 51 => 0xa8c47bfd#32
  | 52 => 0xd65f03c0#32
  | 53 => 0x34ffff28#32
  | 54 => 0xaa1303e0#32
  | 55 => 0x94041be4#32
  | 56 => 0x17fffff6#32
  | _ => 0#32

/-- The saved LR of the seal frame record: `lb + sealOff = 0x48 + 0x12e91c = 0x12e964`. -/
def sealLR : BitVec 64 := 0x12e964#64

/-- The code page's bytes: the seal record's saved LR at `8..15`, the card's words little-endian at
`0x48..0x12b`, else zero. -/
def pageByte (o : Nat) : BitVec 8 :=
  if 8 ≤ o ∧ o < 16 then sealLR.extractLsb' ((o - 8) * 8) 8
  else if 0x48 ≤ o ∧ o < 0x12c then
    (iscWord ((o - 0x48) / 4)).extractLsb' ((o - 0x48) % 4 * 8) 8
  else 0

/-- Physical memory: W11's table pages; the code page holds the card. -/
def byteC (x : Nat) : BitVec 8 :=
  if x / 4096 = 32 then pageByte (x % 4096) else if x = 0x3000 then 0x43#8 else W11.byte x

/-- The entry state: W11 with the sealed card page, PC at the card and `SSBS = 1`. -/
def stS : State :=
  { W11.st with
    regs := { W11.st.regs with
      _PC := 0x48#64
      bank_BitVec_64 := (W11.st.regs.bank_BitVec_64.set .CTR_EL0 0x9444c004#64).set .CNTFRQ_EL0
        1000000000#64
      PSTATE := { W11.st.regs.PSTATE with SSBS := 1#1 } }
    mem := W11.ram.foldl (fun m x => m.insert x (byteC x)) ∅ }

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
    stS.mem.get? x = if x ∈ W11.ram then some (byteC x) else none := by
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
    rw [W11.in_ram] at h
    change 0#8 = byteC x
    have h32 : ¬ x / 4096 = 32 := by omega
    have h3 : ¬ x = 0x3000 := by omega
    simp only [byteC, h32, h3, ite_false]
    unfold W11.byte W11.word
    split
    · repeat' first | split | omega | simp
    · rfl

theorem backed (x : Nat) (h : x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000)) :
    BackedRam stS x := by
  refine ⟨?_, ?_⟩
  · rw [lookup, ite_eq_left ((W11.in_ram x).mpr h)]; rfl
  · unfold isMMIO
    have hx : x >>> 16 = 0 ∨ x >>> 16 = 2 := by rw [Nat.shiftRight_eq_div_pow]; omega
    rcases hx with hx | hx <;> rw [hx] <;> decide

/-- The table pages are W11's: below the code page the two memories agree. -/
theorem byteC_tables (x : Nat) (h : x < 0x20000) (h0 : x ≠ 0x3000) : byteC x = W11.byte x := by
  have h32 : ¬ x / 4096 = 32 := by omega
  simp only [byteC, h32, h0, ite_false]

theorem pc : stS.regs._PC = 0x48#64 := by decide +kernel
theorem el : stS.regs.PSTATE.EL = 0#2 := by decide +kernel
theorem btype : stS.regs.PSTATE.BTYPE = 0#2 := by decide +kernel
theorem il : stS.regs.PSTATE.IL = 0#1 := by decide +kernel
theorem btypeNext : Register.BTypeNext.get stS.regs = 0#2 := by decide +kernel
theorem ssbs : stS.regs.PSTATE.SSBS = 1#1 := by decide +kernel
theorem dit : stS.regs.PSTATE.DIT = 0#1 := by decide +kernel
/-- Every GPR is 0 (the launch registers). -/
theorem gpr_zero : stS.regs.gpr.toList.all (· == 0#64) = true := by decide +kernel
theorem x0 : stS.regs.gpr[0] = 0#64 := by decide +kernel
theorem x1 : stS.regs.gpr[1] = 0#64 := by decide +kernel
theorem x30 : stS.regs.gpr[30] = 0#64 := by decide +kernel

/-- The per-byte check (W11's `chk` over `byteC`): the EL0 read of VA `i` hits PA `0x20000 + i`
with no update, the fetch is mapped, and the output size is below 56 bits. -/
def chkC (i : Nat) : Option Cfg → Bool
  | some cc => (match okResult (translate cc byteC ⟨false, true, false, true⟩ (BitVec.ofNat 64 i))
      with | some (pa, u) => pa == 0x20000 + i && u.isNone | none => false) &&
    (okResult (translate cc byteC ⟨true, false, false, true⟩ (BitVec.ofNat 64 i))).isSome &&
    decide (cc.oaBits < 56)
  | none => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
/-- The check holds for every VA of the card's range `[0, 0x180)` (one configuration). -/
theorem chkAll : (List.range 0x180).all (fun i => chkC i (cfgAt stS 0#64)) = true := by
  decide +kernel

/-- Every VA below `0x180` is in the lower half, where the configuration is that of VA 0. -/
theorem cfgAt_low (i : Nat) (hi : i < 0x180) : cfgAt stS (BitVec.ofNat 64 i) = cfgAt stS 0#64 :=
  IsaWitness.Release.Export.SvebViewKeep.cfgAt_sameHalf stS _ _ (by
    simp only [BitVec.getLsbD_ofNat]
    simp [Nat.testBit_lt_two_pow (show i < 2 ^ 55 by omega)])

/-- **The card range's EL0 view at `stS`.** VA `i < 0x180` reads the code page's byte `i` and is
fetchable. -/
theorem readByte (i : Nat) (hi : i < 0x180) :
    el0ReadByte? stS (BitVec.ofNat 64 i) = some (pageByte i) ∧
      (el0FetchPA? stS (BitVec.ofNat 64 i)).isSome := by
  have hc : chkC i (cfgAt stS (BitVec.ofNat 64 i)) = true := by
    rw [cfgAt_low i hi]
    have := chkAll
    rw [List.all_eq_true] at this
    exact this i (List.mem_range.mpr hi)
  unfold el0ReadByte? el0FetchPA?
  rcases h : cfgAt stS (BitVec.ofNat 64 i) with _ | cc
  · rw [h] at hc; cases hc
  rw [h] at hc
  simp only [chkC, Bool.and_eq_true] at hc
  obtain ⟨⟨hr, hf⟩, -⟩ := hc
  rw [mem]
  rcases hR : okResult (translate cc byteC ⟨false, true, false, true⟩ (BitVec.ofNat 64 i))
    with _ | ⟨pa, u⟩
  · rw [hR] at hr; cases hr
  rw [hR] at hr
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hr
  obtain ⟨rfl, rfl⟩ := hr
  rcases hF : okResult (translate cc byteC ⟨true, false, false, true⟩ (BitVec.ofNat 64 i))
    with _ | ⟨pf, uf⟩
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
    simp only [(W11.in_ram (0x20000 + i)).mpr (.inr ⟨by omega, by omega⟩), ↓reduceIte, hpg]
  · simp [hF]

end IsaWitness.Release.Export.IscVarWb
