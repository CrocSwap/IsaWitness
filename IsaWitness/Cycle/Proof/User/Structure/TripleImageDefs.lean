/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release ArmFull
namespace IsaWitness.Cycle.Proof.User.Structure
set_option autoImplicit false

/-- Concrete `LD3 {v0.d, v1.d, v2.d}[0], [x1]` encoding (`q=0, scale=2, s=0, size=1, rn=1, rt=0`).
    Matches `Forms.SimdStructure.Ld3Lane.encode ld3SplitFields`. -/
def tripleWord : BitVec 32 :=
  0#1 +++ 0#1 +++ 3392#14 +++ 2#2 +++ 1#1 +++ 0#1 +++ 1#2 +++ 1#5 +++ 0#5

/-- Concrete GB10 4 KiB 4-level EL2&0 translation configuration with `TTBR0 = 0`, `TxSZ = 16`. -/
def tripleCfg : Translate.Cfg where
  regime := .Regime_EL20
  tgx := .TGx_4KB
  txsz := 16
  tbi := false
  tbid := false
  epd := false
  e0pd := false
  hpd := false
  ha := false
  hd := false
  wxn := false
  ee := false
  oaBits := 48
  lpa := false
  ps52 := false
  paMax52 := false
  mair := 0xff#64
  ttbr := 0#64
  dcache := true
  icache := true
  contigFault := false
  nTFault := false

/-- Extract byte `k` (little-endian) of a 64-bit word. -/
def leByte64 (w : BitVec 64) (k : Nat) : BitVec 8 :=
  (w >>> (8 * k)).truncate 8

/-- Extract byte `k` (little-endian) of a 32-bit word. -/
def leByte32 (w : BitVec 32) (k : Nat) : BitVec 8 :=
  (w >>> (8 * k)).truncate 8

/-- Concrete physical memory image:
- `0x0000..0x0007`: L0 table descriptor `0x1003` -> L1 at `0x1000`
- `0x1000..0x1007`: L1 table descriptor `0x2003` -> L2 at `0x2000`
- `0x2000..0x2007`: L2 table descriptor `0x3003` -> L3 at `0x3000`
- `0x3000..0x3007`: L3[0] leaf descriptor `0x20443` (PA `0x20000`, AF=1, AP=01 EL0 RW, UXN=0)
- `0x3008..0x300f`: L3[1] invalid descriptor `0` (VA `0x1000..0x1fff` absent)
- `0x20000..0x20003`: `tripleWord` (little-endian)
- all other addresses (including `0x20ff0..0x20fff`): `0#8`. -/
def tripleMem : Translate.PhysMem := fun a =>
  if a < 8 then leByte64 0x1003#64 a
  else if 0x1000 ≤ a ∧ a < 0x1008 then leByte64 0x2003#64 (a - 0x1000)
  else if 0x2000 ≤ a ∧ a < 0x2008 then leByte64 0x3003#64 (a - 0x2000)
  else if 0x3000 ≤ a ∧ a < 0x3008 then leByte64 0x20443#64 (a - 0x3000)
  else if 0x20000 ≤ a ∧ a < 0x20004 then leByte32 tripleWord (a - 0x20000)
  else 0#8

/-- EL0 instruction-fetch access descriptor for `Translate.translate`. -/
def fetchAccess4 : Translate.Access :=
  { fetch := true, read := true, write := false, aligned := true }

end IsaWitness.Cycle.Proof.User.Structure
