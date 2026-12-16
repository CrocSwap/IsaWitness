/- SPDX-License-Identifier: Apache-2.0 -/
module
@[expose] public section
/-!
# IsaWitness.UserView.Interface.Abi

[F] (Doug D1743, additive): the AArch64 EL0 ABI vocabulary of a function card, generic over any
EL0 function (no program, language or signer names). Ported from CertiFFI `Generic/Abi` (lane 3,
burn-3 PASS at phasec 78cbf21). The laws are the class `Abi.Laws`; its instance is
`UserView.Export.Abi`.

* `View`: what the vocabulary reads of a state: PC, SP_EL0, X0-X30, the low 128 bits of V0-V31,
  FPCR, PSTATE.DIT, PSTATE.SSBS, the EL0 read byte, and EL0 read/execute permission.
* Bytes: `readLE`, `read64`, `Readable`, `MemAgree` (two views read the same bytes on a range).
* Image at a load base (static-pie): `Image` (entry offset, length, code bytes), `CodeAt` (well
  formed, code bytes at `base + entry` in EL0-executable pages; that the fetch reads the same
  physical bytes is the cycle bridge's job, not this vocabulary's).
* AAPCS64 (§6.1.1, §6.1.2): `Preserved`, X19-X29, SP, D8-D15 (low 64 of V8-V15) and FPCR (whole
  register; FPSR cumulative bits excluded), plus PSTATE.DIT and PSTATE.SSBS (the CT join).
* Return: `RetOutside`, `AtEntry` (PC = entry, X30 = ret, ret outside the text).
-/

namespace IsaWitness.Std.UserView.Abi
set_option autoImplicit false

abbrev VA := BitVec 64

/-- What the ABI vocabulary reads of a state. -/
structure View where
  pc : BitVec 64
  /-- SP_EL0. -/
  sp : BitVec 64
  /-- X0..X30. -/
  gpr : Fin 31 → BitVec 64
  /-- The low 128 bits of V0..V31. -/
  vlow : Fin 32 → BitVec 128
  /-- FPCR. -/
  fpcr : BitVec 64
  /-- PSTATE.DIT. -/
  dit : BitVec 1
  /-- PSTATE.SSBS. -/
  ssbs : BitVec 1
  /-- The byte an EL0 data read of `va` returns (none: the read faults). -/
  mem : VA → Option (BitVec 8)
  /-- `va`'s page maps with EL0 read permission. -/
  readable : VA → Bool
  /-- `va`'s page maps with EL0 execute permission. -/
  exec : VA → Bool

/-- D`i`: the low 64 bits of V`i`. -/
def View.d (v : View) (i : Fin 32) : BitVec 64 := (v.vlow i).extractLsb' 0 64

/-- `p + k`, for a byte offset `k`. -/
def addr (p : VA) (k : Nat) : VA := p + BitVec.ofNat 64 k

/-- The little-endian value of the `n` bytes at `p`, when each is EL0-readable. -/
def readLE (v : View) (p : VA) : Nat → Option Nat
  | 0 => some 0
  | n + 1 => do
    let b ← v.mem p
    let rest ← readLE v (addr p 1) n
    pure (b.toNat + 256 * rest)

/-- The 64-bit word at `p`. -/
def read64 (v : View) (p : VA) : Option (BitVec 64) :=
  (readLE v p 8).map (BitVec.ofNat 64)

/-- Every byte of `[p, p + n)` is EL0-readable: read permission, and read without fault. -/
def Readable (v : View) (p : VA) (n : Nat) : Prop :=
  ∀ k, k < n → v.readable (addr p k) = true ∧ (v.mem (addr p k)).isSome = true

/-- Two views read the same bytes on `[p, p + n)`. -/
def MemAgree (v v' : View) (p : VA) (n : Nat) : Prop :=
  ∀ k, k < n → v'.mem (addr p k) = v.mem (addr p k)

/-- A function in an ELF: entry offset from the load base, length in bytes, and code. -/
structure Image where
  entry : Nat
  len : Nat
  code : List (BitVec 8)

/-- The function's entry address at load base `base`. -/
def Image.start (img : Image) (base : VA) : VA := addr base img.entry

/-- `va` lies in the function's text `[base + entry, base + entry + len)`. -/
def Image.InText (img : Image) (base va : VA) : Prop :=
  ∃ k, k < img.len ∧ va = addr (img.start base) k

/-- The image is well formed (`code.length = len`) and its code bytes are at `base + entry`, in
EL0-executable pages. -/
def CodeAt (v : View) (base : VA) (img : Image) : Prop :=
  img.code.length = img.len ∧ ∀ k (h : k < img.code.length),
    v.mem (addr (img.start base) k) = some img.code[k] ∧ v.exec (addr (img.start base) k) = true

/-- The callee-saved state is unchanged from `v` to `v'`. -/
def Preserved (v v' : View) : Prop :=
  (∀ i : Fin 31, 19 ≤ i.val → i.val ≤ 29 → v'.gpr i = v.gpr i) ∧
  v'.sp = v.sp ∧
  (∀ i : Fin 32, 8 ≤ i.val → i.val ≤ 15 → v'.d i = v.d i) ∧
  v'.fpcr = v.fpcr ∧ v'.dit = v.dit ∧ v'.ssbs = v.ssbs

/-- X0 and X1 hold the two argument pointers. -/
def ArgsIn (v : View) (a b : VA) : Prop := v.gpr 0 = a ∧ v.gpr 1 = b

/-- `ret` is outside the function's text. -/
def RetOutside (base : VA) (img : Image) (ret : VA) : Prop := ¬ img.InText base ret

/-- Function entry: PC is the entry, X30 holds the return address, outside the function. -/
def AtEntry (v : View) (base : VA) (img : Image) (ret : VA) : Prop :=
  v.pc = img.start base ∧ v.gpr 30 = ret ∧ RetOutside base img ret

/-- SP is 16-byte aligned, as AAPCS64 §6.2.3 requires at a public interface (reviewer-2 LOW-1).
A card whose callee builds a stack frame takes it at entry; it is not part of `AtEntry`. -/
def SpAligned (v : View) : Prop := v.sp.toNat % 16 = 0

/-- The laws of the vocabulary; the instance is `UserView.Export.Abi`. -/
class Laws : Prop where
  preserved_refl : ∀ (v : View), Preserved v v
  preserved_symm : ∀ {v v' : View}, Preserved v v' → Preserved v' v
  preserved_trans : ∀ {v₁ v₂ v₃ : View}, Preserved v₁ v₂ → Preserved v₂ v₃ → Preserved v₁ v₃
  preserved_of_regs : ∀ {v v' : View}, (∀ i : Fin 31, 19 ≤ i.val → v'.gpr i = v.gpr i) →
    v'.sp = v.sp → (∀ i : Fin 32, 8 ≤ i.val → i.val ≤ 15 → v'.vlow i = v.vlow i) →
    v'.fpcr = v.fpcr → v'.dit = v.dit → v'.ssbs = v.ssbs → Preserved v v'
  memAgree_of_eq : ∀ {v v' : View}, v'.mem = v.mem → ∀ p n, MemAgree v v' p n
  memAgree_mono : ∀ {v v' : View} {p : VA} {n : Nat}, MemAgree v v' p n →
    ∀ q m, q + m ≤ n → MemAgree v v' (addr p q) m
  readLE_congr : ∀ {v v' : View} (p : VA) (n : Nat), MemAgree v v' p n →
    readLE v' p n = readLE v p n
  read64_congr : ∀ {v v' : View} {p : VA}, MemAgree v v' p 8 → read64 v' p = read64 v p
  readable_congr : ∀ {v v' : View} {p : VA} {n : Nat}, MemAgree v v' p n →
    (∀ k, k < n → v'.readable (addr p k) = v.readable (addr p k)) →
    Readable v p n → Readable v' p n
  codeAt_congr : ∀ {v v' : View} {base : VA} {img : Image},
    MemAgree v v' (img.start base) img.code.length →
    (∀ k, k < img.code.length →
      v'.exec (addr (img.start base) k) = v.exec (addr (img.start base) k)) →
    CodeAt v base img → CodeAt v' base img
  addr_add : ∀ (p : VA) (q k : Nat), addr (addr p q) k = addr p (q + k)
  ne_ret_of_inText : ∀ {base ret va : VA} {img : Image}, img.InText base va →
    RetOutside base img ret → va ≠ ret
  start_inText : ∀ (base : VA) (img : Image), 0 < img.len → img.InText base (img.start base)
  atEntry_pc_ne_ret : ∀ {v : View} {base ret : VA} {img : Image}, AtEntry v base img ret →
    0 < img.len → v.pc ≠ ret

end IsaWitness.Std.UserView.Abi
