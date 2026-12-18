/- SPDX-License-Identifier: Apache-2.0 -/
module
/-!
# `Release.Function.IsCanonical.Code`: `Scalar.isCanonical`'s code (D2496 Ph1)

The 57 words of `lp_secp256k1_Secp256k1_Scalar_isCanonical` in the signer image `d69f2a75` (symbol
at `0x1de470`, `objdump -d`), `word i` at byte offset `4 * i` from the entry. The early exit
(segment E) is words 0 to 14: some limb has a high-32 bit set, `b.eq` falls through, `w0 := 0`,
`ret`.
-/
@[expose] public section
namespace IsaWitness.Release.Function.IsCanonical

/-- `isCanonical`'s entry link address (signer `d69f2a75`). -/
abbrev entry : BitVec 64 := 0x1de470#64

/-- Word `i` of `isCanonical` (57 words; `0` past the end). -/
def word : Nat → BitVec 32
  | 0 => 0xa940a408#32 -- ldp x8, x9, [x0, #8]
  | 1 => 0xa941ac0a#32 -- ldp x10, x11, [x0, #24]
  | 2 => 0xa942b40c#32 -- ldp x12, x13, [x0, #40]
  | 3 => 0xaa09010f#32 -- orr x15, x8, x9
  | 4 => 0xaa0b0150#32 -- orr x16, x10, x11
  | 5 => 0xaa1001f0#32 -- orr x16, x15, x16
  | 6 => 0xa943bc0e#32 -- ldp x14, x15, [x0, #56]
  | 7 => 0xaa0d0191#32 -- orr x17, x12, x13
  | 8 => 0xaa0e0231#32 -- orr x17, x17, x14
  | 9 => 0xaa110210#32 -- orr x16, x16, x17
  | 10 => 0xaa0f0210#32 -- orr x16, x16, x15
  | 11 => 0xf2607e1f#32 -- tst x16, #0xffffffff00000000
  | 12 => 0x54000060#32 -- b.eq 1de4ac
  | 13 => 0x2a1f03e0#32 -- mov w0, wzr
  | 14 => 0xd65f03c0#32 -- ret 
  | 15 => 0xa9bc7bfd#32 -- stp x29, x30, [sp, #-64]!
  | 16 => 0xf9000bf7#32 -- str x23, [sp, #16]
  | 17 => 0xa90257f6#32 -- stp x22, x21, [sp, #32]
  | 18 => 0xa9034ff4#32 -- stp x20, x19, [sp, #48]
  | 19 => 0x910003fd#32 -- mov x29, sp
  | 20 => 0x52800500#32 -- mov w0, #0x28                  
  | 21 => 0xaa098114#32 -- orr x20, x8, x9, lsl #32
  | 22 => 0xaa0b8155#32 -- orr x21, x10, x11, lsl #32
  | 23 => 0xaa0d8196#32 -- orr x22, x12, x13, lsl #32
  | 24 => 0xaa0f81d7#32 -- orr x23, x14, x15, lsl #32
  | 25 => 0x97fdbf3a#32 -- bl 14e1bc
  | 26 => 0xa900d414#32 -- stp x20, x21, [x0, #8]
  | 27 => 0x900013ea#32 -- adrp x10, 45a000
  | 28 => 0x79400809#32 -- ldrh w9, [x0, #4]
  | 29 => 0xf947494a#32 -- ldr x10, [x10, #3728]
  | 30 => 0x52800028#32 -- mov w8, #0x1                   
  | 31 => 0xaa0003f3#32 -- mov x19, x0
  | 32 => 0x29002408#32 -- stp w8, w9, [x0]
  | 33 => 0xf9400141#32 -- ldr x1, [x10]
  | 34 => 0xa901dc16#32 -- stp x22, x23, [x0, #24]
  | 35 => 0x97ffb0df#32 -- bl 1ca878
  | 36 => 0xb9400268#32 -- ldr w8, [x19]
  | 37 => 0xaa0003f4#32 -- mov x20, x0
  | 38 => 0x71000509#32 -- subs w9, w8, #0x1
  | 39 => 0x54000081#32 -- b.ne 1de51c
  | 40 => 0xaa1303e0#32 -- mov x0, x19
  | 41 => 0x94041b92#32 -- bl 2e535c
  | 42 => 0x14000004#32 -- b 1de528
  | 43 => 0x7100091f#32 -- cmp w8, #0x2
  | 44 => 0x5400012b#32 -- b.lt 1de544
  | 45 => 0xb9000269#32 -- str w9, [x19]
  | 46 => 0xf100069f#32 -- cmp x20, #0x1
  | 47 => 0x1a9f17e0#32 -- cset w0, eq
  | 48 => 0xa9434ff4#32 -- ldp x20, x19, [sp, #48]
  | 49 => 0xf9400bf7#32 -- ldr x23, [sp, #16]
  | 50 => 0xa94257f6#32 -- ldp x22, x21, [sp, #32]
  | 51 => 0xa8c47bfd#32 -- ldp x29, x30, [sp], #64
  | 52 => 0xd65f03c0#32 -- ret 
  | 53 => 0x34ffff28#32 -- cbz w8, 1de528
  | 54 => 0xaa1303e0#32 -- mov x0, x19
  | 55 => 0x94041be0#32 -- bl 2e54cc
  | 56 => 0x17fffff6#32 -- b 1de528
  | _ => 0#32

/-- The code image: byte `i` (little-endian words). -/
def img (i : Nat) : BitVec 8 := (word (i / 4)).extractLsb' (8 * (i % 4)) 8

/-- The code length in bytes (57 words). -/
abbrev codeLen : Nat := 228

/-- The early exit's length in steps (words 0 to 14). -/
abbrev exitLen : Nat := 15

end IsaWitness.Release.Function.IsCanonical
