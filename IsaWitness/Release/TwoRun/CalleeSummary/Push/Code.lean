/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.LineCert.Next
/-!
# `Release.TwoRun.CalleeSummary.Push.Code`: `lean_byte_array_push`'s code (D2309 C1)

The 31 words of `lean_byte_array_push` in the signer image `07fea54d` (symbol at `0x2c8614`,
`aarch64-linux-gnu-objdump -d`), `word i` at byte offset `4 * i` from the entry; the fast path's
19-step index trace `idx` (room and exclusive: `b.ls` and `b.eq` taken); and the per-word static
facts (`LineCert.WordStatic`) of every trace word, each a closed `decide +kernel` over one word.
-/
@[expose] public section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
namespace IsaWitness.Release.TwoRun.CalleeSummary.Push
open IsaWitness.Release.Export
set_option autoImplicit false

/-- Word `i` of `lean_byte_array_push` (31 words; `0` past the end). -/
def word : Nat → BitVec 32
  | 0 => 0xa9be7bfd#32 -- stp	x29, x30, [sp, #-32]!
  | 1 => 0xf9000bf3#32 -- str	x19, [sp, #16]
  | 2 => 0x910003fd#32 -- mov	x29, sp
  | 3 => 0xa940a408#32 -- ldp	x8, x9, [x0, #8]
  | 4 => 0x2a0103f3#32 -- mov	w19, w1
  | 5 => 0x91000508#32 -- add	x8, x8, #0x1
  | 6 => 0xeb09011f#32 -- cmp	x8, x9
  | 7 => 0x540000c9#32 -- b.ls	2c8648 <lean_byte_array_push+0x34>
  | 8 => 0xb9400009#32 -- ldr	w9, [x0]
  | 9 => 0xd37ff901#32 -- lsl	x1, x8, #1
  | 10 => 0x7100053f#32 -- cmp	w9, #0x1
  | 11 => 0x540001e1#32 -- b.ne	2c867c <lean_byte_array_push+0x68>
  | 12 => 0x97fffeb8#32 -- bl	2c8124 <lean_copy_sarray>
  | 13 => 0xb9400008#32 -- ldr	w8, [x0]
  | 14 => 0x7100051f#32 -- cmp	w8, #0x1
  | 15 => 0x54000060#32 -- b.eq	2c865c <lean_byte_array_push+0x48>
  | 16 => 0xf9400801#32 -- ldr	x1, [x0, #16]
  | 17 => 0x97fffeeb#32 -- bl	2c8204 <lean_copy_sarray_nonlinear>
  | 18 => 0xf9400408#32 -- ldr	x8, [x0, #8]
  | 19 => 0x8b080009#32 -- add	x9, x0, x8
  | 20 => 0x91000508#32 -- add	x8, x8, #0x1
  | 21 => 0x39006133#32 -- strb	w19, [x9, #24]
  | 22 => 0xf9000408#32 -- str	x8, [x0, #8]
  | 23 => 0xf9400bf3#32 -- ldr	x19, [sp, #16]
  | 24 => 0xa8c27bfd#32 -- ldp	x29, x30, [sp], #32
  | 25 => 0xd65f03c0#32 -- ret
  | 26 => 0x97fffee2#32 -- bl	2c8204 <lean_copy_sarray_nonlinear>
  | 27 => 0xb9400008#32 -- ldr	w8, [x0]
  | 28 => 0x7100051f#32 -- cmp	w8, #0x1
  | 29 => 0x54fffe61#32 -- b.ne	2c8654 <lean_byte_array_push+0x40>
  | 30 => 0x17fffff4#32 -- b	2c865c <lean_byte_array_push+0x48>
  | _ => 0#32

/-- The fast path's word indices, step by step (19 steps; the last is `ret`). -/
def idx : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | 7 => 7
  | 8 => 13
  | 9 => 14
  | 10 => 15
  | 11 => 18
  | 12 => 19
  | 13 => 20
  | 14 => 21
  | 15 => 22
  | 16 => 23
  | 17 => 24
  | 18 => 25
  | _ => 0

/-- The fast path's length. -/
abbrev fastLen : Nat := 19

/-- **`WordStatic` from closed per-word checks** (the shape of `D2049.LineCertS3.static1`). -/
theorem wordStatic_of {w : BitVec 32} {f : Form} (hc : classifyForm w = some f)
    (hinv : (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true)
    (hl : LdxpOverlap128Word w = false) (hi : ImpDefSysWord w = false) (he : EsbWord w = false)
    (hz : SysTagZeroWord w = false) (hr : (w &&& 0xfff00000#32 == 0xd5300000#32) = false)
    (hw : (w &&& 0xfff00000#32 == 0xd5100000#32) = false)
    (ha : (classifyFormAbove f.seeIndex w).all
      (fun g => (IsaWitness.Release.Export.L6Retry.fullInventory g).isSome) = true)
    (hn : ∀ g ∈ ls64Forms, matchesForm g w = false) : LineCert.WordStatic w := by
  refine ⟨⟨f, hc, hinv⟩, hl, hi, he, ⟨⟨hi, hl, hz⟩, fun e => ?_, fun e => ?_⟩,
    fun f0 g h0 h1 => ?_, fun g h => ?_, fun see g h => ?_⟩
  · rw [e] at hr; simp at hr
  · rw [e] at hw; simp at hw
  · rw [hc] at h0; cases h0
    simp only [h1, Option.all_some] at ha
    exact ha
  · intro hm
    have hmatch := List.find?_some h
    rw [hn g hm] at hmatch
    cases hmatch
  · intro hm
    have hmatch := List.find?_some h
    rw [hn g hm, Bool.and_false] at hmatch
    cases hmatch

/-- The per-word check: classified into the full inventory with every SEE re-decode there. -/
noncomputable def clsOk (w : BitVec 32) : Bool :=
  match classifyForm w with
  | some f => (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome &&
      (classifyFormAbove f.seeIndex w).all
        (fun g => (IsaWitness.Release.Export.L6Retry.fullInventory g).isSome)
  | none => false

/-- The remaining per-word checks. -/
noncomputable def miscOk (w : BitVec 32) : Bool :=
  !LdxpOverlap128Word w && !ImpDefSysWord w && !EsbWord w && !SysTagZeroWord w &&
    !(w &&& 0xfff00000#32 == 0xd5300000#32) && !(w &&& 0xfff00000#32 == 0xd5100000#32) &&
    ls64Forms.all (fun g => !matchesForm g w)

/-- **`WordStatic` from two closed Bool checks.** -/
theorem wordStatic_of_ok {w : BitVec 32} (h1 : clsOk w = true) (h2 : miscOk w = true) :
    LineCert.WordStatic w := by
  unfold clsOk at h1
  split at h1
  · rename_i f hc
    simp only [Bool.and_eq_true] at h1
    simp only [miscOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h2
    obtain ⟨⟨⟨⟨⟨⟨hl, hi⟩, he⟩, hz⟩, hr⟩, hw⟩, hn⟩ := h2
    exact wordStatic_of hc h1.1 hl hi he hz hr hw h1.2 fun g hg => by simpa using hn g hg
  · cases h1

end IsaWitness.Release.TwoRun.CalleeSummary.Push
