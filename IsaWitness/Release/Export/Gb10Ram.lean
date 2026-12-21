/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.View

/-! The captured GB10 System RAM layout (premise row M-MEMCOVER-GB10, external capture
`gb10-iomem-system-ram-2026-12-16.txt` SHA256
`cbd18a021eb7c4f110e9cc8d70965230df2c4d31e2fa8de3753cffcf36d70de7`): seven inclusive 4 KiB-aligned
physical ranges, stored as 4 KiB page frames (D2908: keeps chip address data distinct from 32-bit
instruction-word runs). Every byte of them, and every byte of a 4096-byte page that contains one,
lies below `2 ^ 38` and outside the two model device frames. Whether the capture is accurate, and
whether a mapped byte is in it, are not shown here. -/

@[expose] public section
open ArmFull ArmFull.Functions
namespace IsaWitness.Release.Export.Gb10Ram
open IsaWitness.Std.Translate (isMMIO)
set_option autoImplicit false

/-- The seven inclusive ranges stored as 4 KiB page-frame intervals `(firstFrame, lastFrame)`
(SHA256 `cbd18a021eb7c4f110e9cc8d70965230df2c4d31e2fa8de3753cffcf36d70de7`, D2908). -/
def pageRanges : List (Nat × Nat) :=
  [(0x80080, 0x8655f), (0x87020, 0x8707f), (0xd5a00, 0xddfff),
   (0xe0020, 0xf9fff), (0xfa002, 0xff9bf), (0xffd20, 0x27fffffff / 4096),
   (0x323800000 / 4096, 0x207df6ffff / 4096)]

/-- The inclusive byte ranges, lowest first. -/
def ranges : List (Nat × Nat) :=
  pageRanges.map fun r => (r.1 * 4096, r.2 * 4096 + 4095)

/-- Explicit byte-range view of `ranges` (each frame interval expanded to inclusive byte bounds). -/
example : ranges =
    [(0x80080 * 4096, 0x8655f * 4096 + 4095),
     (0x87020 * 4096, 0x8707f * 4096 + 4095),
     (0xd5a00 * 4096, 0xddfff * 4096 + 4095),
     (0xe0020 * 4096, 0xf9fff * 4096 + 4095),
     (0xfa002 * 4096, 0xff9bf * 4096 + 4095),
     (0xffd20 * 4096, 0x27fffffff),
     (0x323800000, 0x207df6ffff)] := by decide

/-- `pa` is a byte of the captured System RAM. -/
def InRam (pa : Nat) : Prop := ∃ r ∈ ranges, r.1 ≤ pa ∧ pa ≤ r.2

variable {pa : Nat}

/-- All seven ranges lie between the lowest start and the highest end. -/
theorem InRam.bounds (h : InRam pa) : 0x80080000 ≤ pa ∧ pa ≤ 0x207df6ffff := by
  obtain ⟨r, mem, lo, hi⟩ := h
  simp only [ranges, pageRanges, List.map, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> omega

/-- An address at or above the lowest range start is in neither device frame. -/
theorem notDevice (low : 0x80080000 ≤ pa) : isMMIO pa = false := by
  have gic : GIC_BASE.toNat = 0x2c00 := by decide
  have uart : UART_BASE.toNat = 0x3c00 := by decide
  unfold isMMIO
  rw [gic, uart, Nat.shiftRight_eq_div_pow]
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  constructor <;> omega

/-- A RAM byte is below `2 ^ 38`. -/
theorem InRam.small (h : InRam pa) : pa < 2 ^ 38 := by
  have := h.bounds; omega

/-- A RAM byte is in neither device frame. -/
theorem InRam.notDevice (h : InRam pa) : isMMIO pa = false :=
  Gb10Ram.notDevice h.bounds.1

/-- Every byte of the 4096-byte page of a RAM byte is below `2 ^ 38` and in neither device
frame, including a first or last page that the range only partly covers. -/
theorem InRam.page (h : InRam pa) {i : Nat} (hi : i < 4096) :
    pa / 4096 * 4096 + i < 2 ^ 38 ∧ isMMIO (pa / 4096 * 4096 + i) = false := by
  have b := h.bounds
  exact ⟨by omega, Gb10Ram.notDevice (by omega)⟩

/-- The same for a span of at most 16 bytes starting at a RAM byte, as the memory call nodes ask
of each successful translation. -/
theorem InRam.span (h : InRam pa) {n : Nat} (width : n ≤ 16) :
    (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
  have b := h.bounds
  exact ⟨fun i _ => Gb10Ram.notDevice (by omega), by omega⟩

/-- Negative checks: the device frames (`GIC_BASE <<< 16`, `UART_BASE <<< 16`) and addresses at or
above `2 ^ 38` are not RAM. -/
theorem not_gic : ¬ InRam (0x2c00 <<< 16) := fun h => by have := h.bounds; omega
theorem not_uart : ¬ InRam (0x3c00 <<< 16) := fun h => by have := h.bounds; omega
theorem not_high : ¬ InRam (2 ^ 38) := fun h => by have := h.bounds; omega
/-- A gap between two ranges (`0x86560 * 4096`) is not RAM. -/
theorem not_gap : ¬ InRam (0x86560 * 4096) := by
  rintro ⟨r, mem, lo, hi⟩
  simp only [ranges, pageRanges, List.map, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
/-- The lowest and highest captured bytes are RAM. -/
theorem first : InRam 0x80080000 := ⟨_, List.mem_cons_self, by decide, by decide⟩
theorem last : InRam 0x207df6ffff :=
  ⟨(0x323800000, 0x207df6ffff), by simp [ranges, pageRanges], by decide, by decide⟩

end IsaWitness.Release.Export.Gb10Ram
end
