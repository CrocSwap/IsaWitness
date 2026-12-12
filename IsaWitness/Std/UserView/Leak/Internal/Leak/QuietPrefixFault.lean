/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.PrefixFaultUnique

/-! # D369/A25: a quiet prefix then a call faulting before its first byte

A completed nonmemory prefix (`MemFaultCutV3 s u [] 0 []`) followed by a call over `K` that faults before
any byte (`MemFaultCutV3 u t K 0 V`, with `K` having a byte) gives, from `s` to `t`:
- the ordered V3 abort cut over `K` at `0` with no writes (`quiet_prefix_fault`)
- no V2 or V3 data bytes
- no write observation: every EL0-readable byte below `2^55` at `t`, in particular each of the four
  instruction bytes at the PC, reads as it did at `s` (`quiet_prefix_fault_pc`) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

variable {s u t : State} {K : List (Bool × BitVec 64 × Nat)} {V : List (BitVec 64 × BitVec 8)}

/-- **Quiet prefix, then a fault at the first byte.** -/
theorem quiet_prefix_fault (hq : MemFaultCutV3 s u [] 0 []) (hf : MemFaultCutV3 u t K 0 V)
    (hK : accBytes K ≠ []) :
    OrderedCutV3 s (.error (.User (.Error_ExceptionTaken ())) t) K [] ∧
      runBytes s t = [] ∧ runBytesV3 s t = [] ∧
      ∀ q : BitVec 64, q.toNat < 2 ^ 55 → ∀ b,
        Translate.el0ReadByte? t q = some b → Translate.el0ReadByte? s q = some b := by
  have e0 : (accBytes ([] : List (Bool × BitVec 64 × Nat))).length = 0 := by
    first | rfl | simp [accBytes]
  have c : MemFaultCutV3 s t K 0 [] := by
    have := MemFaultCutV3.prefix_fault (L := []) (by rw [e0]; exact hq) hf
    rw [e0, List.nil_append] at this
    exact this
  have pos : 0 < (accBytes K).length := List.length_pos_iff.mpr hK
  obtain ⟨-, -, h2, h3, h4⟩ := c.zero_cut
  exact ⟨⟨rfl, 0, [], c, pos, List.nil_prefix⟩, h2, h3, h4⟩

/-- The four instruction bytes at the PC read at `t` as at `s`. -/
theorem quiet_prefix_fault_pc (hq : MemFaultCutV3 s u [] 0 []) (hf : MemFaultCutV3 u t K 0 V)
    (hK : accBytes K ≠ []) (pc : BitVec 64) (i : Fin 4) (hpc : (pc + BitVec.ofNat 64 i.val).toNat < 2 ^ 55)
    (b : BitVec 8) (hb : Translate.el0ReadByte? t (pc + BitVec.ofNat 64 i.val) = some b) :
    Translate.el0ReadByte? s (pc + BitVec.ofNat 64 i.val) = some b :=
  (quiet_prefix_fault hq hf hK).2.2.2 _ hpc b hb

end
end IsaWitness.Std.Leak
