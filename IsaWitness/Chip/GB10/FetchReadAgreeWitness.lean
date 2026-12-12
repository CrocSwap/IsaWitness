/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Fetch.FetchReadAgree
public import IsaWitness.Chip.GB10.ReleaseDischargeFixture
import all IsaWitness.Chip.GB10.ReleaseDischargeFixture
import all IsaWitness.Chip.GB10.RamBackingWitness
import all IsaWitness.Std.Arch.Fetch.V22
import all IsaWitness.Chip.GB10.TranslateScope

/-!
# Satisfiability witness for `FetchReadAgree`

On the GB10 release fixture (`ReleaseFixture.MappedInstruction.state w`: VHE process memory with the A64 word `w` at
VA 0 and a GB10 RAM leaf), both the EL0 instruction fetch and the EL0 data read of VA 0 succeed, update-free, at
`ramStart`: the hypotheses of `okResult_fetch_read` and of `el0FetchByte_eq_read` are jointly met.
-/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.UserView
namespace IsaWitness.Chip.GB10.ReleaseFixture.MappedInstruction
open IsaWitness.Chip.GB10.TranslateScope
set_option autoImplicit false
set_option maxRecDepth 14000

variable (instruction : BitVec 32)
local notation "st" => state instruction

/-- The EL0 data read of VA 0 on the fixture: update-free, at `ramStart`. -/
private theorem readPa : okResult (translate mappedCfg (memOf st) readAccess 0#64) = some (ramStart, none) := by
  let correct : Option (Nat × Option LeafUpdate) → Bool
    | some (pa, none) => pa == ramStart
    | _ => false
  have h : correct (okResult (translate mappedCfg (memOf st) readAccess 0#64)) = true := by
    rw [translation instruction _ (by decide +kernel)]
    decide +kernel
  cases e : okResult (translate mappedCfg (memOf st) readAccess 0#64) with
  | none => simp [e, correct] at h
  | some pair =>
    obtain ⟨pa,u⟩ := pair
    cases u with
    | some _ => simp [e, correct] at h
    | none => simp [e, correct] at h; rw [h]

/-- Witness for `okResult_fetch_read`. -/
example : ramStart = ramStart ∧ (none : Option LeafUpdate) = none :=
  okResult_fetch_read mappedCfg (memOf st) 0#64 (fetchPa instruction) (readPa instruction)

private theorem fetchByte0 : el0FetchByte? st 0#64 = some (instruction.extractLsb' 0 8) := by
  have ordinary := (ordinaryRamSpan (n := 4) (by decide) byteInRam).1 ((0 : Fin 4) : Nat) (by decide)
  unfold el0FetchByte?
  rw [cfg instruction]
  change (okResult (translate mappedCfg (memOf st) fetchAccess 0#64) >>= fun (p,u) =>
    need (!isMMIO p) >>= fun _ => (applyUpdate mappedCfg.ee (state instruction).mem u)[p]?) = _
  rw [fetchPa instruction]
  change (need (!isMMIO (ramStart + (0 : Fin 4).val)) >>= fun _ => (state instruction).mem[ramStart + (0 : Fin 4).val]?) = _
  rw [ordinary]
  exact byte instruction 0

private theorem readByte0 : el0ReadByte? st 0#64 = some (instruction.extractLsb' 0 8) := by
  have ordinary := (ordinaryRamSpan (n := 4) (by decide) byteInRam).1 ((0 : Fin 4) : Nat) (by decide)
  unfold el0ReadByte?
  rw [cfg instruction]
  change (okResult (translate mappedCfg (memOf st) readAccess 0#64) >>= fun (p,u) =>
    need (!isMMIO p) >>= fun _ => (applyUpdate mappedCfg.ee (state instruction).mem u)[p]?) = _
  rw [readPa instruction]
  change (need (!isMMIO (ramStart + (0 : Fin 4).val)) >>= fun _ => (state instruction).mem[ramStart + (0 : Fin 4).val]?) = _
  rw [ordinary]
  exact byte instruction 0

/-- Witness for `el0FetchByte_eq_read`. -/
example : instruction.extractLsb' 0 8 = instruction.extractLsb' 0 8 :=
  el0FetchByte_eq_read (fetchByte0 instruction) (readByte0 instruction)

/-- **Satisfiability of the hypotheses of `el0FetchByte_eq_read`** (census A44, decision 278): on the fixture, the EL0
fetch and the EL0 data read of VA 0 both return a byte (`ADD X0, X0, #0` at VA 0). -/
theorem el0FetchByte_eq_read_sat :
    ∃ (s : State) (va : BitVec 64) (b b' : BitVec 8), el0FetchByte? s va = some b ∧ el0ReadByte? s va = some b' :=
  ⟨state 0x91000000#32, 0#64, _, _, fetchByte0 0x91000000#32, readByte0 0x91000000#32⟩

end IsaWitness.Chip.GB10.ReleaseFixture.MappedInstruction
