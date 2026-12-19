/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Structure.TripleImageDefs
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Proof.User.Lanes.StructureOrderDefs
public import IsaWitness.Cycle.Proof.User.Lanes.LaneSplitCore

@[expose] public noncomputable section

/-! # User Lane L5D (`M3` A40): `LaneTripleImage` — D393 GB10 LD3Lane image at PC=0, X1=0xff0

Constructs the concrete 4 KiB 4-level page-table and physical-memory image for
`LD3 {v0.d, v1.d, v2.d}[0], [x1]` at `PC = 0#64`, `X1 = 0xff0#64`:
- `PC = 0..3` maps to PA `0x20000..0x20003` containing `tripleWord`
- Lane 0 (`0xff0..0xff7`) maps to PA `0x20ff0..0x20ff7` (all zero bytes)
- Lane 1 (`0xff8..0xfff`) maps to PA `0x20ff8..0x20fff` (all zero bytes)
- Lane 2 (`0x1000`) is unmapped (L3 translation fault)
-/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release
open IsaWitness.Cycle.Proof.User.Lanes

namespace IsaWitness.Cycle.Proof.User.Structure
set_option autoImplicit false

theorem tripleWord_clearTop : tripleWord.getLsbD 31 = false := by decide

theorem tripleWord_schedule : structureTargets tripleWord = [0, 1, 2] := by decide

/-- All table addresses `< 0x4000` are non-MMIO. -/
theorem tripleMem_nonMMIO_tables {a : Nat} (h : a < 0x4000) : Translate.isMMIO a = false := by
  have hsh : a >>> 16 = 0 := by omega
  simp [Translate.isMMIO, hsh]; decide

/-- All mapped page addresses in `[0x20000, 0x21000)` are non-MMIO. -/
theorem tripleMem_nonMMIO_page {a : Nat} (hlo : 0x20000 ≤ a) (hhi : a < 0x21000) :
    Translate.isMMIO a = false := by
  have hsh : a >>> 16 = 2 := by omega
  simp [Translate.isMMIO, hsh]; decide

/-- Fetch at `PC = 0#64` translates cleanly to PA `0x20000` with no leaf update. -/
theorem tripleTranslate_fetch_pc0 :
    Translate.okResult (Translate.translate tripleCfg tripleMem fetchAccess4 0#64) =
    some (0x20000, none) := rfl

/-- Fetch at `PC = 0#64` has no residual walk alternatives. -/
theorem tripleTranslate_fetch_pc0_residuals :
    (Translate.translate tripleCfg tripleMem fetchAccess4 0#64).residuals = [] := rfl

private def isOkNoUpd (pa : Nat) : Option (Nat × Option Translate.LeafUpdate) → Bool
  | some (p, none) => p == pa
  | _ => false

private theorem eq_some_none_of_isOkNoUpd {pa : Nat}
    {x : Option (Nat × Option Translate.LeafUpdate)} (h : isOkNoUpd pa x = true) :
    x = some (pa, none) := by
  cases x with
  | none => cases h
  | some p =>
    rcases p with ⟨q, u⟩
    cases u with
    | some _ => cases h
    | none =>
      simp only [isOkNoUpd, beq_iff_eq] at h
      rw [h]

/-- First 8-byte LD3 lane (`0xff0..0xff7`) is mapped to PA `0x20ff0..0x20ff7`. -/
theorem tripleTranslate_read_lane0 (i : Fin 8) :
    Translate.okResult (Translate.translate tripleCfg tripleMem readAccess
      (0xff0#64 + BitVec.ofNat 64 i.val)) = some (0x20ff0 + i.val, none) :=
  eq_some_none_of_isOkNoUpd (by revert i; decide +kernel)

/-- Second 8-byte LD3 lane (`0xff8..0xfff`) is mapped to PA `0x20ff8..0x20fff`. -/
theorem tripleTranslate_read_lane1 (i : Fin 8) :
    Translate.okResult (Translate.translate tripleCfg tripleMem readAccess
      (0xff8#64 + BitVec.ofNat 64 i.val)) = some (0x20ff8 + i.val, none) :=
  eq_some_none_of_isOkNoUpd (by revert i; decide +kernel)

/-- Third 8-byte LD3 lane (`0x1000`) is unmapped (`okResult = none`). -/
theorem tripleTranslate_read_lane2_absent :
    Translate.okResult (Translate.translate tripleCfg tripleMem readAccess 0x1000#64) =
    none := by
  have h : (Translate.okResult
      (Translate.translate tripleCfg tripleMem readAccess 0x1000#64)).isNone = true := by
    decide +kernel
  exact Option.isNone_iff_eq_none.mp h

/-- Every walk alternative for the third LD3 lane (`0x1000`) is an L3 translation fault. -/
theorem tripleTranslate_read_lane2_fault :
    ∀ alt ∈ (Translate.translate tripleCfg tripleMem readAccess 0x1000#64).alts,
      alt.outcome = .fault .translation 3 := by
  have h : (Translate.translate tripleCfg tripleMem readAccess 0x1000#64).alts.all
      (fun alt => match alt.outcome with
        | .fault .translation l => l == 3
        | _ => false) = true := by
    decide +kernel
  intro alt halt
  have hm := List.all_eq_true.mp h alt halt
  cases ho : alt.outcome with
  | ok _ _ _ _ => rw [ho] at hm; cases hm
  | fault k l =>
    rw [ho] at hm
    cases k <;> try cases hm
    simp only [beq_iff_eq] at hm
    rw [hm]

/-- The 4 bytes at PA `0x20000..0x20003` reconstruct `tripleWord`. -/
theorem tripleMem_fetchWord_pc0 :
    flatWordAt (fun va => tripleMem (0x20000 + va.toNat)) 0#64 = tripleWord := by
  decide +kernel

/-- All 8 bytes of lane 0 (`0x20ff0..0x20ff7`) are zero. -/
theorem tripleMem_lane0_zero (i : Fin 8) : tripleMem (0x20ff0 + i.val) = 0#8 := by
  revert i; decide +kernel

/-- All 8 bytes of lane 1 (`0x20ff8..0x20fff`) are zero. -/
theorem tripleMem_lane1_zero (i : Fin 8) : tripleMem (0x20ff8 + i.val) = 0#8 := by
  revert i; decide +kernel

end IsaWitness.Cycle.Proof.User.Structure
