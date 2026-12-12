/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrEmptyAligned
public import IsaWitness.Chip.GB10.SveMemoryRelease
import IsaWitness.Std.Forms.Sve.Ld1bBr.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBr.Decode
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.LoadStore.Align.Defs

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ld1bBr IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

/-- The reserved index needs neither an alignment check nor a predicate hypothesis. -/
theorem gb10_ld1bBr_empty_release {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (valid : x.rm = 31#5 ∨ ((x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false) ∧
      pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (SimdLength.lengthAt s.regs).toNat 8)) s.regs = 0)) :
    CntdTerminal (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  apply gb10_sve_memory_release ld1bBr (encode x) s ready phase latch matched
    (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x)
  intro allocated t hr live
  rcases valid with bad | ⟨base,zero⟩
  · simp [bad] at allocated
  obtain ⟨u,ok,_,_,next⟩ := ld1bBr_empty_finish_base (SimdLength.lengthAt s.regs).toNat x t live
    (by rw [hr]; exact base) (by rw [hr]; exact zero)
  exact ⟨u,ok,next⟩

end IsaWitness.Chip.GB10
end
