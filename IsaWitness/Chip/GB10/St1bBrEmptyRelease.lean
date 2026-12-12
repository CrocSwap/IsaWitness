/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrEmptyLength
public import IsaWitness.Chip.GB10.SveMemoryRelease
import IsaWitness.Std.Forms.Sve.St1bBr.Decode
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve.St1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

theorem gb10_st1bBr_empty_release {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready st1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (baseReg : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false)
    (hp : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) s.regs = 0) :
    CntdTerminal (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  apply gb10_sve_memory_release st1bBr (encode x) s ready phase latch matched
    (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x)
  intro _ t regs ph
  have b : x.rn.toNat ≠ 31 ∨ LdstKit.spBad t.regs = false := by rw [regs]; exact baseReg
  obtain ⟨u, same, _, _, ran⟩ := st1bBr_empty_length x t (lengthAt s.regs).toNat b
    (by rw [regs]; exact hp)
  exact ⟨u, ran, Decode.cycleExecReady_sameRegs same ph⟩

end IsaWitness.Chip.GB10
end
