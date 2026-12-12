/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveIdleTerminal
import IsaWitness.Chip.GB10.SveEmptyMask
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
public import IsaWitness.Chip.GB10.St1bBrIdleOutcome
import all IsaWitness.Chip.GB10.St1bBrIdleOutcome
public import IsaWitness.Chip.GB10.SveFaultRelease
import IsaWitness.Std.Forms.Sve.St1bBr.Decode
import all IsaWitness.Std.Forms.Sve.Bytes.Base

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve Forms.Sve.St1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

theorem gb10_st1bBr_idle_release {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready st1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (hp : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) s.regs = 0) :
    CntdTerminal (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  apply gb10_sve_fault_release st1bBr (encode x) s ready phase latch matched
    (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x)
  intro _ t regs ph
  obtain ⟨a,init,acc,v,fetch,ar,eq⟩ := to_base x t (lengthAt s.regs).toNat
  have empty : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) t.regs = 0 := by
    rw [regs]; exact hp
  rw [empty, sve_anyActive_zero, transfer, sve_store_zero] at eq
  have mt : MatchesChipFull gb10 t.regs := by rw [regs]; exact matched
  apply CntdTerminal.transfer ar eq
  apply sve_idle_terminal _ _ _ a (Decode.cycleExecReady_sameRegs ar ph) (ar.symm ▸ mt)
  intro u _ hu
  exact ⟨⟨noME_of_ok (t := u) rfl, trivial⟩, fun h => h⟩

theorem gb10_st1bBr_unallocated_release {real : Type} [SailReal real] (x : Fields) (s : State)
    (bad : x.rm = 31#5) (ready : RegistryV2.Ready st1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    CntdTerminal (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  apply gb10_sve_fault_release st1bBr (encode x) s ready phase latch matched
    (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x)
  simp [bad]

end IsaWitness.Chip.GB10
end
