/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAbortEsr
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteCalls
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteCalls
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.Arch.Exception.Internal.TranslateFault
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.UserView IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Retain the actual translation result so that its direction and
the abort receipt refer to the same fault. -/
public theorem sve_translate_esr {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScopeV2 s va acc c) (hSve : acc.acctype = .AccessType_SVE)
    (hNoAtomic : acc.atomicop = false)
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (direction : ∀ cut, Frame s cut → ∀ ad u, AArch64_TranslateAddress va acc true 1 cut = .ok ad u →
      ad.fault.write = (!acc.read && acc.write))
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    ∀ cut, Frame s cut → ∃ ad u,
      AArch64_TranslateAddress va acc true 1 cut = .ok ad u ∧ IsFault ad = true ∧
      ∃ final, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) final ∧
        ((Release.Boundary.entryEsr final).toNat >>> 26) % 64 = 0x24 ∧
        (Release.Boundary.entryEsr final).getLsbD 6 = (!acc.read && acc.write) := by
  intro cut frame
  have scopeCut := inScope_same_regs_memV2 scope frame.1 frame.2.1
  obtain ⟨ad, beforeAbort, translated, alt, member, _, agrees, walked, _, abi⟩ :=
    Exception.translateAddress_with_fault_shapeV2 scopeCut true 1
  have bytes : memOf cut = memOf s := by unfold memOf; rw [frame.2.1]
  have member' : alt ∈ (translate c (memOf s) (accessOf acc true) va).alts := by
    simpa only [bytes] using member
  obtain ⟨kind, level, outcome⟩ := faults alt member'
  rw [outcome] at agrees
  simp only [Agrees] at agrees
  have fault : IsFault ad = true := by
    rw [IsFault, agrees.2.1]
    cases kind <;> rfl
  obtain ⟨shape, access⟩ := abi fault
  have notFetch : (acc.acctype == AccessType.AccessType_IFETCH) = false := by
    rw [hSve]; rfl
  have base : leafBase acc (translate c (memOf cut) (accessOf acc true) va) cut = cut := by
    unfold leafBase
    split
    · exact regsAt_data notFetch _ _
    · rfl
  rw [base] at walked
  have abortRegs : beforeAbort.regs = s.regs := walked.1.trans frame.1
  obtain ⟨final,taken,ec,bit⟩ := sve_abort_esr va ad.fault beforeAbort
    (Decode.cycleExecReady_sameRegs abortRegs phase) shape (access ▸ hSve) (access ▸ hNoAtomic)
    (abortRegs.symm ▸ latch) (abortRegs.symm ▸ matched)
  exact ⟨ad,beforeAbort,translated,fault,final,taken,ec,bit.trans (direction cut frame ad beforeAbort translated)⟩

end IsaWitness.Chip.GB10
