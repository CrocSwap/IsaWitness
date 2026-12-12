/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.LaneSplitTdccRead
import all IsaWitness.Chip.GB10.LaneSplitTdccRead
import all IsaWitness.Chip.GB10.LaneSplitEnteredAbort
import all IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3StoreCallsSat
import all IsaWitness.Chip.GB10.S3ReadCrossSat
import all IsaWitness.Chip.GB10.S3OorWitness
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFreeSat
import all IsaWitness.Chip.GB10.S3ReadCrossValueSat
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFree
import all IsaWitness.Chip.GB10.LaneSplitScope
import all IsaWitness.Std.Arch.Memory.Defs.StoreProof
import all IsaWitness.Chip.GB10.LaneSplitRead
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Kit.UserView.Defs
import all IsaWitness.Chip.GB10.LaneSplitLow
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdVectorStore.Defs
import all IsaWitness.Std.Kit.SimdControlFacts
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Model.Run
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureLane
import all IsaWitness.Chip.GB10.LaneSplitWrite
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Cycle.Proof.ReadAlignProjection
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructureN.Defs
import all IsaWitness.Chip.GB10.LaneSplitTrace
import all IsaWitness.Std.Kit.LoadStore.RangeTransfer.Defs
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.ReadAbort
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Chip.GB10.LaneSplitLoop
import all IsaWitness.Std.Kit.Memory.Defs.AccDescASIMD
import all IsaWitness.Std.Kit.Memory.Defs.AccDesc
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Kit.LoadStore.Single.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureAccess.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt
import all IsaWitness.Chip.GB10.LaneSplitBase
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Kit.LoadStore.BigEndian.Defs
import all IsaWitness.Chip.GB10.LaneSplitBaseRead
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import all IsaWitness.Chip.GB10.LaneSplitBaseWrite
import all IsaWitness.Chip.GB10.LaneSplitBaseAbort
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.Memory.Internal.AccDescEL0
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs
import all IsaWitness.Chip.GB10.LaneSplitDescriptor
import all IsaWitness.Std.Kit.LoadStore.SIMDStructure.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructure.Defs
import all IsaWitness.Chip.GB10.LaneSplitReach
import all IsaWitness.Chip.GB10.LaneSplitImage
import all IsaWitness.Chip.GB10.LaneSplitRam
import all IsaWitness.Chip.GB10.LaneSplitStart
import all IsaWitness.Chip.GB10.LaneSplitFetch
import all IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Proof.S4Fetch
import all IsaWitness.Std.Model.BtiStep.Defs
import all IsaWitness.Std.Arch.Exception.Defs.RestoreCompose
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.Transport
import all IsaWitness.Chip.GB10.LaneSplitLatch
import all IsaWitness.Std.Kit.Memory.Defs.AccDescEL0
import all IsaWitness.Chip.GB10.LaneSplitAccess
import all IsaWitness.Chip.GB10.LaneSplitEnteredRead
import all IsaWitness.Chip.GB10.LaneSplitWritten
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Std.Forms.SimdStructure IsaWitness.Std.SimdAccess IsaWitness.Std.Forms.AddSubShift
open IsaWitness.Std.Release
open IsaWitness.Std.Mem IsaWitness.Std.SimdReg IsaWitness.Std.LdstKit
open IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.Chip.GB10.LaneSplit
open S3StoreOkSat S3ReadTagFreeOkSat S3ReadCrossValueSat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

private theorem actualHighTd {f x dr} (hr : ReachExec imageT f x dr word) (see : Int) (hx : x.mem = image.mem)
    (bits : BitVec 2048) {u : State} (r : u.regs = (written x see bits).regs) (m : u.mem = image.mem)
    (seed : AccessDescriptor) :
    ∃ t, Mem_read 0x1000#64 8 (ad x see seed) u = .error (.User (.Error_ExceptionTaken ())) t ∧
      ReadAbortDone [] u t ∧ CycleEpilogueReady t ∧ projRegs t = projRegs u := by
  have im : memOf u = memOf image := by unfold memOf; rw [m]
  have h := writtenInvTd hr see bits
  have hw := h.1.1
  have sc0 := actualScopeTd hr see seed nextScope.cfg h
  have mx : (written x see bits).mem = image.mem := hx
  have sc := inScope_transport sc0 r (by rw [im]; unfold memOf; rw [mx]) (by rw [m,mx]; exact fun _ h => h)
  have ma := memPremises_of_execInvW (reachExec_execInv startT hr).2.1 h
    (memPremises_reachExec startT hr imageMPT)
  have memory := memPremises_regs ma sc0.execEL0 r
  have inv : ExecInvW [] u u := execInvW_start [] u
    (UserView.Decode.cycleExecReady_sameRegs r hw.1)
    (r ▸ hw.2.1) (r ▸ hw.2.2.1) (r ▸ hw.2.2.2.1)
  have data := adData x see seed
  have faults : ∀ a ∈ (translate c1 (memOf u)
      (accessOf (ad x see seed) (IsAligned__1 0x1000#64 (8 : Nat))) 0x1000#64).alts,
      ∃ k l, a.outcome = .fault k l := by
    rw [im, show IsAligned__1 0x1000#64 (8 : Nat) = true by decide +kernel,
      show accessOf (ad x see seed) true = accessOf simd true from rfl]
    exact imageFault
  have q : inQuantity16 0x1000#64 8 := by unfold inQuantity16; decide +kernel
  obtain ⟨t,err,receipt⟩ := memRead_fault_entry witFp sc.aarch64 inv sc rfl width8 data
    (adPlain x see seed) q memory faults
  obtain ⟨z,err2,ep,proj⟩ := memRead_quantity_fault_taken_with_terminal memory width8 rfl
    (readAlignmentGuard_of_unordered sc data memory (adPlain x see seed)) q
    (translateData_fault_taken_with_terminal sc data.data _ faults
      (abort_projection_terminal inv.1.1 (acc := ad x see seed) rfl _ rfl))
  rw [err] at err2
  cases err2
  exact ⟨t, err, receipt, ep, proj⟩

end IsaWitness.Chip.GB10.LaneSplit
