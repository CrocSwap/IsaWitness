/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserSplitHigh

public import IsaWitness.Release.Export.UserSplitLow
public import IsaWitness.ModelIface.Step.Export.UserSplitVector
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Sequence

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Mem.Store
namespace IsaWitness.Release.Instruction.Lanes.Split
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
open Base
open IsaWitness.Std.LdstKit IsaWitness.Std.SimdReg
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
open Sail.ConcurrencyInterfaceV1
variable [seq : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Sequence.Facts]

set_option exponentiation.threshold 4096
private abbrev sz : StructureSize := ⟨true,.double⟩

private theorem laneStep {x y : State} (acc : AccessDescriptor) (k : Prog)
    (h : Mem_read 0xff8#64 8 acc x = .ok 0#64 y)
    (p : structureElemPut sz 0 (readV 0 sz.bits x.regs) 0#64 = 0#128) :
    (loadStructureLane sz 0 0 0xff8#64 acc k).run x =
    EStateM.bind (writeV 0 (fun _ => 0#128)).run (fun _ => k.run) y := by
  simp only [loadStructureLane, Prog.run, Call.run, Mem.Call.run, sz,
    StructureLaneSize.bytes, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h,
    seq.thenProg_run, p]
  rfl

variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.LoadRead2.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts]

/-- The first lane overwrites v0 before the second read takes a data abort.
The continuation is arbitrary because the fault prevents its execution. -/
theorem twoLaneSat (k : Prog) : ∃ (s : State) (acc : AccessDescriptor) (t : State),
    acc.acctype = .AccessType_ASIMD ∧ (projRegs s).vlow 0 = 1#128 ∧
    (loadStructureLane ⟨true,.double⟩ 0 0 0xff8#64 acc
      (loadStructureLane ⟨true,.double⟩ 0 1 0x1000#64 acc k)).run s =
      .error (.User (.Error_ExceptionTaken ())) t ∧
    CycleEpilogueReady t ∧ (projRegs t).vlow 0 = 0#128 := by
  obtain ⟨u,hr,regs,mem0⟩ := low_read
  obtain ⟨v,hw,rv,mv⟩ := Leak.Split.clearsWrite u regs
  obtain ⟨t,err,ep,proj⟩ := high_read rv (mv.trans mem0)
  refine ⟨initial,simd,t,rfl,by decide +kernel,?_,ep,?_⟩
  · have put : structureElemPut sz 0 (readV 0 sz.bits initial.regs) 0#64 = 0#128 := by rfl
    rw [laneStep simd _ hr put]
    simp only [bind, EStateM.bind, hw, loadStructureLane, Prog.run, Call.run,
      Mem.Call.run, StructureLaneSize.bytes, get, getThe, MonadStateOf.get, EStateM.get, err]
  · rw [proj]
    decide +kernel

end IsaWitness.Release.Instruction.Lanes.Split
