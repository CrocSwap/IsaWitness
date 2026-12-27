/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.CycleData
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.Class
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.EntryEndRegs
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.OtherCycleSyndrome
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.EntryProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.BTypeWriteProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.EntryCycle387
public import IsaWitness.Cycle.Export.S3V2
public import IsaWitness.Cycle.Export.UserCycleParts
public import IsaWitness.Cycle.Export.UserExceptionProjections
public import IsaWitness.Cycle.Export.UserFaultOrder
public import IsaWitness.Cycle.Export.UserSimdStructL5A
public import IsaWitness.Cycle.Export.UserStepConditions
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Release.Export.AccessActual
public import IsaWitness.Release.Export.ActualFetch
public import IsaWitness.Release.Export.ActualRetry
public import IsaWitness.Release.Export.AtomicCensus
public import IsaWitness.Release.Export.BranchCensus
public import IsaWitness.Release.Export.BranchOrder
public import IsaWitness.Release.Export.BranchProof
public import IsaWitness.Release.Export.BranchTail
public import IsaWitness.Release.Export.BranchTailDefs
public import IsaWitness.Release.Export.Breakpoint
public import IsaWitness.Release.Export.CensusCycle
public import IsaWitness.Release.Export.CheckedCrypto
public import IsaWitness.Release.Export.CheckedFaultFamilies
public import IsaWitness.Release.Export.CheckedFpFamilies
public import IsaWitness.Release.Export.CheckedFpImm
public import IsaWitness.Release.Export.CheckedFpWidth
public import IsaWitness.Release.Export.CheckedGprFp
public import IsaWitness.Release.Export.CheckedSaturating0
public import IsaWitness.Release.Export.CheckedSaturating1
public import IsaWitness.Release.Export.CheckedSaturating2
public import IsaWitness.Release.Export.CheckedSaturating3
public import IsaWitness.Release.Export.CheckedVectorArith
public import IsaWitness.Release.Export.CheckedVectorEod
public import IsaWitness.Release.Export.CheckedVectorIndexed
public import IsaWitness.Release.Export.CheckedVectorLogic
public import IsaWitness.Release.Export.CheckedVectorLoops
public import IsaWitness.Release.Export.CheckedVectorPairs
public import IsaWitness.Release.Export.CheckedVectorShiftCompare
public import IsaWitness.Release.Export.ClassCycleDefs
public import IsaWitness.Release.Export.CryptoFaultOrder
public import IsaWitness.Release.Export.Defs.SvcForm
public import IsaWitness.Release.Export.Defs.WideCallKinds
public import IsaWitness.Release.Export.DirectExitFacts
public import IsaWitness.Release.Export.EntryFlagsCycle
public import IsaWitness.Release.Export.ErrorCallScope
public import IsaWitness.Release.Export.ExclPairExit
public import IsaWitness.Release.Export.ExclPairOrder
public import IsaWitness.Release.Export.ExclPairSuccess
public import IsaWitness.Release.Export.ExclReads
public import IsaWitness.Release.Export.ExclusiveCensus
public import IsaWitness.Release.Export.FaultVectorKit
public import IsaWitness.Release.Export.FullCensus
public import IsaWitness.Release.Export.GuardActualFacts
public import IsaWitness.Release.Export.GuardedSystem
public import IsaWitness.Release.Export.HintCensus
public import IsaWitness.Release.Export.HostReceipt
public import IsaWitness.Release.Export.IntegralExit
public import IsaWitness.Release.Export.LiteralOrder
public import IsaWitness.Release.Export.Memory.Lanes.StoreTable
public import IsaWitness.Release.Export.Memory.Lanes.Supervisor
public import IsaWitness.Release.Export.Memory.Lanes.WaitProjection
public import IsaWitness.Release.Export.MemoryCensus
public import IsaWitness.Release.Export.MoveExit
public import IsaWitness.Release.Export.OtherActualDefs
public import IsaWitness.Release.Export.PacCalls
public import IsaWitness.Release.Export.PacCensus
public import IsaWitness.Release.Export.PairCensus
public import IsaWitness.Release.Export.PairFaultOrder
public import IsaWitness.Release.Export.PrewriteActual
public import IsaWitness.Release.Export.PrimitiveGuards
public import IsaWitness.Release.Export.ProfileExclusive
public import IsaWitness.Release.Export.Proof.Effects.FaultRunFacts
public import IsaWitness.Release.Export.Proof.Entry.ResetRunFacts
public import IsaWitness.Release.Export.Proof.Entry.SvcHost
public import IsaWitness.Release.Export.Proof.Faults.WideErrorCalls
public import IsaWitness.Release.Export.Proof.PremisesApi
public import IsaWitness.Release.Export.Proof.ProjOfExec
public import IsaWitness.Release.Export.Proof.Syndrome.SvcFlatRead
public import IsaWitness.Release.Export.Retry
public import IsaWitness.Release.Export.SimdIntegralExit
public import IsaWitness.Release.Export.SimdPairCensus
public import IsaWitness.Release.Export.SimdScaledExit
public import IsaWitness.Release.Export.SimdSingleFault
public import IsaWitness.Release.Export.SimdToFixed0
public import IsaWitness.Release.Export.SimdToFixed1
public import IsaWitness.Release.Export.SimdToFixed2
public import IsaWitness.Release.Export.SimdToFixed3
public import IsaWitness.Release.Export.SimdToFixed4
public import IsaWitness.Release.Export.SimdUnscaledExit
public import IsaWitness.Release.Export.SingleCensus
public import IsaWitness.Release.Export.SingleFaultOrder
public import IsaWitness.Release.Export.StaticCycle
public import IsaWitness.Release.Export.StructureExact
public import IsaWitness.Release.Export.StructurePrefix
public import IsaWitness.Release.Export.SupervisorCase
public import IsaWitness.Release.Export.SveOrder
public import IsaWitness.Release.Export.SystemStatic
public import IsaWitness.Release.Export.TimedCase
public import IsaWitness.Release.Export.TransferFaultOrder
public import IsaWitness.Release.Export.UserReadAlignProjection
public import IsaWitness.Release.Export.UserSpAlignProjection
public import IsaWitness.Release.Export.VectorCycle
public import IsaWitness.Release.Export.WideCensus
public import IsaWitness.Release.Export.WideOrder
public import IsaWitness.Release.Export.WordScope357Facts
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step

open IsaWitness.Release.Export.Faults (entryStatusChanged)
open IsaWitness.Release.Export.SysCensusRest (systemSys)
open IsaWitness.Release.Export.SystemCases (systemUserSys)
@[expose] public noncomputable section
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User
open IsaWitness.Forms.Impl.Forms
namespace IsaWitness.Release.Export.Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

open IsaWitness.Cycle.Proof.User.Lanes
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
open IsaWitness.Release.Export.SysCensusRest
open IsaWitness.Release.Export.SystemCases IsaWitness.Release.Instruction.Lanes IsaWitness.Release.Export.Memory.Lanes
open IsaWitness.Std.Exception.SvcDecode
open IsaWitness.ModelIface.Step.Cycle.Internal.UserObserved

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
def dispatchWord (s : State) : Bool :=
  (cycleA64Word s).any fun w => (systemUserSys ++ systemSys).any (fun g => matchesForm g w)

theorem dispatchMask : ∀ g ∈ systemUserSys ++ systemSys,
    g.mask &&& 0xff000000#32 = 0xff000000#32 ∧
    g.value &&& 0xff000000#32 = 0xd5000000#32 := by decide +kernel

theorem dispatchByte (h : dispatchWord s = true) :
    ∃ w, cycleA64Word s = some w ∧ w &&& 0xff000000#32 = 0xd5000000#32 := by
  unfold dispatchWord at h
  cases obs : cycleA64Word s with
  | none => simp [obs] at h
  | some w =>
    rw [obs] at h
    obtain ⟨g, mem, matchG⟩ := List.any_eq_true.mp h
    obtain ⟨mask, val⟩ := dispatchMask _ mem
    have hit : w &&& g.mask = g.value := by
      simp only [matchesForm, Bool.and_eq_true, beq_iff_eq] at matchG
      exact matchG.1
    refine ⟨w, rfl, ?_⟩
    rw [← val, ← hit, BitVec.and_assoc, mask]

end IsaWitness.Release.Export.Faults
