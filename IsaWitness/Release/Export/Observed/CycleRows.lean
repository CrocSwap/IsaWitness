/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Chip.Interface.CycleData
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.Observed.Exit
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
public import IsaWitness.Release.Export.DispatchAtCall
public import IsaWitness.Release.Export.EntryCycleClosed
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
public import IsaWitness.Release.Export.HintOrder
public import IsaWitness.Release.Export.HintProjection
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
public import IsaWitness.Release.Export.SysAll
public import IsaWitness.Release.Export.SysCensusRest
public import IsaWitness.Release.Export.SysEsbActual
public import IsaWitness.Release.Export.SysInstrProjection
public import IsaWitness.Release.Export.SysProjected
public import IsaWitness.Release.Export.SystemStatic
public import IsaWitness.Release.Export.TimedCase
public import IsaWitness.Release.Export.TransferFaultOrder
public import IsaWitness.Release.Export.UserReadAlignProjection
public import IsaWitness.Release.Export.UserSpAlignProjection
public import IsaWitness.Release.Export.UserSysProjection
public import IsaWitness.Release.Export.VectorCycle
public import IsaWitness.Release.Export.WideCensus
public import IsaWitness.Release.Export.WideOrder
public import IsaWitness.Release.Export.WordScope357Facts
public import IsaWitness.Release.Export.ErrorCensusCases
public import IsaWitness.Release.Export.IntegerCasesClosed
open IsaWitness.Release.Export.Faults (CaseCensus CaseExit)
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.Faults
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Lanes IsaWitness.Release.Export.Retry
open IsaWitness.Release.Export.Faults
namespace IsaWitness.Release.Observed
set_option autoImplicit false
set_option maxRecDepth 8192
public section
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}

theorem weakenFault {ts : List (Fin 32)} {a : UserRegs} {u : State}
    (h : LaneFault ts a u) : fault ts a u := by
  obtain ⟨pre,i,post,rfl,agree,ready,r,va,n,d,read,eq⟩ := h
  exact ⟨agree.mono (fun j hj => List.mem_append_left _ hj),
    ready,r,va,n,d,read,LaneAgree.of_eq eq⟩

omit [SailReal.Laws real] in
theorem weakenStructure (h : StructureEntry real inv s t) : structured real inv s t := by
  obtain ⟨none,ec,f,x,dr,w,r,u,d,cs,reach,form,ld,bad,nz,finish,eq,lanes⟩ := h
  exact ⟨none,.inl ec,f,x,dr,w,r,u,d,cs,reach,form,ld,bad,nz,finish,eq,weakenFault lanes⟩

theorem weakenCase {w : BitVec 32} {op : Form} {p : Prog} {x r : State}
    (h : CaseExit s w op p x r) : caseExit s w op p x r := by
  intro u
  refine ⟨(h u).1,fun bad nz => ?_⟩
  obtain ⟨ready,post⟩ := (h u).2 bad nz
  refine ⟨ready,?_⟩
  rcases post with eq | svc | fp | ⟨none,ld,ec,lanes⟩
  · exact .inl (.inl eq)
  · exact .inr (.inl svc)
  · exact .inr (.inr (.inl fp))
  · exact .inr (.inr (.inr ⟨none,ld,.inl ec,weakenFault lanes⟩))

end
end IsaWitness.Release.Observed
