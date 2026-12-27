/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.CycleData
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
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Release.Export.AccessActual
public import IsaWitness.Release.Export.ActualFetch
public import IsaWitness.Release.Export.ActualRetry
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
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
public import IsaWitness.Release.Export.ErrorCallScope
public import IsaWitness.Release.Export.ExclPairExit
public import IsaWitness.Release.Export.ExclPairOrder
public import IsaWitness.Release.Export.ExclPairSuccess
public import IsaWitness.Release.Export.ExclReads
public import IsaWitness.Release.Export.ExclusiveCensus
public import IsaWitness.Release.Export.FullCensus
public import IsaWitness.Release.Export.GuardActualFacts
public import IsaWitness.Release.Export.GuardedSystem
public import IsaWitness.Release.Export.HintCensus
public import IsaWitness.Release.Export.HostReceipt
public import IsaWitness.Release.Export.IntegralExit
public import IsaWitness.Release.Export.LiteralOrder
public import IsaWitness.Release.Export.Memory.Lanes.StoreTable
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
public import IsaWitness.Release.Export.SveOrder
public import IsaWitness.Release.Export.SystemStatic
public import IsaWitness.Release.Export.TransferFaultOrder
public import IsaWitness.Release.Export.UserReadAlignProjection
public import IsaWitness.Release.Export.UserSpAlignProjection
public import IsaWitness.Release.Export.VectorCycle
public import IsaWitness.Release.Export.WideCensus
public import IsaWitness.Release.Export.WideOrder
import IsaWitness.ModelIface.Step.Export.UserPacEntry
import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Proof.Faults (wideCallKinds wideErrorCalls)
open IsaWitness.Release.Export.Faults (atomicErrorCalls debugErrorCalls dsbErrorCalls gcsCalls memoryKinds memorySubsetCalls pacErrorCalls undefinedErrorCalls)
open IsaWitness.Release.Export.Proof.Faults (wideCallKinds wideErrorCalls)
open IsaWitness.Release.Export.Faults (ErrorCallQ nonDirect simpleKinds)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls)
@[expose] public noncomputable section
open IsaWitness.Release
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

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.User.Lanes
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
open IsaWitness.Release.Export.SystemCases IsaWitness.Release.Instruction.Lanes IsaWitness.Release.Export.Memory.Lanes
open IsaWitness.Release.Export.Profile
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release.Export.FaultOrderProfile

theorem tagErrorCalls (W : Footprint) (r : State) (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls @ErrorCallQ W [.tagRead, .tagWrite, .atomicRCW, .writePO] r @term := by
  intro α a u hk hi hq
  cases a with
  | mem op =>
    cases op with
    | tagRead _ _ | tagWrite _ _ _ | atomicRCW _ _ _ _ | writePO _ _ _ _ _ _ =>
      exact (hq.scope : False).elim
    | _ => simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc op => cases op <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

theorem excludedErrorCalls (W : Footprint) (r : State) (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls @ErrorCallQ W [.tagRead, .tagWrite, .atomicRCW, .gcsPush, .gcsPop, .debug] r
      @term := by
  intro α a u hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with e | e | e | e | e | e
  · exact tagErrorCalls _ _ _ a u (by simp [e])
  · exact tagErrorCalls _ _ _ a u (by simp [e])
  · exact tagErrorCalls _ _ _ a u (by simp [e])
  · exact gcsCalls _ a u (by simp [e])
  · exact gcsCalls _ a u (by simp [e])
  · exact debugErrorCalls _ a u (by simp [e])

variable {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

theorem censusErrorCalls {ks : List CallKind} (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (sub : ∀ k ∈ ks, k ∈ d.witness.effects.calls)
    (out : ∀ k ∈ ks, k ∉ [CallKind.takeException, .sys, .userSys, .sysInstr128,
      .timedWait, .callSupervisor, .checkSupervisorTrap]) :
    ErrorCalls @ErrorCallQ (censusWritesFp d.witness) ks x @PartTakenTerm := by
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have fp := (facts.census_enc_v2 inv s c acc H _ _ d.inInv).1
  have ctx := (formGapCtx H reach form).1
  intro α a u hk hi hq
  have declared := sub _ hk
  have skip := out _ hk
  by_cases memory : a.kind ∈ memoryKinds
  · exact memorySubsetCalls (ks := [a.kind]) H reach form (by simpa using declared)
      (by simpa using memory) a u (by simp) hi hq
  by_cases wide : a.kind ∈ wideCallKinds
  · exact wideErrorCalls (ks := [a.kind]) d H reach _ (by simpa using wide)
      (by simpa using declared) a u (by simp) hi (by
        have scope := hq.scope
        cases a with
        | mem op =>
          cases op <;> first | exact scope | simp [Call.kind, Mem.Call.kind, wideCallKinds] at wide
        | _ => exact scope)
  cases e : a.kind with
  | atomic => exact atomicErrorCalls ctx fp.2.2 _ a u (by simp [e]) hi hq
  | exclusivePass =>
    exact IsaWitness.Release.Export.Monitor.passErrorCalls _ fp.2.2.2.1 (facts.reachExec_execInv H reach).2.1
      (facts.memPremises_reachExec H reach H.memCfg) a u (by simp [e]) hi hq
  | pac =>
    have rc := rc_mem_callWrites (e ▸ declared : CallKind.pac ∈ d.witness.effects.calls)
    exact pacErrorCalls ctx fp.2.2.2.1 (List.mem_insert_of_mem (List.mem_append_right _ rc))
      _ a u (by simp [e]) hi hq
  | failDsbTransaction => exact dsbErrorCalls _ a u (by simp [e]) hi hq
  | writePO => exact tagErrorCalls _ _ _ a u (by simp [e]) hi hq
  | tagRead | tagWrite | atomicRCW | gcsPush | gcsPop | debug =>
    exact excludedErrorCalls _ _ _ a u (by simp [e]) hi hq
  | undefinedFault | softwareBreakpoint =>
    exact undefinedErrorCalls _ _ _ a u (by simp [e]) hi hq
  | defect δ =>
    cases a with
    | mem op => cases op <;> contradiction
    | sys op => cases op <;> contradiction
    | userSys op => cases op <;> contradiction
    | exc op => cases op <;> contradiction
    | defect op => exact (hq.scope : False).elim
    | _ => contradiction
  | _ => simp [e, memoryKinds, simpleKinds, wideCallKinds] at skip memory wide

theorem censusErrorCalls_nonDirect (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (out : ∀ k ∈ d.witness.effects.calls, k ∉ [CallKind.sys, .userSys, .sysInstr128,
      .timedWait, .callSupervisor, .checkSupervisorTrap]) :
    ErrorCalls @ErrorCallQ (censusWritesFp d.witness) (nonDirect d.witness.effects.calls)
      x @PartTakenTerm := by
  refine censusErrorCalls H reach form (fun _ h => (List.mem_filter.mp h).1) ?_
  intro k h hit
  obtain ⟨mem, ne⟩ := List.mem_filter.mp h
  rcases List.mem_cons.mp hit with rfl | bad
  · simp at ne
  exact out k mem bad

end IsaWitness.Release.Export.Faults
