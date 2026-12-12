/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.LaneSplitWriteEvents
import all IsaWitness.Chip.GB10.LaneSplitLoopEvents
public import IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
public import IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3StoreCallsSat
import all IsaWitness.Chip.GB10.S3ReadCrossSat
import all IsaWitness.Chip.GB10.S3OorWitness
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFreeSat
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import IsaWitness.Std.Arch.Fetch.FetchWord
import all IsaWitness.Chip.GB10.S3ReadCrossValueSat
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFree
public import IsaWitness.Chip.GB10.LaneSplitScope
import all IsaWitness.Chip.GB10.LaneSplitScope
import IsaWitness.Std.Arch.Memory.Internal.LoadRead2
import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.Arch.Memory.Defs.StoreProof
public import IsaWitness.Chip.GB10.LaneSplitRead
import all IsaWitness.Chip.GB10.LaneSplitRead
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Kit.UserView.Defs
public import IsaWitness.Chip.GB10.LaneSplitLow
import all IsaWitness.Chip.GB10.LaneSplitLow
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdVectorStore.Defs
import all IsaWitness.Std.Kit.SimdControlFacts
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Model.Run
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureLane
public import IsaWitness.Chip.GB10.LaneSplitWrite
import all IsaWitness.Chip.GB10.LaneSplitWrite
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Cycle.Proof.ReadAlignProjection
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructureN.Defs
public import IsaWitness.Chip.GB10.LaneSplitTrace
import all IsaWitness.Chip.GB10.LaneSplitTrace
import all IsaWitness.Std.Kit.LoadStore.RangeTransfer.Defs
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.ReadAbort
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.LaneSplitLoop
import all IsaWitness.Chip.GB10.LaneSplitLoop
import all IsaWitness.Std.Kit.Memory.Defs.AccDescASIMD
import all IsaWitness.Std.Kit.Memory.Defs.AccDesc
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Kit.LoadStore.Single.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureAccess.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.Chip.GB10.LaneSplitBase
import all IsaWitness.Chip.GB10.LaneSplitBase
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Kit.LoadStore.BigEndian.Defs
public import IsaWitness.Chip.GB10.LaneSplitBaseRead
import all IsaWitness.Chip.GB10.LaneSplitBaseRead
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
public import IsaWitness.Chip.GB10.LaneSplitBaseWrite
import all IsaWitness.Chip.GB10.LaneSplitBaseWrite
public import IsaWitness.Chip.GB10.LaneSplitBaseAbort
import all IsaWitness.Chip.GB10.LaneSplitBaseAbort
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.Memory.Internal.AccDescEL0
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs
public import IsaWitness.Chip.GB10.LaneSplitDescriptor
import all IsaWitness.Chip.GB10.LaneSplitDescriptor
import all IsaWitness.Std.Kit.LoadStore.SIMDStructure.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructure.Defs
public import IsaWitness.Chip.GB10.LaneSplitReach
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
public import IsaWitness.Chip.GB10.LaneSplitLatch
import all IsaWitness.Chip.GB10.LaneSplitLatch
import all IsaWitness.Std.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.Chip.GB10.LaneSplitAccess
import all IsaWitness.Chip.GB10.LaneSplitAccess
public import IsaWitness.Chip.GB10.LaneSplitEnteredRead
import all IsaWitness.Chip.GB10.LaneSplitEnteredRead
public import IsaWitness.Chip.GB10.LaneSplitWritten
import all IsaWitness.Chip.GB10.LaneSplitWritten
public import IsaWitness.Chip.GB10.LaneSplitEnteredAbort
import all IsaWitness.Chip.GB10.LaneSplitEnteredAbort
public import IsaWitness.Chip.GB10.LaneSplitTransfer
import all IsaWitness.Chip.GB10.LaneSplitTransfer
import all IsaWitness.Chip.GB10.LaneSplitBody
public import IsaWitness.Std.Cycle.Proof.LaneSplitPrefix
public import IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Ld2Lane
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Ld2Lane
import all IsaWitness.Chip.GB10.LaneSplitHighEvents
import all IsaWitness.Chip.GB10.LaneSplitLowEvents
import all IsaWitness.Std.Cycle.Proof.TypedBytesBindV3
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3Defs
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift
public import IsaWitness.Chip.GB10.LaneSplitCase
import all IsaWitness.Chip.GB10.LaneSplitCase
import all IsaWitness.Chip.GB10.LaneSplitClass
import all IsaWitness.Std.Cycle.Proof.S3Slice
import all IsaWitness.Std.Cycle.Proof.S3Parts
open IsaWitness.Std.Forms.SimdStructure
open IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.AddSubShift IsaWitness.Std.Mem
open IsaWitness.Std.SimdReg IsaWitness.Std.LdstKit
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3ReadTagFreeOkSat IsaWitness.Chip.GB10.S3ReadCrossValueSat
namespace IsaWitness.Chip.GB10.LaneSplit
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 650000

section
variable {x : State} {see : Int}
private theorem carryHost (host : hostAt (entered x see).regs = true) {k : Bool → Prog} (h : EventHit x see (k true)) : EventHit x see (askHost k) := by
  intro s rs ms ts es
  rw [askHost_run, rs, host]
  exact h _ ((BtiStep.bumpsState_regs _ s).trans rs) ((passBumps _ s).trans ms) ((logs1 _ s).1.trans ts) ((logs1 _ s).2.trans es)

private theorem carryEl2 (el : el2At (entered x see).regs = true) {k : Bool → Prog} (h : EventHit x see (k true)) : EventHit x see (askEL2 k) := by
  intro s rs ms ts es
  rw [askEL2_run, rs, el]
  exact h _ ((BtiStep.bumpsState_regs _ s).trans rs) ((passBumps _ s).trans ms) ((logs1 _ s).1.trans ts) ((logs1 _ s).2.trans es)

private theorem carryTest {c : Regs → Bool} {p q : Prog}
    (h : EventHit x see (if c (entered x see).regs then p else q)) : EventHit x see (testRegs c p q) := by
  intro s rs ms ts es
  unfold testRegs
  rw [Prog.run_test, rs]
  split <;> rename_i he <;> simp only [he, ↓reduceIte] at h <;> exact h s rs ms ts es

-- CORE: on the witness the host FP access check and non-streaming branch both carry.
private theorem carryAdv {f dr} (hr : ReachExec image f x dr word) {p : Prog} (h : EventHit x see p) : EventHit x see (checkAdvSimd p) := by
  obtain ⟨host,el,uses,disabled,trap,stream⟩ := laneSplitEntrySimd startRW hr see
  unfold checkAdvSimd checkFpen
  apply carryHost (host.trans (by decide +kernel))
  simp only [ite_true]
  unfold checkCptr
  apply carryEl2 (el.trans (by decide +kernel))
  unfold afterEL2Query
  simp only [ite_true]
  apply carryTest
  rw [show el2TrapUsesFpen (entered x see).regs = true from uses.trans (by decide +kernel), ite_eq_left rfl]
  suffices h1 : EventHit x see (testRegs el2TrapFpenDisabled (fpTrap EL2) (checkEL3 (checkStreaming p))) from
    fun s rs ms => by rw [Prog.run_bump]; exact h1 (bumpState 2416 s) rs ms
  apply carryTest
  simp only [show el2TrapFpenDisabled (entered x see).regs = false from disabled.trans (by decide +kernel), Bool.false_eq_true, ↓reduceIte]
  unfold checkEL3
  apply carryTest
  simp only [show (hasEL3 (entered x see).regs && el3TrapEnabled (entered x see).regs) = false from trap.trans (by decide +kernel),
    Bool.false_eq_true, ↓reduceIte]
  unfold checkStreaming
  apply carryTest
  simpa only [show streaming (entered x see).regs = false from stream.trans (by decide +kernel), Bool.false_eq_true, ↓reduceIte] using h

private theorem carryDraws (sites : List Nat) {p : Prog} (h : EventHit x see p) : EventHit x see (BtiStep.bumps sites p) := by
  intro s rs ms ts es
  rw [BtiStep.run_bumps]
  exact h _ ((BtiStep.bumpsState_regs _ s).trans rs) ((passBumps _ s).trans ms) ((logs1 _ s).1.trans ts) ((logs1 _ s).2.trans es)


private theorem eventBody {f dr} (hr : ReachExec image f x dr word) (hm : x.mem = image.mem)
    (hp : projRegs x = projRegs image) : EventHit x see (Ld2Lane.program fields) := by
  change EventHit x see (singleStructureNProg 2 true (.lane .double ⟨0,by decide⟩) 1#5 none 0)
  unfold singleStructureNProg structureBaseProg
  apply carryAdv hr
  apply carryDraws
  apply eventDescriptor see hp
  intro seed
  apply eventLoop hr hm hp


end

private noncomputable abbrev onCase := BtiStep.caseOn Ld2Lane.exec Ld2Lane.form.seeIndex [7,4342]

open IsaWitness.Std.Leak
private theorem decodedEvents (real : Type) [SailReal real] {f x dr}
    (hr : ReachExec image f x dr word) (hm : x.mem = image.mem) (hp : projRegs x = projRegs image) :
    ∃ v t, (__DecodeExecute (real := real) .__A64 word : SailM Unit) x =
        .error (.User (.Error_ExceptionTaken ())) t ∧ ReadAbortDone [] v t ∧
      CycleEpilogueReady t ∧ (projRegs t).vlow 0 = 0#128 ∧ ((Release.Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧ EventsPrefix x t ∧ ∀ b, b ∈ runBytesV3 x t ↔ VaRange false 0xff8#64 8 b := by
  have H := startRW
  obtain ⟨s4,hRF,hF,hMid⟩ := hr
  have reach : ReachExec image f x dr word := ⟨s4,hRF,hF,hMid⟩
  have hb : featureAt x.regs .FEAT_BTI = true := by
    unfold featureAt
    rw [(reachExec_execInv H reach).2.2.2]
    decide +kernel
  have hctx : onCase.ctx.Holds x.regs := by
    intro a ha
    simp only [onCase, BtiStep.caseOn, List.mem_singleton] at ha
    subst a
    simp [Atom.holds,hb]
  have hc : onCase ∈ Ld2Lane.spec.cases := by
    change onCase ∈ [BtiStep.caseOff Ld2Lane.exec Ld2Lane.form.seeIndex [7,4342],onCase]
    exact .tail _ (.head _)
  have ready := userReady_of_reachExec H.toS3HypBase reach classLd
  have eq := Ld2Lane.step onCase hc real fields (BitVec.toNat x.regs._PC) x ready hctx
  obtain ⟨hstep, -, -⟩ := reachExec_details_base fullInventory image MappedRW.wCfg MappedRW.wAcc H.toS3HypBase reach
  obtain ⟨v,t,h,rest⟩ := eventBody (see := Ld2Lane.form.seeIndex) reach hm hp
    (BtiStep.bumpsState [7,4342] (entered x Ld2Lane.form.seeIndex))
    (BtiStep.bumpsState_regs _ _) ((passBumps _ _).trans hm)
    (logs1 _ _).1 (logs1 _ _).2
  have decodedRun : (__DecodeA64 (real := real) (BitVec.toNat x.regs._PC) word : SailM Unit) x =
      .error (.User (.Error_ExceptionTaken ())) t := by
    apply eq.trans
    rw [onCase,laneSplitCaseOn H reach (by decide +kernel)]
    exact h
  refine ⟨v,t,?_,rest⟩
  rw [decodeExecute_eq word x (halted_of_off hstep.off) ?_,decodedRun]
  intro e u he
  rw [decodedRun] at he
  cases he
  rfl

end IsaWitness.Chip.GB10.LaneSplit
