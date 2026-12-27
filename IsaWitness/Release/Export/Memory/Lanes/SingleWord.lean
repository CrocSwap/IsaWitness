/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Memory.Lanes.SingleWordDefs
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import IsaWitness.Chip.Interface.CycleData
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.EntryEndRegs
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.OtherCycleSyndrome
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.EntryProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Lanes.StructureAbortPc
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Lanes.StructureEntryCore
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Lanes.StructureEntryMult
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.BTypeWriteProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.EntryCycle387
public import IsaWitness.Cycle.Export.S3V2
public import IsaWitness.Cycle.Export.UserCycleParts
public import IsaWitness.Cycle.Export.UserExceptionProjections
public import IsaWitness.Cycle.Export.UserLaneFacts
public import IsaWitness.Cycle.Export.UserSimdStructL5A
public import IsaWitness.Cycle.Export.UserStepConditions
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Interface.UserSimdStruct
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.UserObserved
public import IsaWitness.Release.Export.AccessActual
public import IsaWitness.Release.Export.ActualFetch
public import IsaWitness.Release.Export.ActualRetry
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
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
public import IsaWitness.Release.Export.DirectExitFacts
public import IsaWitness.Release.Export.ErrorCallScope
public import IsaWitness.Release.Export.GuardActualFacts
public import IsaWitness.Release.Export.HostReceipt
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Lanes.Ld1LanePort
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Lanes.Ld2LanePort
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Lanes.Ld3LanePort
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Lanes.Ld4LanePort
public import IsaWitness.Release.Export.IntegralExit
public import IsaWitness.Release.Export.Memory.Lanes.LdMultPort
public import IsaWitness.Release.Export.MoveExit
public import IsaWitness.Release.Export.OtherActualDefs
public import IsaWitness.Release.Export.PrimitiveGuards
public import IsaWitness.Release.Export.Proof.Entry.ResetRunFacts
public import IsaWitness.Release.Export.Proof.Entry.SvcHost
public import IsaWitness.Release.Export.Proof.PremisesApi
public import IsaWitness.Release.Export.Proof.ProjOfExec
public import IsaWitness.Release.Export.Proof.Syndrome.SvcFlatRead
public import IsaWitness.Release.Export.Retry
public import IsaWitness.Release.Export.SimdIntegralExit
public import IsaWitness.Release.Export.SimdScaledExit
public import IsaWitness.Release.Export.SimdToFixed0
public import IsaWitness.Release.Export.SimdToFixed1
public import IsaWitness.Release.Export.SimdToFixed2
public import IsaWitness.Release.Export.SimdToFixed3
public import IsaWitness.Release.Export.SimdToFixed4
public import IsaWitness.Release.Export.SimdUnscaledExit
public import IsaWitness.Release.Export.StaticCycle
public import IsaWitness.Release.Export.StructurePrefix
public import IsaWitness.Release.Export.SveOrder
public import IsaWitness.Release.Export.TransferFaultOrder
public import IsaWitness.Release.Export.UserSpAlignProjection
public import IsaWitness.Release.Export.VectorCycle
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Memory.Lanes (singleLoad)
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Instruction.Lanes
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User
open IsaWitness.Release.Export.Faults
namespace IsaWitness.Release.Export.Memory.Lanes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open IsaWitness.Cycle.Proof.User.Lanes IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Cycle.Proof.User.Faults (BranchTail projRegs_of_execInvP)
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts

open IsaWitness.Std.SummaryPhase0
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

open IsaWitness.Std.Exception.SvcDecode
open IsaWitness.ModelIface.Step.Cycle.Internal.UserObserved
open IsaWitness.Forms.Impl.Forms

theorem singleLoad_table :
    allForms.all (fun f =>
      ((f.mask &&& 0x0d400000#32) != (f.value &&& 0xbf400000#32)) ||
      decide (f ∈ formsStructureLoads)) = true := by
  decide +kernel

omit [SailReal.Laws real] in
theorem singleLoad_form (form : ExecForm real inv w x r d cs) (word : singleLoad w) :
    d.form ∈ formsStructureLoads := by
  have hm : matchesForm d.form w = true := by
    rcases form.2.2 with ⟨hd,_⟩ | ⟨_,_,_,_,_,_,_,_,hd,_⟩
    · have cl := classify_form hd
      unfold classifyForm at cl
      have yes := List.find?_some cl
      exact yes
    · have cl := classifyAbove_form hd
      unfold classifyFormAbove at cl
      have hm := List.find?_some cl
      simp only [Bool.and_eq_true] at hm
      exact hm.2
  have hv : w &&& d.form.mask = d.form.value :=
    by
      simp only [matchesForm, Bool.and_eq_true, beq_iff_eq] at hm
      exact hm.1
  have chk := List.all_eq_true.mp singleLoad_table d.form
    (IsaWitness.Cycle.Proof.AllForms.allForms_mem _)
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at chk
  rcases chk with bad | ok
  · apply False.elim
    apply bad
    unfold singleLoad at word
    rw [← word, ← hv, ← BitVec.and_assoc, BitVec.and_comm d.form.mask]
  · exact ok

theorem singleLoad_of_mask {f : Form} (enc : w &&& f.mask = f.value)
    (m : f.mask &&& 0xbf400000#32 = 0xbf400000#32)
    (v : f.value &&& 0xbf400000#32 = 0x0d400000#32) : singleLoad w := by
  rw [← enc, BitVec.and_assoc, m] at v
  exact v

end IsaWitness.Release.Export.Memory.Lanes
