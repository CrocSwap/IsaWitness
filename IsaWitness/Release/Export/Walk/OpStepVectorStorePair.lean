/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Walk.VectorStore
public import IsaWitness.Release.Export.Walk.VectorLoad
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.S3V2.StraddleWriteP

/-! STP of two vector registers with no premise about the flags of the page. The first store may set the access flag or
make a writable page dirty. Its whole effect is one more `TakenInv` step, and a write grant is kept by such a step. -/
open IsaWitness.Release.Export.CycleKeepsUser (census_of_agree keepLocs seeSet_restore)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall_at_exec)
open IsaWitness.Release.Export.KitMem (WriteNoAlias)
open IsaWitness.Release.Export.ReadReadyView.MachineScope (aa64el0 aarch64 curSS debugQuiet execEL0 noA32 noSPE s1on)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full reachFetchHyp run_peek site_mem)
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Walk.Simd
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.ModelIface.ModelFacts IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
open IsaWitness.Release.Export.SvebM1b
open KitMem KitStoreVec
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.SimdFpPair
open IsaWitness.Forms.Impl.LdstKit (VectorPairSize VectorPairAddressing strVectorPairProg storeVectorPair vectorPairExit)
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.Std.Cycle.Proof.S3V2Surge (takenInv_store' takenInv_update_at' takenInv_congr')
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
attribute [local instance] IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts

/-! ## One store as a `TakenInv` step -/

/-! ## The three STP forms -/

theorem shapeOffset (f : StpOffset.Fields) (sz : VectorPairSize) (size : pairSize f.opc = some sz) :
    ∀ c ∈ StpOffset.data.cases, BtiShape StpOffset.form.seeIndex []
      (strVectorPairProg .offset sz f.rn f.rt.toFin f.rt2.toFin (pairOffset sz f.imm)) (c.prog Rat f) := by
  have hp : StpOffset.program f = strVectorPairProg .offset sz f.rn f.rt.toFin f.rt2.toFin (pairOffset sz f.imm) := by
    unfold StpOffset.program
    rw [size]
    rfl
  rw [← hp]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact ⟨false, rfl⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨true, rfl⟩
  · cases h

theorem shapePost (f : StpPost.Fields) (sz : VectorPairSize) (size : pairSize f.opc = some sz) :
    ∀ c ∈ StpPost.data.cases, BtiShape StpPost.form.seeIndex []
      (strVectorPairProg .postIndexed sz f.rn f.rt.toFin f.rt2.toFin (pairOffset sz f.imm)) (c.prog Rat f) := by
  have hp : StpPost.program f = strVectorPairProg .postIndexed sz f.rn f.rt.toFin f.rt2.toFin (pairOffset sz f.imm) := by
    unfold StpPost.program
    rw [size]
    rfl
  rw [← hp]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact ⟨false, rfl⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨true, rfl⟩
  · cases h

theorem shapePre (f : StpPre.Fields) (sz : VectorPairSize) (size : pairSize f.opc = some sz) :
    ∀ c ∈ StpPre.data.cases, BtiShape StpPre.form.seeIndex []
      (strVectorPairProg .preIndexed sz f.rn f.rt.toFin f.rt2.toFin (pairOffset sz f.imm)) (c.prog Rat f) := by
  have hp : StpPre.program f = strVectorPairProg .preIndexed sz f.rn f.rt.toFin f.rt2.toFin (pairOffset sz f.imm) := by
    unfold StpPre.program
    rw [size]
    rfl
  rw [← hp]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact ⟨false, rfl⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨true, rfl⟩
  · cases h

end IsaWitness.Release.Export.Walk.Simd
end
