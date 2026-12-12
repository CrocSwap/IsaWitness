/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
public import IsaWitness.Chip.GB10.Ld1bBiDrawCut
public import IsaWitness.Chip.GB10.Ld1bBiOneLanePhase
public import IsaWitness.Chip.GB10.Ld1bBiTransferWitness
public import IsaWitness.Chip.GB10.Ld1bBiExactQuery
import all IsaWitness.Chip.GB10.Ld1bBiExactTransfer
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SimdShiftRetry
import all IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Chip.GB10.Ld1bBiFinishBase
public import IsaWitness.Chip.GB10.SveBaseOutcome
public import IsaWitness.Chip.GB10.Ld1bBiEmptyWalk
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
public import IsaWitness.Chip.GB10.Ld1bEmptyWalk
public import IsaWitness.Chip.GB10.SveEmptyMask
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Chip.GB10.Ld1bRegistryLoad
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveTracePrefix
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Ld1bBiProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
public import IsaWitness.Chip.GB10.Ld1bRegistryGate
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.ReadRun
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Kit.Memory.Internal.AccDescSVEAll
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Base.Draw

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBi
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10.Ld1bRegistry
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Leak

open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip

public theorem transfer_ready (m : BitVec 16) (b : BitVec 64) :
    let s := start m b
    CycleExecReady s ∧ ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
      (lengthAt s.regs).toNat = 128 := by
  let s := start m b
  have hr : s.regs = regsAt m b (-1) none CntbRegistry.start.regs := by
    change s.regs = Register.SEE.set (-1) s.regs
    simp only [Register.SEE,Regs.ref_Int]
    have bank : s.regs.bank_Int.set Bank_Int.SEE (-1) = s.regs.bank_Int := by
      funext k
      by_cases h : k = .SEE
      · subst k
        rfl
      · simp [h]
    rw [bank]
  have phase : CycleExecReady s := (inv_setup m b (-1) none hr []).1.1.1
  have vl : (lengthAt (start 1 0).regs).toNat = 128 := transfer_witness.2.2.2.2.2.2.1
  exact ⟨phase,thisInstrA64_iff.2 rfl,(vheWitnessMatches (-1)).full,vl⟩

public theorem taken_transfer_post (m : BitVec 16) (b : BitVec 64)
    (faults : ∀ t : State, t.regs = (dispatched m b).regs → t.mem = (start m b).mem →
      t.events = (start m b).events →
      ∃ z, (finish fields 128).run t = .error (.User (.Error_ExceptionTaken ())) z ∧
        CycleEpilogueReady z ∧ BttNotReset z.regs) : ExactTransferPost fields (start m b) := by
  have vl := (transfer_ready m b).2.2.2
  unfold ExactTransferPost
  rw [vl]
  intro vl0 n mask t tr tm te _ _ u init data acc ur um ue _ p eq
  obtain ⟨z,h,hp,hb⟩ := faults t tr tm te
  have bad : p.run u = .error (.User (.Error_ExceptionTaken ())) z := eq.symm.trans h
  refine ⟨cycleDecodeOutcome_of_taken bad hp,⟨noME_iff.2 ?_,?_⟩,?_⟩
  · intro e v ran
    rw [bad] at ran
    cases ran
    exact ⟨_, rfl⟩
  · rw [bad]
    rfl
  · intro _
    rw [bad]
    exact hb

public theorem selected_transfer {real : Type} [SailReal real] (m : BitVec 16) (b : BitVec 64)
    (post : ExactTransferPost fields (start m b)) :
    (decoder Empty).select query = some ld1bBiKey ∧
    (∃ e, lookup inventory ld1bBiKey = some e ∧ WordResult e query.word (start m b)) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 query.word) (start m b) ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 query.word) (start m b) := by
  obtain ⟨p,l,mt,_⟩ := transfer_ready m b
  have sel : (decoder Empty).select query = some ld1bBiKey := pattern_first masks_separated row_mem row_active
  exact ⟨sel,(gb10_ld1bBi_exact_query_release (real := real) query fields (start m b)
    sel encoding (ready m b) p l mt (fun _ _ => post)).2⟩

end IsaWitness.Chip.GB10.Ld1bRegistry
