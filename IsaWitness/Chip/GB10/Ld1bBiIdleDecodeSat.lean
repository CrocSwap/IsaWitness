/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiStageOneIdle
public import IsaWitness.Chip.GB10.SveDecodeOk
import all IsaWitness.Chip.GB10.Ld1bRegistryGate
public import IsaWitness.Chip.GB10.Ld1bBiExactTransfer
import all IsaWitness.Chip.GB10.Ld1bMappedRead
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Forms.Sve.Bytes.Base
public import IsaWitness.Chip.GB10.Ld1bRegistryLoad
public import IsaWitness.Chip.GB10.Ld1bRegistryMemory
public import IsaWitness.Chip.GB10.SveCrossFaultSat
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.SveCrossMapping
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
public import IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Kit.Translate.Internal.View

public import IsaWitness.Chip.GB10.PtrueFinishOutcome
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
public import IsaWitness.Chip.GB10.CycleWitness
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Chip.GB10.OffWitness
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64

namespace IsaWitness.Chip.GB10.Ld1bRegistry
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength


open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

public theorem idle_decode_sat :
    let s := start 0 0
    (decoder Empty).select query = some ld1bBiKey ∧ encode fields = query.word ∧
    Ready ld1bBi s ∧ CycleExecReady s ∧ ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
    DataMemoryBacked s ∧ Mem.Store.MemPremises s ∧ ExecInvW [] s s ∧
    pValue (pg fields) (predicateSize (lengthAt s.regs).toNat) s.regs = 0 ∧
    ∃ z : State, ∀ (real : Type) [SailReal real],
      (__DecodeExecute (real := real) .__A64 query.word : SailM Unit) s = .ok () z := by
  let s := start 0 0
  have hr : s.regs = regsAt 0 0 (-1) none CntbRegistry.start.regs := by
    change s.regs = Register.SEE.set (-1) s.regs
    simp only [Register.SEE,Regs.ref_Int]
    have bank : s.regs.bank_Int.set Bank_Int.SEE (-1) = s.regs.bank_Int := by
      funext k
      by_cases h : k = .SEE
      · subst k
        rfl
      · simp [h]
    rw [bank]
  have phase : CycleExecReady s := (inv_setup 0 0 (-1) none hr []).1.1.1
  have vl : (lengthAt s.regs).toNat = 128 := by decide +kernel
  obtain ⟨u,ur,_,_,route⟩ := to_finish 0 0
  have ph : CycleExecReady u := (inv 0 0 ur []).1.1.1
  obtain ⟨z,ok,_⟩ := empty_finish_vl fields 128 u ph (by decide +kernel)
    (by rw [ur]; decide +kernel)
  refine ⟨pattern_first masks_separated row_mem row_active,encoding,ready 0 0,phase,
    thisInstrA64_iff.2 rfl,(vheWitnessMatches (-1)).full,ram_setup 0 0 (-1) none hr rfl,
    mem_setup 0 0 (-1) none hr,inv_setup 0 0 (-1) none hr [],?_,z,?_⟩
  · rw [vl]
    decide +kernel
  · intro real _
    exact sve_decode_ok phase ((route real _).trans ok)

end IsaWitness.Chip.GB10.Ld1bRegistry
