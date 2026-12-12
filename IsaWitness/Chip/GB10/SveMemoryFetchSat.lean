/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Chip.GB10.Ld1bBrTransferWitness
import all IsaWitness.Chip.GB10.SveFetchLength
public import IsaWitness.Chip.GB10.SveFetchSat
import all IsaWitness.Chip.GB10.SveFetchSat
import all IsaWitness.Chip.GB10.SveFetchReceipt
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Chip.GB10.SveFetchTranslation
import all IsaWitness.Chip.GB10.SveFetchImage
import all IsaWitness.Std.Kit.SimdLengthQuery.Defs
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Chip.GB10.CntbRegistered
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.Cycle.Proof.S4Fetch
import all IsaWitness.Std.Cycle.Proof.S3Fetch
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Chip.GB10.Ld1bBrActive
import all IsaWitness.Std.Cycle.Proof.S3Prefix
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Fetch.Internal.CycleAddress
import all IsaWitness.Chip.GB10.DcMappedSat
import all IsaWitness.Chip.GB10.SveFetchRam
import all IsaWitness.Chip.GB10.SveFetchCheck
import all IsaWitness.Chip.GB10.SveFetchStart
import all IsaWitness.Std.Arch.Fetch.FetchStmt
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Chip.GB10.DcMappedStart
import all IsaWitness.Chip.GB10.CycleEventsSat
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Chip.GB10.Ld1bRegistryMemory
import all IsaWitness.Chip.GB10.CntbRegistryInv
import IsaWitness.Std.Cycle.Proof.S4Fetch
public import IsaWitness.Chip.GB10.Ld1bBrEntrySat
public import IsaWitness.Chip.GB10.SveFetchFrame
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.Ld1bBrReady
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryMemory
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Cycle.ChainWalk
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SimdReg.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.SveFetchExample
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open IsaWitness.Std.Kit.Closure.WKeep (W)

open IsaWitness.Std.UserView.CycleExecuteFrames

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Chip IsaWitness.Std.UserView.Decode

public theorem ld1bBr_fetch_sat :
    let q := Ld1bBrRegistry.query
    (decoder Empty).select q = some ld1bBrKey ∧
    ∃ (s sF sX : State) (c : Translate.Cfg) (acc : AccessDescriptor) (drawn : __InstrEnc × BitVec 32),
      SveFetchHyp s c acc ∧ Mem.Store.MemPremises s ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some q.word ∧
      ReachExec s sF sX drawn q.word ∧
      SimdLength.lengthAt sX.regs = 128 ∧
      Forms.Sve.Mask.anyActive (Forms.Sve.Bytes.pValue (Forms.Sve.Ld1bBr.pg Ld1bBrRegistry.fields)
        16 sX.regs) 8 = true ∧
      (∃ e, lookup inventory ld1bBrKey = some e ∧ WordResult e q.word sX) ∧
      ∀ (real : Type) [SailReal real],
        DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) sX ∧
        NoME (__DecodeExecute (real := real) .__A64 q.word) sX ∧
        KeepsBtt (__DecodeExecute (real := real) .__A64 q.word) sX := by
  let q := Ld1bBrRegistry.query
  have sel : (decoder Empty).select q = some ld1bBrKey := Ld1bBrRegistry.transfer_witness.1
  obtain ⟨sF,sX,drawn,reach⟩ := receipt true
  have H := hyp true
  have mp := premises true
  have mt : MatchesChipFull gb10 (st true).regs := (vheWitnessMatches (-1)).full
  have vl : SimdLength.lengthAt sX.regs = 128 := by
    rw [length_frame H reach]
    decide +kernel
  have ready := sve_fetch_ready ld1bBr (by decide +kernel) rfl H reach
  have word := (sve_selected_word q ld1bBr Ld1bBrRegistry.row_mem sel ready).2
  refine ⟨sel,st true,sF,sX,wCfg,wAcc,drawn,H,mp,mt,fetch_view true,reach,vl,?_,word,?_⟩
  · unfold Forms.Sve.Bytes.pValue
    rw [predicate_frame H reach]
    decide +kernel
  intro real _
  exact (gb10_sve_fetch_release (real := real) H reach mp q rfl mt).2

end IsaWitness.Chip.GB10.SveFetchExample
