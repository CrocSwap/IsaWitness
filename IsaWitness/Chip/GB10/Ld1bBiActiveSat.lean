/- SPDX-License-Identifier: Apache-2.0 -/
module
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

public theorem mapped_transfer_post : ExactTransferPost fields (start 1 0) := by
  obtain ⟨_,_,_,_,_,_,vl,_⟩ := transfer_witness
  unfold ExactTransferPost
  rw [vl]
  intro vl0 n mask t tr tm te _ _ u init data acc ur um ue _ p eq
  obtain ⟨w,a,d,i,wr,wm,_,q,go⟩ := finish_to_load 1 0 (by decide +kernel) t tr tm te
  obtain ⟨z,h,hp⟩ := one_lane_phase wr wm q d i
  have ok : p.run u = .ok () z := eq.symm.trans (go.trans h)
  refine ⟨cycleDecodeOutcome_of_ok ok hp,⟨noME_of_ok ok,?_⟩,?_⟩
  · rw [ok]
    trivial
  · intro _
    rw [ok]
    exact ((cycleExecReady_iff z).1 hp).1.btt

public theorem active_sat {real : Type} [SailReal real] :
    (decoder Empty).select query = some ld1bBiKey ∧
    (∃ e, lookup inventory ld1bBiKey = some e ∧ WordResult e query.word (start 1 0)) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 query.word) (start 1 0) ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 query.word) (start 1 0) := by
  obtain ⟨sel,eq,r,p,l,m,_⟩ := transfer_witness
  exact ⟨sel,(gb10_ld1bBi_exact_query_release (real := real) query fields (start 1 0)
    sel eq r p l m (fun _ _ => mapped_transfer_post)).2⟩

end IsaWitness.Chip.GB10.Ld1bRegistry
