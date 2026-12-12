/- SPDX-License-Identifier: Apache-2.0 -/
module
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

/-- The active SP path reaches the mandatory alignment check before transfer. -/
public theorem active_sp_cut (x : Fields) (vl : Nat) (s : State) (sp : x.rn.toNat = 31)
    (active : Mask.anyActive (pValue (pg x) (predicateSize vl) s.regs) 8 = true) :
    ∃ (u : State) (p : Prog), u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧
      (finish x vl).run s = (LdstKit.spCheckProg p).run u := by
  obtain ⟨u,orig,init,data,acc,ur,um,ue,eq⟩ := finish_base x vl s _ rfl
  simp only [active,selectBase,Bool.not_true,Bool.false_eq_true,ite_false,sp,beq_self_eq_true,ite_true] at eq
  exact ⟨u,_,ur,um,ue,eq⟩

public theorem active_fault_finish (x : Fields) (vl : Nat) (s : State) (phase : CycleExecReady s)
    (matched : MatchesChipFull gb10 s.regs) (sp : x.rn.toNat = 31) (bad : LdstKit.spBad s.regs = true)
    (active : Mask.anyActive (pValue (pg x) (predicateSize vl) s.regs) 8 = true) :
    DecoderOutcome (finish x vl).run s := by
  obtain ⟨u,p,ur,_,_,eq⟩ := active_sp_cut x vl s sp active
  exact decoderOutcome_of_eq eq (sve_sp_bad_outcome p u (Decode.cycleExecReady_sameRegs ur phase)
    (by rw [ur]; exact matched) (by rw [ur]; exact bad))

end IsaWitness.Chip.GB10.Ld1bRegistry
