/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveBaseSaved
public import IsaWitness.Chip.GB10.Ld1bPrefixFault
public import IsaWitness.Chip.GB10.SveAbortSaved
import all IsaWitness.Chip.GB10.Ld1bBrFinishTaken
public import IsaWitness.Chip.GB10.SveBaseProfile
public import IsaWitness.Chip.GB10.Ld1bWalkProfile
public import IsaWitness.Chip.GB10.SveWalkFrame
import all IsaWitness.Chip.GB10.S3StraddleSat
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
public import IsaWitness.Chip.GB10.Ld1bBrGate
public import IsaWitness.Chip.GB10.Ld1bBrDecodeOutcome
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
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
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBr
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10.Ld1bBrRegistry
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
open IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Leak.Sve

public theorem finish_saved (x : Fields) (vl : Nat) {s t : State} {see : Int}
    (ha : s.regs.PSTATE.nRW = 0#1) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (hr : t.regs = Register.SEE.set see s.regs) (hm : t.mem = s.mem) (live : CycleExecReady t)
    (z : State) (ran : (finish x vl).run t = .error (.User (.Error_ExceptionTaken ())) z) :
    z.regs.bank_BitVec_64 (Exception.elrOf z.regs.PSTATE.EL) = t.regs._PC ∧
    z.regs.PSTATE.N = t.regs.PSTATE.N ∧ z.regs.PSTATE.Z = t.regs.PSTATE.Z ∧
    z.regs.PSTATE.C = t.regs.PSTATE.C ∧ z.regs.PSTATE.V = t.regs.PSTATE.V := by
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  let mask := pValue (pg x) n t.regs
  obtain ⟨u,acc,data,init,ur,um,_,⟨seed,desc⟩,orig,go⟩ := finish_descriptor vl x t mask rfl
  have matchedU : MatchesChipFull gb10 u.regs := by rw [ur,hr]; exact matched
  rcases sve_base_saved _ _ _ _ u
    (Decode.cycleExecReady_sameRegs ur live) matchedU (go.symm.trans ran) with saved | ⟨v,vr,vm,_,bad⟩
  · rw [ur] at saved
    exact saved
  have regs := vr.trans ur
  obtain ⟨backed,ctrl,frame⟩ := sve_walk_frame ram mem inv (regs.trans hr)
    (vm.trans (um.trans hm)) (Decode.cycleExecReady_sameRegs regs live)
  have hq : SveByteReadQ v 1 acc := by
    rw [desc,← vr]
    exact sveByteReadQ_accSVEV2 v false true true seed
  have resultAt (a : BitVec 64 × BitVec 64)
      (err : (transfer x mask init data acc a).run v = .error (.User (.Error_ExceptionTaken ())) z) : z.regs.bank_BitVec_64 (Exception.elrOf z.regs.PSTATE.EL) = t.regs._PC ∧
    z.regs.PSTATE.N = t.regs.PSTATE.N ∧ z.regs.PSTATE.Z = t.regs.PSTATE.Z ∧
    z.regs.PSTATE.C = t.regs.PSTATE.C ∧ z.regs.PSTATE.V = t.regs.PSTATE.V := by
    have mt : MatchesChipFull gb10 v.regs := by rw [vr]; exact matchedU
    obtain ⟨_,_,_,_,_,_,_,_,_,trace⟩ := ld1b_prefix_fault mask (zt x) data init n (address a)
      (by rw [regs,hr]; exact ha) backed ctrl frame hq (by rw [regs,hr]; exact latch) mt err
    have saved := sve_abort_saved trace
    rw [regs] at saved
    exact saved
  split at bad
  · exact resultAt (base x.rn v.regs,offset x.rm v.regs) bad
  · exact resultAt orig bad

end IsaWitness.Chip.GB10.Ld1bBrRegistry
