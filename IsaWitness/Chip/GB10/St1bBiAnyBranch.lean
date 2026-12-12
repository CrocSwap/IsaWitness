/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Chip.GB10.SveAbortBranch
import IsaWitness.Chip.GB10.St1bWalkTrace
import IsaWitness.Chip.GB10.SveBaseBranch
import IsaWitness.Chip.GB10.SveInvalidBranch
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Chip.GB10.SveMemoryFinishError
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Chip.GB10.St1bBiFinishLevel
public import IsaWitness.Chip.GB10.SveMemoryLevel
public import IsaWitness.Chip.GB10.St1bBiFinishLevel
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
public import IsaWitness.Chip.GB10.St1bBiFinishTaken
import IsaWitness.Std.Forms.Sve.St1bBi.Decode
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Base.Readiness
public import IsaWitness.Chip.GB10.St1bBiEntryRelease
import IsaWitness.Std.Forms.Sve.St1bBi.Binding
public import IsaWitness.Chip.GB10.St1bByteLevel
import all IsaWitness.Chip.GB10.St1bCompletedPost
import all IsaWitness.Chip.GB10.SveCntdTerminal
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Model.UserView.LocAlg
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
public import IsaWitness.Chip.GB10.St1bWalkProfile
public import IsaWitness.Chip.GB10.SveWalkFrame
public import IsaWitness.Chip.GB10.SveBaseProfile
import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Chip.GB10.SveActiveBase
public import IsaWitness.Std.Forms.Sve.St1bBi.Body
import IsaWitness.Chip.GB10.St1bBrGate
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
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
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBi
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
namespace IsaWitness.Chip.GB10
open UserView UserView.Decode Cycle Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000


open Leak.Sve
public theorem st1bBi_finish_any_branch (x : Fields) (vl : Nat) (s : State)
    (ha : s.regs.PSTATE.nRW = 0#1) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {s0 : State} {see : Int} (ram : DataMemoryBacked s0) (mem : Mem.Store.MemPremises s0) (inv : ExecInvW [] s0 s0)
    (hr : s.regs = Register.SEE.set see s0.regs) (hm : s.mem = s0.mem)
    (z : State) (ran : (finish x vl).run s = .error (.User (.Error_ExceptionTaken ())) z)
    : z.regs.__BranchTaken = true := by
  apply Classical.byContradiction
  intro nt
  let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
  let t := bumpState 6698 s
  let ks := lengthSites (streaming t.regs) t.regs
  let r := BtiStep.bumpsState ks t
  let d := bumpState 6699 r
  let u := skipState (Mem.accVectorSites d.regs) (bumpState 769 d)
  have ms := St1bBrRegistry.bumps_mem ks t
  have mu := St1bBrRegistry.bumps_mem (Mem.accVectorSites d.regs) (bumpState 769 d)
  have dr : d.regs = s.regs := BtiStep.bumpsState_regs ks t
  have ur : u.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans dr
  obtain ⟨orig,ho⟩ := undef_pure (.bits 64) trivial (nextLabel 6698 s) t
  obtain ⟨init,hi⟩ := undef_pure (.bits vl) trivial (nextLabel 6699 r) d
  let acc := Mem.accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) (Mem.adDraw d) d.regs
  let idle := transfer x mask acc orig init
  let fetch := Prog.peek (Bytes.base x.rn) fun ptr => readSized (zValue (zt x) vl) (transfer x mask acc ptr)
  have cut : (finish x vl).run s = (selectBase x.rn (Mask.anyActive mask (width x)) idle fetch).run u := by
    have pm : pValue (pg x) _ t.regs = mask := rfl
    unfold finish
    rw [Prog.run_choose,ho]
    change (readSized (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8))) (fun m => .choose 6699 (.bits vl)
      (fun j => access x m j orig))).run t = _
    rw [Bytes.readSized_run,pm,Prog.run_choose]
    simp only [d, r, ks] at hi
    rw [hi]
    change (access x mask init orig).run d = _
    rw [access,Mem.accSVEProgV2_run]
    <;> rfl
  obtain ⟨v,vr,vm,_,err⟩ := sve_base_branch x.rn (Mask.anyActive mask (width x)) idle fetch u
    (Decode.cycleExecReady_sameRegs ur phase) (ur.symm ▸ matched) (cut.symm.trans ran) nt
  have same := vr.trans ur
  have memory : v.mem = s.mem := vm.trans (mu.1.trans ms.1)
  have walk (y : State) (yr : y.regs = s.regs) (ym : y.mem = s.mem)
      (b : BitVec 64) (src : BitVec vl) (bad : (transfer x mask acc b src).run y = .error (.User (.Error_ExceptionTaken ())) z) :
      False := by
    obtain ⟨yb,yM,yi⟩ := sve_walk_frame ram mem inv (yr.trans hr) (ym.trans hm) (Decode.cycleExecReady_sameRegs yr phase)
    have hq := sveByteWriteQ_accSVEV2 y false true (x.rn.toNat != 31) (Mem.adDraw d)
    have eq : d.regs = y.regs := dr.trans yr.symm
    unfold transfer acc at bad
    rw [eq] at bad
    obtain ⟨_,_,_,_,_,_,_,_,_,trace⟩ := st1b_walk_trace mask src (width x) (lanes x vl) (address x.imm4.toInt (lanes x vl) b)
      (by rw [yr]; exact ha) yb yM yi hq (yr.symm ▸ latch) (yr.symm ▸ matched) bad
    exact nt (sve_abort_branch trace rfl (Decode.cycleExecReady_sameRegs yr phase) (yr.symm ▸ matched))
  split at err
  · unfold fetch at err
    rw [Prog.run_peek,Bytes.readSized_run] at err
    exact walk _ ((BtiStep.bumpsState_regs _ v).trans same)
      ((St1bBrRegistry.bumps_mem _ v).1.trans memory) _ _ err
  · exact walk v same memory orig init err

end IsaWitness.Chip.GB10

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve Forms.Sve.St1bBi Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2 Cycle Cycle.Proof

theorem gb10_st1bBi_any_branch {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some st1bBiKey)
    (ready : Ready st1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User (.Error_ExceptionTaken ())) z)
    : z.regs.__BranchTaken = true := by
  have active := (sve_selected_word q st1bBi (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  have encAt (u : State) (hr : u.regs = Register.SEE.set st1bBi.seeIndex s.regs) :
      ThisInstrA64 u.regs := by
    rw [hr]
    exact thisInstrA64_iff.2 (thisInstrA64_iff.1 latch)
  rcases sve_memory_finish_error st1bBi (encode x) s ready phase latch matched
    (k := finish x) (invalid := false) (binding x) (decode_eq x) ram mem inv
    (fun _ y hy my py => st1bBi_finish_taken x _ y (by rw [hy]; exact ready.aarch64)
      py (encAt y hy) (by rw [hy]; exact matched) ram mem inv hy my) z ran with
    trap | ⟨_,u,hr,hm,ph,bad⟩
  · let t := {s with regs := Register.SEE.set st1bBi.seeIndex s.regs}
    exact sve_invalid_branch false (featureAt t.regs .FEAT_BTI) t
      (v2_see_config ready _) (cycleExecReady_see s st1bBi.seeIndex phase) (encAt t rfl) matched trap
  · exact st1bBi_finish_any_branch x _ u (by rw [hr]; exact ready.aarch64) ph (encAt u hr)
      (by rw [hr]; exact matched) ram mem inv hr hm z bad
end IsaWitness.Chip.GB10
end
