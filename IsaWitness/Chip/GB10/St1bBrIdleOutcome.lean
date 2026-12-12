/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrDecodeOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Chip.GB10.SveBaseOutcome
public import IsaWitness.Chip.GB10.SveEmptyBase
import IsaWitness.Chip.GB10.SveEmptyMask
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Forms.Sve.Write.Predicate
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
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
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBr
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
open IsaWitness.Std.Cycle.Proof
public section
namespace IsaWitness.Chip.GB10
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

open IsaWitness.Std.RegistryV2.Sve

private theorem to_base (x : Fields) (s : State) (vl : Nat) :
    let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
    ∃ (a : State) (init : BitVec vl) (acc : AccessDescriptor) (v : BitVec 64 × BitVec 64) (fetch : Prog),
      a.regs = s.regs ∧ (finish x vl).run s =
        (selectBase x.rn (Mask.anyActive mask (width x)) (transfer x mask acc v init) fetch).run a := by
  intro mask
  let t := bumpState 6550 s
  let ks := lengthSites (streaming t.regs) t.regs
  let r := BtiStep.bumpsState ks t
  let i := bumpState 6551 r
  let d := bumpState 6552 i
  let a := skipState (Mem.accVectorSites d.regs) (bumpState 769 d)
  have dr : d.regs = s.regs := BtiStep.bumpsState_regs ks t
  have ar : a.regs = d.regs := BtiStep.bumpsState_regs _ _
  obtain ⟨orig,ho⟩ := undef_pure (.bits 64) trivial (nextLabel 6550 s) t
  obtain ⟨off,hf⟩ := undef_pure (.bits 64) trivial (nextLabel 6551 r) i
  obtain ⟨init,hi⟩ := undef_pure (.bits vl) trivial (nextLabel 6552 i) d
  let acc := Mem.accSVEV2 .MemOp_STORE false true true (Mem.adDraw d) d.regs
  let fetch := Prog.peek (base x.rn) fun ptr => .peek (offset x.rm) fun v =>
    readSized (zValue (zt x) vl) (transfer x mask acc (ptr,v))
  refine ⟨a, init, acc, (orig,off), fetch, ar.trans dr, ?_⟩
  have hm : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) t.regs = mask := rfl
  unfold finish
  rw [Prog.run_choose,ho]
  change (readSized (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8))) (fun v => .choose 6551 (.bits 64)
    (fun j => .choose 6552 (.bits vl) (fun k => access x v k orig j)))).run t = _
  rw [Bytes.readSized_run,hm,Prog.run_choose]
  simp only [i, r, ks] at hf
  rw [hf]
  change (Prog.choose 6552 (.bits vl) _).run i = _
  rw [Prog.run_choose,hi]
  change (access x mask init orig off).run d = _
  rw [access, Mem.accSVEProgV2_run]

theorem gb10_st1bBr_idle_outcome {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready st1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (hp : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) s.regs = 0) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  apply gb10_st1bBr_outcome x s ready phase latch matched
  intro _ t regs ph
  obtain ⟨a,init,acc,v,fetch,ar,eq⟩ := to_base x t (lengthAt s.regs).toNat
  have empty : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) t.regs = 0 := by
    rw [regs]; exact hp
  rw [empty, sve_anyActive_zero, transfer, sve_store_zero] at eq
  have mt : MatchesChipFull gb10 t.regs := by rw [regs]; exact matched
  apply decoderOutcome_of_eq eq
  apply sve_idle_outcome _ _ _ a (Decode.cycleExecReady_sameRegs ar ph) (ar.symm ▸ mt)
  intro u _ hu
  exact cycleDecodeOutcome_of_ok (t := u) rfl hu

theorem gb10_st1bBr_active_fault_outcome {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready st1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (sp : x.rn.toNat = 31) (bad : LdstKit.spBad s.regs = true)
    (active : Mask.anyActive (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv
      (lengthAt s.regs).toNat 8)) s.regs) (width x) = true) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  apply gb10_st1bBr_outcome x s ready phase latch matched
  intro _ t regs ph
  obtain ⟨a,init,acc,v,fetch,ar,eq⟩ := to_base x t (lengthAt s.regs).toNat
  have enabled : Mask.anyActive (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv
      (lengthAt s.regs).toNat 8)) t.regs) (width x) = true := by rw [regs]; exact active
  simp only [enabled, selectBase, Bool.not_true, Bool.false_eq_true, ite_false, sp,
    beq_self_eq_true, ite_true] at eq
  exact decoderOutcome_of_eq eq (sve_sp_bad_outcome fetch a (Decode.cycleExecReady_sameRegs ar ph)
    (by rw [ar,regs]; exact matched) (by rw [ar,regs]; exact bad))

end IsaWitness.Chip.GB10
end
