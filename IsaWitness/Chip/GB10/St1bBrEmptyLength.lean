/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrDecodeOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Chip.GB10.St1bBrGate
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

theorem st1bBr_empty_length (x : Fields) (s : State) (vl : Nat)
    (baseReg : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false)
    (hp : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs = 0) :
    ∃ u : State, u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧
      (finish x vl).run s = .ok () u := by
  let t := bumpState 6550 s
  let ks := lengthSites (streaming t.regs) t.regs
  let r := BtiStep.bumpsState ks t
  let i := bumpState 6551 r
  let d := bumpState 6552 i
  let a := skipState (Mem.accVectorSites d.regs) (bumpState 769 d)
  have dr : d.regs = s.regs := BtiStep.bumpsState_regs ks t
  have ar : a.regs = d.regs := BtiStep.bumpsState_regs _ _
  have ms := St1bBrRegistry.bumps_mem ks t
  have mu := St1bBrRegistry.bumps_mem (Mem.accVectorSites d.regs) (bumpState 769 d)
  obtain ⟨orig,ho⟩ := undef_pure (.bits 64) trivial (nextLabel 6550 s) t
  obtain ⟨off,hf⟩ := undef_pure (.bits 64) trivial (nextLabel 6551 r) i
  obtain ⟨init,hi⟩ := undef_pure (.bits vl) trivial (nextLabel 6552 i) d
  let acc := Mem.accSVEV2 .MemOp_STORE false true true (Mem.adDraw d) d.regs
  have valid : x.rn.toNat ≠ 31 ∨ LdstKit.spBad a.regs = false := by rw [ar, dr]; exact baseReg
  have idle (fetch : Prog) : ∃ u : State, u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧
      (selectBase x.rn false .done fetch).run a = .ok () u := by
    obtain ⟨u, ur, um, ue, ran⟩ := sve_empty_base x.rn .done fetch a valid
    exact ⟨u, ur.trans (ar.trans dr), um.trans (mu.1.trans ms.1), ue.trans (mu.2.trans ms.2), ran⟩
  let fetch := Prog.peek (base x.rn) fun ptr => .peek (offset x.rm) fun v =>
    readSized (zValue (zt x) vl) (transfer x (0 : BitVec (Sail.Int.toNatChecked (Int.ediv vl 8))) acc (ptr,v))
  obtain ⟨u, ur, um, ue, done⟩ := idle fetch
  refine ⟨u, ur, um, ue, ?_⟩
  have mask : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) t.regs = 0 := hp
  unfold finish
  rw [Prog.run_choose,ho]
  change (readSized (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8))) (fun v => .choose 6551 (.bits 64)
    (fun j => .choose 6552 (.bits vl) (fun k => access x v k orig j)))).run t = _
  rw [Bytes.readSized_run,mask,Prog.run_choose]
  simp only [i, r, ks] at hf
  rw [hf]
  change (Prog.choose 6552 (.bits vl) _).run i = _
  rw [Prog.run_choose,hi]
  change (access x (0 : BitVec (Sail.Int.toNatChecked (Int.ediv vl 8))) init orig off).run d = _
  rw [access, Mem.accSVEProgV2_run]
  rw [sve_anyActive_zero, transfer, sve_store_zero]
  exact done

open IsaWitness.Std.RegistryV2.Sve

theorem gb10_st1bBr_empty_length {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready st1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (baseReg : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false)
    (hp : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) s.regs = 0) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  apply gb10_st1bBr_outcome x s ready phase latch matched
  intro _ t regs ph
  have b : x.rn.toNat ≠ 31 ∨ LdstKit.spBad t.regs = false := by rw [regs]; exact baseReg
  obtain ⟨u, same, _, _, ran⟩ := st1bBr_empty_length x t (lengthAt s.regs).toNat b
    (by rw [regs]; exact hp)
  exact cycleDecodeOutcome_of_ok ran (Decode.cycleExecReady_sameRegs same ph)

end IsaWitness.Chip.GB10
end
