/- SPDX-License-Identifier: Apache-2.0 -/
module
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

open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode

@[expose] public def predicateSize (vl : Nat) : Nat :=
  Sail.Int.toNatChecked (Int.ediv vl 8)

/-- The inactive walk leaves memory and the event log unchanged at every length. -/
public theorem empty_finish_vl (x : Fields) (vl : Nat) (s : State) (phase : CycleExecReady s)
    (baseReg : x.rn.toNat ≠ 31) (mask : pValue (pg x) (predicateSize vl) s.regs = (0 : BitVec (predicateSize vl))) :
    ∃ z : State, (finish x vl).run s = .ok () z ∧ z.mem = s.mem ∧ z.events = s.events ∧
      CycleExecReady z := by
  let m := (0 : BitVec (predicateSize vl))
  let t := bumpState 6140 s
  let ks := lengthSites (streaming t.regs) t.regs
  let r := BtiStep.bumpsState ks t
  let i := bumpState 6141 r
  let d := bumpState 6142 i
  let u := skipState (Mem.accVectorSites d.regs) (bumpState 769 d)
  have ms := bumps_mem ks t
  have mu := bumps_mem (Mem.accVectorSites d.regs) (bumpState 769 d)
  obtain ⟨orig,ho⟩ := undef_pure (.bits 64) trivial (nextLabel 6140 s) t
  obtain ⟨init,hi⟩ := undef_pure (.bits vl) trivial (nextLabel 6141 r) i
  obtain ⟨data,hd⟩ := undef_pure (.bits 8) trivial (nextLabel 6142 i) d
  let acc := Mem.accSVEV2 .MemOp_LOAD false true true (Mem.adDraw d) d.regs
  have ur : u.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans (BtiStep.bumpsState_regs ks t)
  have up := Decode.cycleExecReady_sameRegs (t := u) ur phase
  obtain ⟨z,ok,hm,he,hp⟩ := empty_phase_vl u up (zt x) (address x.imm4.toInt (predicateSize vl) orig) acc data init m
    (fun j => sve_active_zero _ 8 j)
  refine ⟨z,?_,hm.trans (mu.1.trans ms.1),he.trans (mu.2.trans ms.2),hp⟩
  have pm : pValue (pg x) (predicateSize vl) t.regs = m := mask
  unfold finish
  rw [Prog.run_choose,ho]
  change (readSized (pValue (pg x) (predicateSize vl)) (fun v => .choose 6141 (.bits vl)
    (fun j => .choose 6142 (.bits 8) (fun k => access x v j k orig)))).run t = _
  rw [Bytes.readSized_run,pm,Prog.run_choose]
  simp only [i, r, ks] at hi
  rw [hi]
  change (Prog.choose 6142 (.bits 8) _).run i = _
  rw [Prog.run_choose,hd]
  change (access x m init data orig).run d = _
  rw [access,Mem.accSVEProgV2_run]
  have off : Mask.anyActive m 8 = false := sve_anyActive_zero _ 8
  have notSP : (x.rn.toNat != 31) = true := by simp [baseReg]
  have chooseIdle (p q : Prog) : selectBase x.rn false p q = p := by simp [selectBase,baseReg]
  rw [off, chooseIdle, notSP]
  exact ok

end IsaWitness.Chip.GB10.Ld1bRegistry
