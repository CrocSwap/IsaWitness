/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveActiveBase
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

/-- Reach the architectural base selection before any data transfer. -/
private theorem seed_base (x : Fields) (vl : Nat) (s : State)
    (m : BitVec (predicateSize vl)) (mask : pValue (pg x) (predicateSize vl) s.regs = m) :
    ∃ (u : State) (orig : BitVec 64) (init : BitVec vl) (data : BitVec 8) (seed : AccessDescriptor),
      u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧
      let acc := Mem.accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed s.regs
      let k := transfer x m init data acc
      (finish x vl).run s =
        (selectBase x.rn (Mask.anyActive m 8) (k orig) (.peek (Bytes.base x.rn) k)).run u := by
  let t := bumpState 6140 s
  let ks := lengthSites (streaming t.regs) t.regs
  let r := BtiStep.bumpsState ks t
  let i := bumpState 6141 r
  let d := bumpState 6142 i
  let u := skipState (Mem.accVectorSites d.regs) (bumpState 769 d)
  obtain ⟨orig,ho⟩ := undef_pure (.bits 64) trivial (nextLabel 6140 s) t
  obtain ⟨init,hi⟩ := undef_pure (.bits vl) trivial (nextLabel 6141 r) i
  obtain ⟨data,hd⟩ := undef_pure (.bits 8) trivial (nextLabel 6142 i) d
  have dr : d.regs = s.regs := BtiStep.bumpsState_regs ks t
  have ur : u.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans (BtiStep.bumpsState_regs ks t)
  have ms := bumps_mem ks t
  have mu := bumps_mem (Mem.accVectorSites d.regs) (bumpState 769 d)
  refine ⟨u,orig,init,data,Mem.adDraw d,ur,mu.1.trans ms.1,mu.2.trans ms.2,?_⟩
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
  unfold u
  rw [access,Mem.accSVEProgV2_run,dr]

public theorem seed_cut (x : Fields) (vl : Nat) (s : State)
    (m : BitVec (predicateSize vl)) (mask : pValue (pg x) (predicateSize vl) s.regs = m)
    (active : Mask.anyActive m 8 = true)
    (safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false) :
    ∃ (t : State) (init : BitVec vl) (data : BitVec 8) (seed : AccessDescriptor),
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.events = s.events ∧
      let acc := Mem.accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed s.regs
      (finish x vl).run s =
        (load m (zt x) (predicateSize vl)
          (address x.imm4.toInt (predicateSize vl) (Bytes.base x.rn s.regs)) acc data init).run t := by
  obtain ⟨u,orig,init,data,seed,ur,um,ue,eq⟩ := seed_base x vl s m mask
  let acc := Mem.accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed s.regs
  let k := transfer x m init data acc
  obtain ⟨t,tr,tm,te,go⟩ := sve_active_base x.rn (k orig) (.peek (Bytes.base x.rn) k) u
    (by rw [ur]; exact safe)
  have regs := tr.trans ur
  refine ⟨t,init,data,seed,regs,tm.trans um,te.trans ue,?_⟩
  rw [active] at eq
  refine eq.trans (go.trans ?_)
  change (k (Bytes.base x.rn t.regs)).run t = _
  rw [regs]
  rfl

end IsaWitness.Chip.GB10.Ld1bRegistry
