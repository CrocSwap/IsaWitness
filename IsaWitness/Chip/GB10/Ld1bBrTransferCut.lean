/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveActiveBase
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
public section

/-- Active indexed load, with both address inputs read from the original registers.
Only the seed of the access descriptor is unconstrained. -/
theorem transfer_cut (x : Fields) (vl : Nat) (s : State)
    (mask : BitVec (Sail.Int.toNatChecked (Int.ediv vl 8))) (read : pValue (pg x) _ s.regs = mask)
    (active : Mask.anyActive mask 8 = true)
    (safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false) :
    ∃ (v : State) (seed : AccessDescriptor) (data : BitVec 8) (init : BitVec vl),
      v.regs = s.regs ∧ v.mem = s.mem ∧ v.events = s.events ∧
      (finish x vl).run s =
        (load mask (zt x) (Sail.Int.toNatChecked (Int.ediv vl 8))
          (address (base x.rn s.regs, offset x.rm s.regs))
          (Mem.accSVEV2 .MemOp_LOAD false true true seed s.regs) data init).run v := by
  let t := bumpState 5923 s
  let ks := lengthSites (streaming t.regs) t.regs
  let r := BtiStep.bumpsState ks t
  let i := bumpState 5924 r
  let j := bumpState 5925 i
  let d := bumpState 5926 j
  let u := skipState (Mem.accVectorSites d.regs) (bumpState 769 d)
  have dr : d.regs = s.regs := BtiStep.bumpsState_regs ks t
  have ur : u.regs = d.regs := BtiStep.bumpsState_regs _ _
  have ms := bumps_mem ks t
  have mu := bumps_mem (Mem.accVectorSites d.regs) (bumpState 769 d)
  obtain ⟨orig,ho⟩ := undef_pure (.bits 64) trivial (nextLabel 5923 s) t
  obtain ⟨init,hi⟩ := undef_pure (.bits vl) trivial (nextLabel 5924 r) i
  obtain ⟨data,hd⟩ := undef_pure (.bits 8) trivial (nextLabel 5925 i) j
  obtain ⟨off,hf⟩ := undef_pure (.bits 64) trivial (nextLabel 5926 j) d
  let acc := Mem.accSVEV2 .MemOp_LOAD false true true (Mem.adDraw d) d.regs
  let k := transfer x mask init data acc
  let fetch := Prog.peek (base x.rn) fun ptr => .peek (offset x.rm) fun w => k (ptr,w)
  have same := ur.trans dr
  obtain ⟨v,vr,vm,ve,go⟩ := sve_active_base x.rn (k (orig,off)) fetch u (by rw [same]; exact safe)
  have regs := vr.trans same
  refine ⟨v,Mem.adDraw d,data,init,regs,vm.trans (mu.1.trans ms.1),ve.trans (mu.2.trans ms.2),?_⟩
  have hm : pValue (pg x) _ t.regs = mask := read
  unfold finish
  rw [Prog.run_choose,ho]
  change (readSized (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8))) (fun v => .choose 5924 (.bits vl)
    (fun j => .choose 5925 (.bits 8) (fun k => .choose 5926 (.bits 64) (access x v j k orig))))).run t = _
  rw [Bytes.readSized_run,hm,Prog.run_choose]
  simp only [i, r, ks] at hi
  rw [hi]
  change (Prog.choose 5925 (.bits 8) _).run i = _
  rw [Prog.run_choose,hd]
  change (Prog.choose 5926 (.bits 64) _).run j = _
  rw [Prog.run_choose,hf]
  change (access x mask init data orig off).run d = _
  rw [access,Mem.accSVEProgV2_run]
  simp only [active]
  refine go.trans ?_
  change (k (base x.rn v.regs, offset x.rm v.regs)).run v = _
  unfold k acc
  rw [regs,dr]
  rfl

end
end IsaWitness.Chip.GB10.Ld1bBrRegistry
