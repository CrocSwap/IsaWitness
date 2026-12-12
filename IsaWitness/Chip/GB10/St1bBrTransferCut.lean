/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrDecodeOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Chip.GB10.SveActiveBase
import IsaWitness.Chip.GB10.St1bBrGate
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

theorem St1bBrRegistry.active_transfer_cut (x : Fields) (vl : Nat) (s : State)
    (mask : BitVec (Sail.Int.toNatChecked (Int.ediv vl 8)))
    (read : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs = mask)
    (active : Mask.anyActive mask (width x) = true)
    (safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false) :
    ∃ (u : State) (seed : AccessDescriptor), u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧
      (finish x vl).run s =
        (store mask (zValue (zt x) vl s.regs) (width x) (lanes x vl)
          (address (base x.rn s.regs, offset x.rm s.regs))
          (Mem.accSVEV2 .MemOp_STORE false true true seed s.regs)).run u := by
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
  have first := St1bBrRegistry.bumps_mem ks t
  have second := St1bBrRegistry.bumps_mem (Mem.accVectorSites d.regs) (bumpState 769 d)
  obtain ⟨b,br,bm,be,go⟩ := sve_active_base x.rn (transfer x mask acc (orig,off) init) fetch a
    (by rw [ar,dr]; exact safe)
  let sites := lengthSites (streaming b.regs) b.regs
  let u := BtiStep.bumpsState sites b
  have last := St1bBrRegistry.bumps_mem sites b
  have bs := br.trans (ar.trans dr)
  have ur : u.regs = s.regs := (BtiStep.bumpsState_regs sites b).trans bs
  refine ⟨u,Mem.adDraw d,ur,last.1.trans (bm.trans (second.1.trans first.1)),
    last.2.trans (be.trans (second.2.trans first.2)),?_⟩
  have hm : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) t.regs = mask := read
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

  rw [active]
  refine go.trans ?_
  have desc : acc = Mem.accSVEV2 .MemOp_STORE false true true (Mem.adDraw d) s.regs :=
    congrArg (Mem.accSVEV2 .MemOp_STORE false true true (Mem.adDraw d)) dr
  simp only [fetch, Prog.run_peek, readSized_run, transfer, u, sites, bs, desc]

end IsaWitness.Chip.GB10
end
