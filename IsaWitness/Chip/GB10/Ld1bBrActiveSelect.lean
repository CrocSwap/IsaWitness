/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.Ld1bBrSPCut
public import IsaWitness.Chip.GB10.Ld1bBrSPCut
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Chip.GB10.Ld1bBrSPReady
public import IsaWitness.Chip.GB10.Ld1bBrSPGate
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
namespace IsaWitness.Chip.GB10.Ld1bBrSP
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
public section

theorem active_select (m : BitVec 16) (b : BitVec 64) (act : Mask.anyActive m 8 = true) :
    ∃ (u : State) (idle fetch : Prog), u.regs = (dispatched m b).regs ∧
      u.events = (start m b).events ∧ ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc query.word : SailM Unit) (start m b) =
          (selectBase 31#5 true idle fetch).run u := by
  obtain ⟨s,sr,sm,se,go⟩ := to_finish m b
  let t := bumpState 5923 s
  let ks := lengthSites (streaming t.regs) t.regs
  let r := BtiStep.bumpsState ks t
  let i := bumpState 5924 r
  let j := bumpState 5925 i
  let d := bumpState 5926 j
  let u := skipState (Mem.accVectorSites d.regs) (bumpState 769 d)
  have dr : d.regs = (dispatched m b).regs := (BtiStep.bumpsState_regs ks t).trans sr
  have ur : u.regs = d.regs := BtiStep.bumpsState_regs _ _
  have ms := bumps_choice_events ks t
  have mu := bumps_choice_events (Mem.accVectorSites d.regs) (bumpState 769 d)
  obtain ⟨orig,ho⟩ := undef_pure (.bits 64) trivial (nextLabel 5923 s) t
  obtain ⟨init,hi⟩ := undef_pure (.bits 128) trivial (nextLabel 5924 r) i
  obtain ⟨data,hd⟩ := undef_pure (.bits 8) trivial (nextLabel 5925 i) j
  obtain ⟨off,hf⟩ := undef_pure (.bits 64) trivial (nextLabel 5926 j) d
  let acc := Mem.accSVEV2 .MemOp_LOAD false true true (Mem.adDraw d) d.regs
  let transfer := Ld1bBr.transfer fields m init data acc
  let fetch := Prog.peek (Bytes.base fields.rn) fun ptr =>
    Prog.peek (offset fields.rm) fun v => transfer (ptr,v)
  refine ⟨u,transfer (orig,off),fetch,ur.trans dr,mu.2.trans (ms.2.trans se),?_⟩
  intro real _ pc
  rw [go real pc]
  have mask : pValue (pg fields) 16 t.regs = m := by
    change pValue (pg fields) 16 s.regs = m
    rw [sr,mask_value]
  unfold finish
  rw [Prog.run_choose,ho]
  change (readSized (pValue (pg fields) 16) (fun v => .choose 5924 (.bits 128)
    (fun j => .choose 5925 (.bits 8) (fun k => .choose 5926 (.bits 64) (access fields v j k orig))))).run t = _
  rw [Bytes.readSized_run,mask,Prog.run_choose]
  simp only [i, r, ks] at hi
  rw [hi]
  change (Prog.choose 5925 (.bits 8) _).run i = _
  rw [Prog.run_choose,hd]
  change (Prog.choose 5926 (.bits 64) _).run j = _
  rw [Prog.run_choose,hf]
  change (access fields m init data orig off).run d = _
  rw [access,Mem.accSVEProgV2_run]
  rw [act]
  rfl

theorem sp_bad (m : BitVec 16) (b : BitVec 64) : LdstKit.spBad (dispatched m b).regs = true :=
  (by decide +kernel : LdstKit.spBad (dispatched 0 0).regs = true)

end
end IsaWitness.Chip.GB10.Ld1bBrSP
