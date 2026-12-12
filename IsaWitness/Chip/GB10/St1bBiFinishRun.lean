/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiDecodeOutcome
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
namespace IsaWitness.Chip.GB10.St1bBiRegistry
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
public section

theorem finish_run (vl : Nat) (x : Fields) (s : State)
    (mask : BitVec (Sail.Int.toNatChecked (Int.ediv vl 8))) (read : pValue (pg x) _ s.regs = mask) :
    ∃ (u : State) (acc : AccessDescriptor) (b : BitVec 64) (init : BitVec vl),
      u.regs = s.regs ∧ (finish x vl).run s =
        (selectBase x.rn (Mask.anyActive mask (width x)) (transfer x mask acc b init)
          (.peek (base x.rn) fun ptr => readSized (zValue (zt x) vl) (transfer x mask acc ptr))).run u := by
  let t := bumpState 6698 s
  let ks := lengthSites (streaming t.regs) t.regs
  let r := BtiStep.bumpsState ks t
  let d := bumpState 6699 r
  let u := skipState (Mem.accVectorSites d.regs) (bumpState 769 d)
  have dr : d.regs = s.regs := BtiStep.bumpsState_regs ks t
  have ur : u.regs = d.regs := BtiStep.bumpsState_regs _ _
  obtain ⟨orig,ho⟩ := undef_pure (.bits 64) trivial (nextLabel 6698 s) t
  obtain ⟨init,hi⟩ := undef_pure (.bits vl) trivial (nextLabel 6699 r) d
  let acc := Mem.accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) (Mem.adDraw d) d.regs
  refine ⟨u,acc,orig,init,ur.trans dr,?_⟩
  have hm : pValue (pg x) _ t.regs = mask := read
  unfold finish
  rw [Prog.run_choose,ho]
  change (readSized (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8))) (fun v => .choose 6699 (.bits vl)
    (fun j => access x v j orig))).run t = _
  rw [Bytes.readSized_run,hm,Prog.run_choose]
  simp only [d, r, ks] at hi
  rw [hi]
  change (access x mask init orig).run d = _
  rw [access,Mem.accSVEProgV2_run]

end
end IsaWitness.Chip.GB10.St1bBiRegistry
