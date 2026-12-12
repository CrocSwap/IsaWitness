/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Forms.Sve.Write.Store
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Chip.GB10.WhileloStageOneEffect
import all IsaWitness.Chip.GB10.SveExactPath
public import IsaWitness.Chip.GB10.WhileloWrite
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.AddSubImm.Core.Defs
import all IsaWitness.Std.Model.BtiStep
import IsaWitness.Std.Base.Draw
public import IsaWitness.Chip.GB10.CntbStageOnePc
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.AddSubImm.Core.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Chip.GB10.SveCntdOutcome
import all IsaWitness.Chip.GB10.ReleaseFpEntryOutcome
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.SveSeeProfile
public import IsaWitness.Chip.GB10.SvePathProfile
public import IsaWitness.Chip.GB10.SveEodProfile
public import IsaWitness.Chip.GB10.WhileloSelectedRelease
import IsaWitness.Std.Forms.Sve.Whilelo.Encode
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
public import IsaWitness.Chip.GB10.SveV2DecodeOutcome
public import IsaWitness.Chip.GB10.WhileloExecuteOutcome
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Forms.Sve.Whilelo.Binding
import IsaWitness.Std.Forms.Sve.Whilelo.Decode
import all IsaWitness.Chip.GB10.ReleaseSystemOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Base.Run.Defs

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Whilelo IsaWitness.Std.SveAccess IsaWitness.Std.SimdAccess
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

open Cycle Cycle.Proof SimdLength

open Forms.Sve
private theorem write_value {n : Nat} (pd : Fin 16) (v : BitVec n) (s : State) :
    let a := BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s
    ∃ (t : State) (zero : Bool), (Write.writeP pd v).run s = .ok () t ∧
      Undef.bool.run (nextLabel 514 a) (bumpState 514 a) = .ok zero (bumpState 514 a) ∧
      t.regs = Write.updateP pd (Write.predicateValue (s.regs._P.get pd) v zero) s.regs := by
  let a := BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s
  have first : (Write.writeP pd v).run s = (Write.storeP pd v).run a := by
    cases hs : streaming s.regs <;>
      simp only [Write.writeP,testRegs,Prog.run_test,hs,ite_true,Bool.false_eq_true,ite_false,
        lengthSetup_run,a]
  rw [first, Write.storeP, Prog.run_choose]
  obtain ⟨z,hz⟩ := undef_pure .bool trivial (nextLabel 514 a) (bumpState 514 a)
  rw [hz]
  have ar : a.regs = s.regs := BtiStep.bumpsState_regs _ _
  refine ⟨_,z,rfl,hz,?_⟩
  rw [← ar]
  rfl


theorem whilelo_finish_value (pd : Fin 16) (vl w r : Nat) (rn rm : BitVec 5) (s t : State)
    (ran : (finish pd vl w r rn rm).run s = .ok () t) :
    let n := Sail.Int.toNatChecked (Int.ediv vl 8)
    let lanes := Sail.Int.toNatChecked (Int.ediv vl w)
    let size := Sail.Int.toNatChecked (Int.ediv w 8)
    let a := bumpState 5232 s
    let b := skipState (List.replicate lanes 5233) a
    ∃ (init : BitVec n) (zero : Bool),
      let v := generate lanes size (operand r rn s.regs) (operand r rm s.regs) init
      let nz := flags (Sail.BitVec.castWidth (Ones (n := n))) v w
      let d := {b with regs := Forms.AddSubImm.setNZCV nz b.regs}
      let c := BtiStep.bumpsState (lengthSites (streaming d.regs) d.regs) d
      (Undef.bits n).run (nextLabel 5232 s) a = .ok init a ∧
      Undef.bool.run (nextLabel 514 c) (bumpState 514 c) = .ok zero (bumpState 514 c) ∧
      t.regs = Write.updateP pd (Write.predicateValue (s.regs._P.get pd) v zero)
        (Forms.AddSubImm.setNZCV nz s.regs) := by
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  let lanes := Sail.Int.toNatChecked (Int.ediv vl w)
  let size := Sail.Int.toNatChecked (Int.ediv w 8)
  let a := bumpState 5232 s
  let ks := List.replicate lanes 5233
  let b := skipState ks a
  obtain ⟨init,hi⟩ := undef_pure (.bits n) trivial (nextLabel 5232 s) a
  let v := generate lanes size (operand r rn s.regs) (operand r rm s.regs) init
  rw [finish,Prog.run_peek,Prog.run_peek,Prog.run_choose,hi] at ran
  change (Prog.skip (fun _ => ks) (commit pd w v)).run a = .ok () t at ran
  rw [Prog.run_skip,commit,Prog.run_setRegs] at ran
  let nz := flags (Sail.BitVec.castWidth (Ones (n := n))) v w
  obtain ⟨u,zero,ok,hz,post⟩ := write_value pd v {b with regs := Forms.AddSubImm.setNZCV nz b.regs}
  cases ran.symm.trans ok
  refine ⟨init,zero,hi,hz,?_⟩
  have br : b.regs = s.regs := BtiStep.bumpsState_regs ks a
  change t.regs = Write.updateP pd (Write.predicateValue (s.regs._P.get pd) v zero)
    (Forms.AddSubImm.setNZCV nz s.regs)
  change t.regs = Write.updateP pd (Write.predicateValue (b.regs._P.get pd) v zero)
    (Forms.AddSubImm.setNZCV nz b.regs) at post
  rw [br] at post
  exact post

end IsaWitness.Chip.GB10
end
