/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.SveSeeProfile
public import IsaWitness.Chip.GB10.SvePathProfile
public import IsaWitness.Chip.GB10.SveEodProfile
public import IsaWitness.Chip.GB10.DupSelectedRelease
import IsaWitness.Std.Forms.Sve.Dup.Encode
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
public import IsaWitness.Chip.GB10.SveV2DecodeOutcome
public import IsaWitness.Chip.GB10.DupExecuteOutcome
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Forms.Sve.Dup.Binding
import IsaWitness.Std.Forms.Sve.Dup.Decode
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Forms.Sve.Dup.Body
import all IsaWitness.Std.Base.Run.Defs

import all IsaWitness.Chip.GB10.WhileloStageOnePc
public import IsaWitness.Std.Forms.Sve.Dup.Body
public import IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Base.Draw
import all IsaWitness.Std.Kit.SimdReg
public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Dup IsaWitness.Std.SveAccess IsaWitness.Std.SimdAccess
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

open Cycle Cycle.Proof SimdLength

private theorem write_value {n : Nat} (d : Fin 32) (v : BitVec n) (s : State) :
    ∃ t b, (Forms.Sve.Write.writeZ d v).run s = .ok () t ∧
      t.regs = SimdReg.updateZ d (SimdReg.updatedZValue (s.regs._Z[d.val]'d.isLt) v n b) s.regs := by
  have store (q : State) (hr : q.regs = s.regs) :
      ∃ t b, (SimdReg.store d (fun _ => v) n).run q = .ok () t ∧
        t.regs = SimdReg.updateZ d (SimdReg.updatedZValue (s.regs._Z[d.val]'d.isLt) v n b) s.regs := by
    obtain ⟨z,took⟩ := undef_pure .bool trivial (nextLabel 514 q) (bumpState 514 q)
    simp only [SimdReg.store, SimdReg.storeWith, Prog.run_choose, took]
    rw [← hr]
    exact ⟨_,z,rfl,rfl⟩
  simp only [Forms.Sve.Write.writeZ, testRegs, Prog.run_test]
  split <;> rw [lengthSetup_run] <;> exact store _ (BtiStep.bumpsState_regs _ _)

private theorem finish_value (d : Fin 32) (vl w : Nat) (rn : BitVec 5) (s : State) :
    ∃ (t : State) (init : BitVec vl) (b : Bool), (finish d vl w rn).run s = .ok () t ∧
      t.regs = SimdReg.updateZ d (SimdReg.updatedZValue (s.regs._Z[d.val]'d.isLt)
        (Forms.Sve.Fill.fill (Sail.Int.toNatChecked (Int.ediv vl w))
          (fun _ => element w (operand rn s.regs)) init) vl b) s.regs := by
  obtain ⟨init,took⟩ := undef_pure (.bits vl) trivial (nextLabel 5407 (bumpState 5406 s))
    (bumpState 5407 (bumpState 5406 s))
  simp only [finish, Prog.run_bump, Prog.run_peek, Prog.run_choose, took]
  obtain ⟨t,b,h,r⟩ := write_value d
    (Forms.Sve.Fill.fill (Sail.Int.toNatChecked (Int.ediv vl w))
      (fun _ => element w (operand rn s.regs)) init) (bumpState 5407 (bumpState 5406 s))
  exact ⟨t,init,b,h,r⟩

private theorem updated (d : Fin 32) (v : BitVec 2048) (r : Regs) :
    (SimdReg.updateZ d v r)._Z[d.val]'d.isLt = v := by simp [SimdReg.updateZ]

theorem gb10_dup_pattern_value {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some dupKey) (ready : Ready dup s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (_inv : ExecInvW [] s s) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .ok () z) :
    ∃ x : Fields, encode x = q.word ∧
      let vl := (lengthAt s.regs).toNat
      ∃ (init : BitVec vl) (b : Bool), (z.regs._Z[(destination x).val]'(destination x).isLt) =
        SimdReg.updatedZValue (s.regs._Z[(destination x).val]'(destination x).isLt)
          (Forms.Sve.Fill.fill (Sail.Int.toNatChecked (Int.ediv vl (width x)))
            (fun _ => element (width x) (operand x.rn s.regs)) init) vl b := by
  obtain ⟨active,_⟩ := sve_selected_word q dup
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) sel ready
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  let t := {s with regs := Register.SEE.set dup.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := v2_see_config ready _
  have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have ph : CycleExecReady t := cycleExecReady_see s dup.seeIndex phase
  let bti := featureAt t.regs .FEAT_BTI
  have out := gb10_dup_execute_outcome x bti t cfg ph enc matched
  have route := ((binding x).dispatch real s.regs._PC.toNat s (decide_eq_true ready.seeLt)).trans
    (decode_eq x t bti cfg rfl)
  have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) := by
    rw [route]
    exact out.2.1
  rw [decodeExecute_eq_of_noSee (encode x) s ((cycleExecReady_iff s).1 phase).1.off clean,route] at ran
  let k := fun vl => finish (destination x) vl (width x) x.rn
  obtain ⟨u,regs,ok⟩ := sve_length_finish_ok k bti t cfg ph enc matched ran
  obtain ⟨a,init,b,eqRun,eqRegs⟩ := finish_value (destination x) (lengthAt t.regs).toNat
    (width x) x.rn u
  have eqA : z = a := (EStateM.Result.ok.inj (ok.symm.trans eqRun)).2
  refine ⟨x,eq,init,b,?_⟩
  rw [eqA,eqRegs,regs,updated]
  rfl

end IsaWitness.Chip.GB10
end
