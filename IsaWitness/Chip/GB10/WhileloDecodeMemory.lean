/- SPDX-License-Identifier: Apache-2.0 -/
module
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

private theorem finish_memory (pd : Fin 16) (vl w r : Nat) (rn rm : BitVec 5) (s t : State)
    (ran : (finish pd vl w r rn rm).run s = .ok () t) : t.mem = s.mem := by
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
  have mem := (WhileloBits.write_low pd v {b with regs := Forms.AddSubImm.setNZCV nz b.regs} t ran).2.1
  exact mem.trans (frame ks a).1

theorem gb10_whilelo_decode_memory {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some whileloKey) (ready : Ready whilelo s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (_inv : ExecInvW [] s s) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .ok () z) :
    z.mem = s.mem := by
  obtain ⟨active,_⟩ := sve_selected_word q whilelo
    (List.mem_cons_self ..) sel ready
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  let t := {s with regs := Register.SEE.set whilelo.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := v2_see_config ready _
  have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have ph : CycleExecReady t := cycleExecReady_see s whilelo.seeIndex phase
  let bti := featureAt t.regs .FEAT_BTI
  have out := gb10_whilelo_execute_outcome x bti t cfg ph enc matched
  have route := ((binding x).dispatch real s.regs._PC.toNat s (decide_eq_true ready.seeLt)).trans
    (decode_eq x t bti cfg rfl)
  have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) := by
    rw [route]
    exact out.2.1
  rw [decodeExecute_eq_of_noSee (encode x) s ((cycleExecReady_iff s).1 phase).1.off clean,route] at ran
  let k := fun vl => finish (destination x) vl (width x) (rsize x) x.rn x.rm
  obtain ⟨u,_,mem,_,ok⟩ := length_finish_frame k bti t cfg ph enc matched ran
  exact (finish_memory _ _ _ _ _ _ u z ok).trans mem

end IsaWitness.Chip.GB10
end
