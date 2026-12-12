/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveV2DecodeOutcome
public import IsaWitness.Chip.GB10.CntbExecuteOutcome
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Forms.Sve.Cntb.Binding
import IsaWitness.Std.Forms.Sve.Cntb.Decode
import all IsaWitness.Chip.GB10.ReleaseSystemOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Forms.Sve.Cntb.Defs
import all IsaWitness.Std.Base.Run.Defs

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Cntb IsaWitness.Std.SveAccess IsaWitness.Std.SimdAccess
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

theorem gb10_cntb_body_outcome (x : Fields) (bti : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (body bti x).run s := by
  have sve : featureAt s.regs .FEAT_SVE = true :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  have on : available s.regs = true := by simp [available,sve]
  refine decoderOutcome_of_eq (q := (EodCases.eodW bti
    (checkSVE (finish x.imm4 x.pattern x.rd))).run) (t := s) ?_ ?_
  · simp only [body,testRegs,Prog.run_test,on,ite_true]
  exact gb10_eodProgram_outcome _ _ s phase encoding matched fun _ =>
    gb10_cntb_execute_outcome x s cfg phase encoding matched

theorem gb10_cntb_outcome {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : Ready cntb s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let t := {s with regs := Register.SEE.set cntb.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := v2_see_config ready _
  have latch : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have out := gb10_cntb_body_outcome x (featureAt t.regs .FEAT_BTI) t cfg
    (cycleExecReady_see s cntb.seeIndex phase) latch matched
  apply gb10_v2_decode_outcome _ s phase _ out
  rw [(binding x).dispatch real s.regs._PC.toNat s (decide_eq_true ready.seeLt)]
  exact decode_eq x t _ cfg rfl

end IsaWitness.Chip.GB10
end
