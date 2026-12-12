/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveV2Release
public import IsaWitness.Chip.GB10.CntbFinishOutcome
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Forms.Sve.Cntb.Binding
import IsaWitness.Std.Forms.Sve.Cntb.Decode
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Forms.Sve.Cntb.Defs
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.Kit.ReadyBtiStep

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Cntb IsaWitness.Std.SveAccess IsaWitness.Std.SimdAccess
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

theorem gb10_cntb_terminal {real : Type} [SailReal real] (x : Fields) (s : State)
    (r : Ready cntb s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    CntdTerminal (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine gb10_v2_sve_release (encode x) _ s r off encoding matched ?_ (cntb_finish_terminal x)
  let t := {s with regs := Register.SEE.set cntb.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := by
    refine ⟨r.el0,r.aarch64,r.aa64el0,r.noAArch32Above,?_⟩
    have impl := r.implementationParameters
    unfold ImplementationParametersWellFormed at impl ⊢
    exact impl
  have mt : MatchesChipFull gb10 t.regs := matched
  have sve : featureAt t.regs .FEAT_SVE = true :=
    featureAt_of_commonFeature (matchesChip_of_full mt) (by decide)
  have on : available t.regs = true := by simp [available,sve]
  rw [(binding x).dispatch real s.regs._PC.toNat s (decide_eq_true r.seeLt)]
  refine (decode_eq x t _ cfg rfl).trans ?_
  simp only [body,testRegs,Prog.run_test,on,ite_true]
  rfl

theorem gb10_cntb_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (r : Ready cntb s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  (gb10_cntb_terminal (real := real) x s r off encoding matched).1.1

theorem gb10_cntb_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (r : Ready cntb s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  (gb10_cntb_terminal (real := real) x s r off encoding matched).2

end IsaWitness.Chip.GB10
end
