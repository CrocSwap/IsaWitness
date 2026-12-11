/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCntdTerminal
public import IsaWitness.Std.Forms.Sve.CntdExecute
import all IsaWitness.Std.Kit.SveAccess.Modes
import all IsaWitness.Chip.GB10.FpEntryLiveness
import all IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SimdShiftRetry
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Forms.Sve.CntdBinding

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.SveAccess IsaWitness.Std.SveCount IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.Forms.Sve.Cntd
set_option autoImplicit false
set_option maxRecDepth 14500
set_option maxHeartbeats 3200000

theorem gb10_cntd_exec (x : Fields) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    execBody x s = (checkSVE (finish x.imm4 x.pattern x.rd)).run s := by
  have sve : featureAt s.regs .FEAT_SVE = true :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  have sme : featureAt s.regs .FEAT_SME = false :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  apply exec_eq_of_access x s cfg
  intro next
  have exactRun := originalAccess_run next s cfg sve
  simpa only [CheckSVEEnabled, HaveSVE, HaveSME, feature_run, sve, sme, bind, EStateM.bind,
    pure_apply, Bool.false_eq_true, Bool.false_and, ite_false, ite_true, checkSVE, streaming,
    testRegs, Prog.run_test] using exactRun

theorem gb10_cntd_dispatch {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (matched : MatchesChipFull gb10 s.regs) :
    (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x)
        {s with regs := Register.SEE.set form.seeIndex s.regs} := by
  rw [(binding x).dispatch real s.regs._PC.toNat s (BtiStep.ready_see form s ready)]
  let t : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
  have mt : MatchesChipFull gb10 t.regs := matched
  have sve : featureAt t.regs .FEAT_SVE = true :=
    featureAt_of_commonFeature (matchesChip_of_full mt) (by decide)
  have sme : featureAt t.regs .FEAT_SME = false :=
    featureAt_of_commonFeature (matchesChip_of_full mt) (by decide)
  change decode_CNTD_R_S__ 3#2 x.imm4 x.pattern x.rd t =
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x) t
  simp only [decode_CNTD_R_S__, HaveSVE, feature_run, sve, Bool.not_true,
    Bool.false_eq_true, ite_false, execBody, bind, EStateM.bind, pure_apply]

private theorem terminalAtPrefix (x : Fields) (s : State) (ready : UserReady form s)
    (off : Debug.Off s) (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    let t : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
    CntdTerminal (execBody x) t := by
  let t : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready form.seeIndex []
  have user : Debug.UserCtx t := by
    obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := Debug.UserCtx.of_ready ready
    exact ⟨el0, a64, no32, security, aa64el0, pmu⟩
  have quiet : CatchQuiet t := catchQuiet_of_off s s off ⟨rfl, rfl, rfl, rfl⟩
  have haltedS : haltedAt s.regs = false := haltedAt_of_off off
  have halted : haltedAt t.regs = false := haltedS
  have latch : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  exact CntdTerminal.transfer rfl (gb10_cntd_exec x t cfg matched)
    (cntd_execute_terminal x t cfg user halted quiet latch matched)

theorem gb10_cntd_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  have taken := gb10_takenBtiEdge_of_matches [] s ready off encoding matched
  exact noME_a64_bti_at (sites := []) x s ready off (gb10_cntd_dispatch x s ready matched)
    (terminalAtPrefix x s ready off encoding matched).1 ((takenBtiEdge_iff _).1 taken)

private theorem bindErrorAt {action : SailM Unit} {s t : State} {err : Sail.Error exception}
    (body : Unit → SailM Unit) (ran : action s = .error err t) :
    EStateM.bind action body s = .error err t := by
  simp only [EStateM.bind, ran]

theorem gb10_cntd_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let t := BtiStep.bumpsState [] {s with regs := Register.SEE.set form.seeIndex s.regs}
  have terminal := terminalAtPrefix x s ready step.off encoding matched
  have taken := gb10_takenBtiEdge_of_matches [] s ready step.off encoding matched
  have dispatch := gb10_cntd_dispatch (real := real) x s ready matched
  rcases decodeA64_bti_outcome_at (sites := []) x s ready dispatch with ⟨_, ran⟩ | ⟨bti, fault, ran⟩
  · have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) :=
      ran.symm ▸ terminal.1.2
    have route := (decodeExecute_eq_of_noSee (encode x) s step.off clean).trans ran
    intro _
    rw [route]
    exact terminal.2 step.btt
  · obtain ⟨e, u, entered, noRetry⟩ := (takenBtiEdge_iff t).1 taken bti fault
    have el0 : AtEL0 t := ⟨step.user.el0, step.btt⟩
    have kept := KAAuto.ArmFull.Functions.AArch64_BranchTargetException (pcBits t) t el0 step.user.aarch64
    rw [entered] at kept
    have raw : (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
        .error (.User e) u := ran.trans (bindErrorAt (fun _ => execBody x) entered)
    have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) := raw.symm ▸ noRetry
    have route := (decodeExecute_eq_of_noSee (encode x) s step.off clean).trans raw
    exact keepsBtt_of_a64EL0OK (route.symm ▸ kept)

end IsaWitness.Chip.GB10
end
