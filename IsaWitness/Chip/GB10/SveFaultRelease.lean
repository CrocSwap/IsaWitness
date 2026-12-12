/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveMemoryTerminal
import IsaWitness.Chip.GB10.ReleaseMemoryFaultOutcome
public import IsaWitness.Chip.GB10.SveMemoryRelease
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarMemoryExecuteBtt
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Kit.ReadyBtiStep
public import IsaWitness.Chip.GB10.SveLengthTerminal
public import IsaWitness.Chip.GB10.SveMemoryDecode
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarRegisterOffsetBtt
import all IsaWitness.Chip.GB10.BtiLiveness
public import IsaWitness.Chip.GB10.SveCntdTerminal
import all IsaWitness.Chip.GB10.SveCntdTerminal
public import IsaWitness.Chip.GB10.SveCntdAccess
public import IsaWitness.Chip.GB10.SveCntdTrap
import all IsaWitness.Chip.GB10.FpEntryLiveness
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SimdShiftRetry
import all IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.A64EL0
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Kit.GprResult

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.SveAccess IsaWitness.Std.SveCount IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

open Forms.Sve LdstKit

theorem sve_sp_bad_terminal (p : Prog) (s : State) (phase : CycleExecReady s)
    (matched : MatchesChipFull gb10 s.regs) (bad : spBad s.regs = true) :
    CntdTerminal (spCheckProg p).run s := by
  let t := skipState (regime0Sites (bumpState 1352 s).regs ++ [667]) (bumpState 1352 s)
  have same : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have actual : spBad t.regs = true := same.symm ▸ bad
  obtain ⟨z, ran, _⟩ := gb10_spAlignmentFault_outcome t
    (Decode.cycleExecReady_sameRegs same phase) (same.symm ▸ matched)
  have eq : (spCheckProg p).run s = .error (.User (.Error_ExceptionTaken ())) z := by
    unfold t at actual ran
    simp only [spCheckProg, Prog.run_bump, Prog.run_skip, Prog.run_test, actual, ite_true,
      Prog.run_call, Call.run, Exc.run, ran]
  refine terminalUser eq rfl ?_
  intro valid
  have kept := Btt.toKeeps (Btt.BttAuto.ArmFull.Functions.AArch64_SPAlignmentFault ()) t
    (same.symm ▸ valid)
  rw [ran] at kept
  rw [eq]
  exact kept

private theorem fault_terminal (k : Nat → Prog) (invalid : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (normal : invalid = false → ∀ t : State, t.regs = s.regs → CycleExecReady t →
      CntdTerminal (k (lengthAt s.regs).toNat).run t) :
    let bti := featureAt s.regs .FEAT_BTI
    CntdTerminal (withVL fun vl => gate bti (EodCases.eodW bti
      (if invalid then undefinedBody else checkSVE (k vl)))).run s := by
  have step := ((cycleExecReady_iff s).1 phase).1
  have user := step.user
  have halted := haltedAt_of_off step.off
  have quiet : CatchQuiet s := catchQuiet_of_off s s step.off ⟨rfl,rfl,rfl,rfl⟩
  have valid := step.btt
  intro bti
  let t := BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s
  have same : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have m : MatchesChipFull gb10 t.regs := same.symm ▸ matched
  have sve : featureAt t.regs .FEAT_SVE = true :=
    featureAt_of_commonFeature (matchesChip_of_full m) (by decide)
  have on : enabled t.regs = true := by simp [enabled, sve]
  have u := userCtx_congr user same
  have h : haltedAt t.regs = false := same.symm ▸ halted
  have q : CatchQuiet t := by unfold CatchQuiet at *; rwa [same]
  have enc : ThisInstrA64 t.regs := same.symm ▸ encoding
  have taken : TakenBtiEdge t := by
    apply (takenBtiEdge_iff t).2
    intro _ _
    obtain ⟨after, ran⟩ := gb10_branchTargetException_taken (pcBits t) t u h q enc m
    exact ⟨_, _, ran, rfl⟩
  have hb : featureAt t.regs .FEAT_BTI = bti := by rw [same]
  let vl := (lengthAt s.regs).toNat
  let p := if invalid then undefinedBody else checkSVE (k vl)
  have term : CntdTerminal p.run t := by
    dsimp only [p]
    cases hi : invalid
    · apply access_terminal (k vl) t (same.symm ▸ cfg) u h q enc m
      intro v regs
      have vs := regs.trans same
      exact normal hi v vs (Decode.cycleExecReady_sameRegs vs phase)
    · exact terminalUser (t := t) (err := .Error_Undefined ()) rfl rfl (fun h => h)
  have h0 : AtEL0 t := ⟨u.el0, same.symm ▸ valid⟩
  have eod : CntdTerminal (EodCases.eodW bti p).run t :=
    ⟨eodProgram_noME _ _ t hb taken (fun _ => term.1),
     (eodProgram_keepsBtt bti _ t hb taken h0 u.aarch64 (fun _ => ⟨term.2,term.1.2⟩)).1⟩
  apply CntdTerminal.transfer same _ eod
  have en : enabled s.regs = true := same ▸ on
  cases hs : streaming s.regs <;>
    simp only [p, vl, t, withVL, testRegs, gate, Prog.run_test, hs, Bool.false_eq_true,
      ite_false, ite_true, lengthSetup_run, Prog.run_peek, BtiStep.bumpsState_regs, en]

theorem gb10_sve_fault_release {real : Type} [SailReal real]
    {model : String} {key : RegistryV2.Key model} (d : RegistryV2.Descriptor key)
    (word : BitVec 32) (s : State) (ready : RegistryV2.Ready d s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {decoder : SailM Unit} {k : Nat → Prog} {invalid : Bool}
    (binding : IsaWitness.Std.Decode.Binding word d.seeIndex decoder)
    (decode : ∀ t : State, ∀ bti, MemStep.MemReady t →
      featureAt t.regs .FEAT_BTI = bti → decoder t =
        (withVL fun vl => gate bti (EodCases.eodW bti
          (if invalid then undefinedBody else checkSVE (k vl)))).run t)
    (normal : invalid = false → ∀ t : State, t.regs = Register.SEE.set d.seeIndex s.regs →
      CycleExecReady t → CntdTerminal (k (lengthAt s.regs).toNat).run t) :
    CntdTerminal (__DecodeExecute (real := real) .__A64 word) s := by
  let t := {s with regs := Register.SEE.set d.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := v2_see_config ready _
  have phaseT : CycleExecReady t := cycleExecReady_see s d.seeIndex phase
  have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have dispatch := binding.dispatch real s.regs._PC.toNat s (decide_eq_true ready.seeLt)
  have mem : MemStep.MemReady t :=
    ⟨cfg.el0,cfg.aarch64,cfg.noAArch32Above,cfg.aa64el0,ready.securityEncoding,
      cfg.implementationParameters⟩
  have term := fault_terminal k invalid t cfg phaseT enc matched normal
  have step := ((cycleExecReady_iff s).1 phase).1
  have eq := dispatch.trans (decode t _ mem rfl)
  have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat word : SailM Unit) s) := by
    rw [eq]
    exact term.1.2
  have route := (decodeExecute_eq_of_noSee word s step.off clean).trans eq
  refine ⟨outcomes_of_eq route term.1, ?_⟩
  intro _
  rw [route]
  exact term.2 step.btt

end IsaWitness.Chip.GB10
end
