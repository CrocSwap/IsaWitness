/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFinishFrame
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Chip.GB10.SveAccessProfile
public import IsaWitness.Chip.GB10.SveProgAccess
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
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
public import IsaWitness.Chip.GB10.SveAccessProfile
public import IsaWitness.Chip.GB10.SveEodProfile
public import IsaWitness.Chip.GB10.SveExactPath
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Chip.GB10.SveAccessCompare
public import IsaWitness.Std.Forms.Sve.Length.Defs
public import IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Chip.GB10.ReleaseSystemOutcome
public import IsaWitness.Chip.GB10.SveCntdOutcome
import all IsaWitness.Chip.GB10.SveCntdOutcome
public import IsaWitness.Chip.GB10.SveCntdRelease
public import IsaWitness.Std.Arch.Kit.SveAccess.Entry
public import IsaWitness.Chip.GB10.VectorDecodeOutcome
import all IsaWitness.Chip.GB10.MsrSystemTrapPhase
import all IsaWitness.Chip.GB10.ReleaseFpEntryOutcome
public import IsaWitness.Chip.GB10.SvePathProfile
public import IsaWitness.Chip.GB10.SveSeeProfile
public import IsaWitness.Chip.GB10.SveMemoryTerminal
public import IsaWitness.Chip.GB10.SveMemoryOutcome
public import IsaWitness.Std.Kit.Memory.Defs.MemStep
import all IsaWitness.Std.Base.Readiness
public import IsaWitness.Chip.GB10.SveV2DecodeOutcome
public import IsaWitness.Std.Base.Decode.Binding.Defs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.SveAccess IsaWitness.Std.SveCount IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 460000

open Forms.Sve LdstKit


open BtiStep Forms.Sve
private theorem bump_mem (ks : List Nat) (s : State) : (bumpsState ks s).mem = s.mem := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

private theorem gate_ok (p : Prog) (invalid bti : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {z : State} (ran : (gate bti (EodCases.eodW bti
        (if invalid then undefinedBody else checkSVE p))).run s = .ok () z) :
    invalid = false ∧ ∃ u : State, u.regs = s.regs ∧ u.mem = s.mem ∧ p.run u = .ok () z := by
  cases invalid
  · obtain ⟨u,r,m,_,ok⟩ := sve_finish_frame p bti s cfg phase encoding matched ran
    exact ⟨rfl,u,r,m,ok⟩
  · have sve : featureAt s.regs .FEAT_SVE = true :=
      featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
    have on : enabled s.regs = true := by simp [enabled, sve]
    simp only [gate, testRegs, Prog.run_test, on, ite_true] at ran
    cases bti
    · cases ran
    cases fault : btiFault s
    · simp only [EodCases.eodW, ite_true, Prog.run_test, fault, Bool.false_eq_true, ite_false,
        undefinedBody, Prog.run_raise] at ran
      cases ran
    · have step := ((cycleExecReady_iff s).1 phase).1
      have quiet : CatchQuiet s := catchQuiet_of_off s s step.off ⟨rfl,rfl,rfl,rfl⟩
      obtain ⟨after,taken⟩ := gb10_branchTargetException_taken (pcBits s) s step.user
        (haltedAt_of_off step.off) quiet encoding matched
      simp only [EodCases.eodW, ite_true, Prog.run_test, fault, EodCases.bteCall, Prog.run_call,
        Call.run, Exc.run, taken] at ran
      cases ran

private theorem path_ok (k : Nat → Prog) (invalid bti : Bool) (t : State)
    (cfg : ReadyBtiStep.ExecutionConfig t.regs) (phaseT : CycleExecReady t)
    (enc : ThisInstrA64 t.regs) (matched : MatchesChipFull gb10 t.regs)
    {z : State} (ran : (withVL fun vl => gate bti (EodCases.eodW bti
      (if invalid then undefinedBody else checkSVE (k vl)))).run t = .ok () z) :
    invalid = false ∧ ∃ u : State, u.regs = t.regs ∧ u.mem = t.mem ∧ CycleExecReady u ∧
      (k (lengthAt t.regs).toNat).run u = .ok () z := by
  let ks := lengthSites (streaming t.regs) t.regs
  let v := bumpsState ks t
  have same : v.regs = t.regs := bumpsState_regs _ _
  have cut : (gate bti (EodCases.eodW bti
      (if invalid then undefinedBody else checkSVE (k (lengthAt t.regs).toNat)))).run v = .ok () z := by
    cases hs : streaming t.regs <;>
      simpa only [v,ks,BtiStep.bumpsState_regs,withVL,testRegs,Prog.run_test,hs,Bool.false_eq_true,ite_false,ite_true,
        lengthSetup_run,Prog.run_peek] using ran
  obtain ⟨good,u,hr,hm,ok⟩ := gate_ok _ invalid bti v (same.symm ▸ cfg)
    (Decode.cycleExecReady_sameRegs same phaseT) (same.symm ▸ enc) (same.symm ▸ matched) cut
  exact ⟨good,u,hr.trans same,hm.trans (bump_mem ks t),
    Decode.cycleExecReady_sameRegs (hr.trans same) phaseT,ok⟩

theorem sve_memory_finish_ok {real : Type} [SailReal real]
    {model : String} {key : RegistryV2.Key model} (d : RegistryV2.Descriptor key)
    (word : BitVec 32) (s : State) (ready : RegistryV2.Ready d s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {decoder : SailM Unit} {k : Nat → Prog} {invalid : Bool}
    (binding : IsaWitness.Std.Decode.Binding word d.seeIndex decoder)
    (decode : ∀ t : State, ∀ bti, MemStep.MemReady t →
      featureAt t.regs .FEAT_BTI = bti → decoder t =
        (withVL fun vl => gate bti (EodCases.eodW bti
          (if invalid then undefinedBody else checkSVE (k vl)))).run t)
    (_ram : Cycle.DataMemoryBacked s) (_mem : Mem.Store.MemPremises s)
    (_inv : Cycle.Proof.ExecInvW [] s s)
    (normal : invalid = false → ∀ u : State, u.regs = Register.SEE.set d.seeIndex s.regs →
      u.mem = s.mem → CycleExecReady u → ∀ e z,
      (k (lengthAt s.regs).toNat).run u = .error (.User e) z → IsExceptionTaken e = true)
    (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 word : SailM Unit) s = .ok () z) :
    invalid = false ∧ ∃ u : State, u.regs = Register.SEE.set d.seeIndex s.regs ∧ u.mem = s.mem ∧
      CycleExecReady u ∧ (k (lengthAt s.regs).toNat).run u = .ok () z := by
  let t := {s with regs := Register.SEE.set d.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := v2_see_config ready _
  have phaseT : CycleExecReady t := cycleExecReady_see s d.seeIndex phase
  have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have dispatch := binding.dispatch real s.regs._PC.toNat s (decide_eq_true ready.seeLt)
  have mem : MemStep.MemReady t :=
    ⟨cfg.el0,cfg.aarch64,cfg.noAArch32Above,cfg.aa64el0,ready.securityEncoding,
      cfg.implementationParameters⟩
  let bti := featureAt t.regs .FEAT_BTI
  have eq := dispatch.trans (decode t bti mem rfl)
  have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat word : SailM Unit) s) := by
    rw [eq]
    rcases sve_exact_path k invalid bti t matched with cut | ⟨valid,u,regs,hm,_,_,cut⟩
    · dsimp only at cut
      rw [cut]
      exact (sve_memory_terminal (fun _ => .done) invalid t cfg phaseT enc matched
        (fun _ y _ h => ⟨y,rfl,h⟩)).1.2
    · dsimp only at cut
      rw [cut]
      cases h : (k (lengthAt t.regs).toNat).run u with
      | ok => trivial
      | error e y =>
        cases e with
        | User err =>
          have taken := normal valid u regs hm (Decode.cycleExecReady_sameRegs regs phaseT) err y h
          cases err <;> first | rfl | contradiction
        | _ => trivial
  have step := ((cycleExecReady_iff s).1 phase).1
  have route := (decodeExecute_eq_of_noSee word s step.off clean).trans eq
  rw [route] at ran
  exact path_ok k invalid bti t cfg phaseT enc matched ran

end IsaWitness.Chip.GB10
end
