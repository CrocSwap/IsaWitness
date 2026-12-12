/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAccessProfile
public import IsaWitness.Chip.GB10.SveEodProfile
public import IsaWitness.Chip.GB10.SveExactPath
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Chip.GB10.SveAccessCompare
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
public import IsaWitness.Std.Forms.Sve.Length.Defs
public import IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Chip.GB10.ReleaseSystemOutcome
public import IsaWitness.Chip.GB10.SveProgAccess
public import IsaWitness.Chip.GB10.SveCntdOutcome
import all IsaWitness.Chip.GB10.SveCntdOutcome
public import IsaWitness.Chip.GB10.SveCntdRelease
public import IsaWitness.Std.Arch.Kit.SveAccess.Entry
public import IsaWitness.Chip.GB10.VectorDecodeOutcome
import all IsaWitness.Chip.GB10.MsrSystemTrapPhase
import all IsaWitness.Chip.GB10.ReleaseFpEntryOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.Model.Regime

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open SveAccess SveCount SimdAccess SimdLength Regime
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

open Forms.Sve

open BtiStep

theorem sve_check_profile (p : Prog) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {ex : exception} {t : State} (ran : (checkSVE p).run s = .error (.User ex) t)
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    t.regs = s.regs ∨ ∃ u : State, u.regs = s.regs ∧ p.run u = .error (.User ex) t := by
  rcases sve_compare p .done s matched with eq | eq
  · exact .inl (sve_access_profile s cfg phase encoding matched (eq.symm.trans ran) kind)
  · refine .inr ⟨_,?_,eq.symm.trans ran⟩
    rw [bumpsState_regs,bumpsState_regs]
    rfl

theorem sve_path_profile (k : Nat → Prog) (invalid bti : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {ex : exception} {t : State}
    (ran : (withVL fun vl => gate bti (EodCases.eodW bti
      (if invalid then undefinedBody else checkSVE (k vl)))).run s = .error (.User ex) t)
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    t.regs = s.regs ∨ (invalid = false ∧ ∃ u : State, u.regs = s.regs ∧ u.mem = s.mem ∧
      u.events = s.events ∧ u.tags = s.tags ∧ (k (lengthAt s.regs).toNat).run u = .error (.User ex) t) := by
  rcases sve_exact_path k invalid bti s matched with eq | ⟨hi,u,hr,hm,he,hg,eq⟩
  · left
    let v := bumpsState (lengthSites (streaming s.regs) s.regs) s
    have same : v.regs = s.regs := bumpsState_regs _ _
    have go := eq.symm.trans ran
    have cut : (gate bti (EodCases.eodW bti
        (if invalid then undefinedBody else checkSVE .done))).run v = .error (.User ex) t := by
      cases hs : streaming s.regs <;>
        simpa only [v,withVL,testRegs,Prog.run_test,hs,Bool.false_eq_true,ite_false,ite_true,
          lengthSetup_run,Prog.run_peek] using go
    have vp := Decode.cycleExecReady_sameRegs (t := v) same phase
    have ve : ThisInstrA64 v.regs := same.symm ▸ encoding
    have vm : MatchesChipFull gb10 v.regs := same.symm ▸ matched
    rcases sve_eod_profile (checkSVE .done) invalid bti v vp ve vm cut kind with hr | ⟨_,bad⟩
    · exact hr.trans same
    exact (sve_access_profile v (same.symm ▸ cfg) vp ve vm bad kind).trans same
  · exact .inr ⟨hi,u,hr,hm,he,hg,eq.symm.trans ran⟩

end IsaWitness.Chip.GB10
end
