/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.SveStageOneCycle
public import IsaWitness.Chip.GB10.SveRetiredUser
public import IsaWitness.Chip.GB10.SveStageOneRetires
public import IsaWitness.Chip.GB10.SveTopRelease
public import IsaWitness.Chip.GB10.SveStageOneUser
public import IsaWitness.Chip.GB10.SvePollReceipt
import all IsaWitness.Chip.GB10.SveRetireOrTaken
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogueLevel
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

private theorem same_decode {s sF sX sF' sX' : State} {drawn drawn' : __InstrEnc × BitVec 32} {w w' : BitVec 32}
    (h : ReachExec s sF sX drawn w) (h' : ReachExec s sF' sX' drawn' w') : sX = sX' := by
  obtain ⟨s4, ⟨req, s0, s1, s2, s3, h0, h1, h2, h3, h4⟩, hF, mid⟩ := h
  obtain ⟨s4', ⟨req', s0', s1', s2', s3', h0', h1', h2', h3', h4'⟩, hF', mid'⟩ := h'
  rw [h0] at h0'; cases h0'
  rw [h1] at h1'; cases h1'
  rw [h2] at h2'; cases h2'
  rw [h3] at h3'; cases h3'
  rw [h4] at h4'; cases h4'
  rw [hF] at hF'; cases hF'
  rw [mid] at mid'
  exact (EStateM.Result.ok.inj mid').2

/-- At each stage-one site, retirement and exception entry are disjoint.
The final privilege level distinguishes them on the same top-level run. -/
theorem gb10_sve_stage_one_iff {real : Type} [SailReal real]
    {base : Nat} {k : Key model} {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (h : (s.regs._PC.toNat - base,w,k) ∈
      [(0xa1b8c,0x0420e3e6#32,cntbKey),
       (0xa1b98,0x25221fe0#32,whileloKey),
       (0xa1b9c,0x25221cc1#32,whileloKey),
       (0xa1ba0,0xa400a020#32,ld1bBiKey),
       (0xa1ba4,0xa401a421#32,ld1bBiKey),
       (0xa1ba8,0xe400e000#32,st1bBiKey),
       (0xa1bac,0xe401e401#32,st1bBiKey),
       (0xa1c8c,0x0420e3e6#32,cntbKey),
       (0xa1c98,0x25221fe0#32,whileloKey),
       (0xa1c9c,0x25221cc1#32,whileloKey),
       (0xa1ca0,0xa400a020#32,ld1bBiKey),
       (0xa1ca4,0xa401a421#32,ld1bBiKey),
       (0xa1ca8,0xe400e000#32,st1bBiKey),
       (0xa1cac,0xe401e401#32,st1bBiKey)])
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    let retired := (cycleA64Word s = some w ∧ ∃ drawn sF sX, ReachExec s sF sX drawn w ∧
      (∃ e, lookup inventory k = some e ∧ WordResult e w sX) ∧
      ∃ t u, (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final)
    let exceptional :=
      (∃ req, cycleDraws s = .ok req s ∧
        TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) final) ∨
      (cycleA64Word s = some w ∧ ∃ drawn sF sX, ReachExec s sF sX drawn w ∧
        (∃ e, lookup inventory k = some e ∧ WordResult e w sX) ∧
        ∃ ex t, (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) t ∧
          ((IsExceptionTaken ex = true ∧ userEnd t = .ok () final) ∨
           (ex = .Error_Undefined () ∧ execHandler drawn.1 drawn.2 ex t =
             .error (.User (.Error_ExceptionTaken ())) final)))
    (final.regs.PSTATE.EL = EL0 ↔ retired) ∧
      (final.regs.PSTATE.EL ≠ EL0 ↔ exceptional) ∧ ¬ (retired ∧ exceptional) := by
  intro retired exceptional
  have forward : final.regs.PSTATE.EL = EL0 → retired := gb10_sve_stage_one_retires H matched aligned view h ok
  have back : retired → final.regs.PSTATE.EL = EL0 := by
    rintro ⟨_,drawn,sF,sX,reach,_,t,u,dec,pmu,done⟩
    obtain ⟨q,eq,_⟩ := SveLibc.selected_at h
    have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
    obtain ⟨_,out,_⟩ := gb10_sve_fetch_release (real := real) H reach mem q eq matched
    exact sve_retired_user out dec pmu done
  have apart : ¬ (retired ∧ exceptional) := by
    rintro ⟨⟨_,drawn,sF,sX,reach,_,t,u,dec,_⟩,exc⟩
    rcases exc with ⟨req,draw,poll⟩ | ⟨_,_,_,_,other,_,ex,z,bad,_⟩
    · obtain ⟨_,⟨_,_,_,_,_,start,quiet,_⟩,_⟩ := reach
      rw [draw] at start
      cases start
      rw [poll] at quiet
      cases quiet
    · rw [← same_decode reach other,dec] at bad
      cases bad
  refine ⟨⟨forward,back⟩,⟨?_,fun exc user => apart ⟨forward user,exc⟩⟩,apart⟩
  intro above
  obtain ⟨z,actual,paths⟩ := gb10_sve_stage_one_cycle (real := real) H matched aligned view h
  rw [ok] at actual
  cases actual
  rcases paths with poll | ⟨obs,drawn,sF,sX,reach,result,outcome⟩
  · exact .inl poll
  rcases outcome with normal | exc
  · exact False.elim (above (back ⟨obs,drawn,sF,sX,reach,result,normal⟩))
  exact .inr ⟨obs,drawn,sF,sX,reach,result,exc⟩

end IsaWitness.Chip.GB10
end
