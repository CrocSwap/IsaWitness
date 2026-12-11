/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Chip.GB10.TranslateScope
public import IsaWitness.Std.Arch.Exception.Internal.Stmts
public import IsaWitness.Std.UserView.Fetch.Internal.Fetch

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Exception IsaWitness.Std.Translate IsaWitness.Std.UserView

namespace IsaWitness.Chip.GB10
open TranslateScope
set_option autoImplicit false
set_option maxRecDepth 20000

/-- Each decoder form has a GB10 user-ready state with a valid SEE latch.
This supplies the common form context, independently of the form's case atoms. -/
public theorem gb10_all_forms_userReady (f : Form) : ∃ s, UserReady f s ∧ VheWitnessShape s := by
  refine gb10_vhe_userReady f (f.seeFloor.getD (-1)) ?_ ?_
  · cases f <;> decide
  · intro k h
    simp [h]

private theorem featureQueryNotFalse {s : State} {f : Feature}
    (m : MatchesChipFull gb10 s.regs) (known : gb10.commonFeature f = some true) :
    ¬ Query (IsFeatureImplemented f) s false := by
  have enabled := featureAt_of_commonFeature (matchesChip_of_full m) known
  intro h
  unfold Query at h
  rw [isFeatureImplemented_run, enabled] at h
  cases h

/-- The legacy entry context requires either IESB or DoubleFault to be absent.
Both features are implemented by every core in the GB10 profile. -/
public theorem gb10_no_legacy_entry {s : State} (matchGB10 : MatchesChipFull gb10 s.regs)
    (el : BitVec 2) : ¬ EntryCtx el s := by
  intro ctx
  rcases ctx.noIesb with noIesb | ⟨_, _, _, noDoubleFault⟩
  · exact featureQueryNotFalse (f := .FEAT_IESB) matchGB10 (by decide) noIesb
  · exact featureQueryNotFalse (f := .FEAT_DoubleFault) matchGB10 (by decide) noDoubleFault

/-- The legacy return context uses the same feature exclusions as legacy entry. -/
public theorem gb10_no_legacy_eret {s : State} (matchGB10 : MatchesChipFull gb10 s.regs)
    (spsr : BitVec 64) : ¬ EretCtx spsr s := by
  intro ctx
  rcases ctx.noIesb with noIesb | ⟨_, _, _, noDoubleFault⟩
  · exact featureQueryNotFalse (f := .FEAT_IESB) matchGB10 (by decide) noIesb
  · exact featureQueryNotFalse (f := .FEAT_DoubleFault) matchGB10 (by decide) noDoubleFault

noncomputable section

private theorem fetchAcc_available : (ifetchAcc mappedState).isSome = true := by decide +kernel

private def fetchAcc : AccessDescriptor := (ifetchAcc mappedState).get fetchAcc_available

private theorem fetchAcc_reads :
    (translate mappedCfg (memOf mappedState) (accessOf fetchAcc true) 0#64).reads = [0, 0x1000] := by
  rw [memOf_mapped]
  decide +kernel

/-- The existing mapped GB10 VHE state supplies the full Sail instruction-fetch scope. -/
public theorem gb10_fetch_scope : FetchScope mappedState where
  ready := ⟨rfl, rfl, rfl, rfl, rfl⟩
  softwareStepOff := rfl
  scope := by
    refine ⟨fetchAcc, mappedCfg, (Option.some_get fetchAcc_available).symm, ?_⟩
    have data := gb10_inScope_mapped
    change InScope mappedState 0#64 fetchAcc mappedCfg
    refine {
      cfg := data.cfg
      el0 := rfl
      nonsecure := rfl
      kind := Or.inr (Or.inl rfl)
      plain := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      s1on := by decide +kernel
      execEL0 := data.execEL0
      aarch64 := data.aarch64
      aa64el0 := data.aa64el0
      noA32 := data.noA32
      curSS := data.curSS
      noSPE := data.noSPE
      debugQuiet := data.debugQuiet
      descMem := ?_ }
    intro a ha i hi
    rw [fetchAcc_reads, ← mapped_reads] at ha
    exact data.descMem a ha i hi

end
end IsaWitness.Chip.GB10

