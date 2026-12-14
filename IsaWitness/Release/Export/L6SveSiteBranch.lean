/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.V.Exception
public import IsaWitness.Release.Export.L6SveAbortExit
public import IsaWitness.Release.Export.L6SveSelectedSafe
import IsaWitness.ModelIface.Arch.Export.SveV1.EntryBranch
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S4

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1000000
attribute [local instance] stepSupplier

private theorem byteBranch {s z : State} {vl : Nat}
    (phase : CycleExecReady s) (frame : ExecFrame s.regs)
    (fault : (∃ x, Ld1bBi.AbortTrace x vl s z) ∨ (∃ x, St1bBi.St1bBiFault x vl s z)) :
    z.regs.__BranchTaken = true := by
  have actual : ∃ va a, a.acctype = .AccessType_SVE ∧ SveAbortTrace va a s.regs z := by
    rcases fault with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, trace⟩ |
      ⟨_, _, _, _, vr, _, _, _, _, _, _, _, _, _, _, _, _, trace⟩
    · exact ⟨_, _, rfl, trace⟩
    · rw [vr] at trace
      exact ⟨_, _, rfl, trace⟩
  obtain ⟨va, a, kind, flt, before, _, _, _, _, same, shape, access, abort, _⟩ := actual
  have not16 : s.regs.__ThisInstrEnc ≠ .__T16 := by rw [frame.2]; intro h; cases h
  obtain ⟨el, rec, entry, y, _, _, _, _, _, _, ctx, quiet, take, run, _⟩ :=
    IsaWitness.ModelIface.Step.S3DataAbort.dataAbort_take_log s before va flt phase
      frame.1.1 frame.1.2.1 frame.1.2.2 not16 same shape (by rw [access, kind]; rfl)
  rw [abort] at run
  cases run
  exact IsaWitness.ModelIface.Arch.SveV1.entryBranch ctx quiet take

variable {real : Type} [SailReal real] {s f x z : State} {w : BitVec 32} {k : DeltaKey}
  {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}

theorem siteBranch {base : Nat} (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (site : (s.regs._PC.toNat - base, w, k) ∈ Libc.sites)
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User (.Error_ExceptionTaken ())) z) :
    z.regs.__BranchTaken = true := by
  have hit := libcHit site
  have inv := (sveFetchFrame H reach (by cases H.tr <;> assumption)).2.2.2
  have frame : ExecFrame x.regs := inv.1.1.2.1
  rcases Libc.siteCases site with ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, a, rfl, baseReg⟩ | ⟨rfl, a, rfl, baseReg, width⟩
  · exact (registerGate (k := .cntb) H matched reach trivial hit bad).2
  · exact (registerGate (k := .whilelo) H matched reach trivial hit bad).2
  · rcases (loadSitePath (real := real) a baseReg H matched reach).2 z bad with
      ⟨_, branch, _⟩ | ⟨u, same, _, live, _, fault⟩
    · exact branch
    · exact byteBranch live (by rw [same]; exact frame) (.inl ⟨a, fault⟩)
  · rcases (storeSitePath (real := real) a baseReg width H matched reach).2 z bad with
      ⟨_, branch, _⟩ | ⟨u, same, _, live, _, fault⟩
    · exact branch
    · exact byteBranch live (by rw [same]; exact frame) (.inr ⟨a, fault⟩)

end IsaWitness.Std.SveV1
