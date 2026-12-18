/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Summary
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Abi
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Words
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open Alloc (invF raw_of)
set_option linter.unusedSectionVars false
set_option autoImplicit false



open IsaWitness.Forms.Impl
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Std.Translate

section HM
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws
omit hCL hS4 hP hClean hDraws in
theorem returns_of_fin {b : BitVec 64} {s t : State}
    (h0 : Inv (chosen b s) s 0 s) (hel : s.regs.PSTATE.EL = 0#2)
    (hf : FinR (real := real) (chosen b s) s t) :
    Returns (summary b) s t ∧ Resumes real invF s t := by
  obtain ⟨hp, h30, hq, hb, hr⟩ := hf
  exact ⟨⟨hp, h30, abiFrame h0 h30 hel, sysFrame h30,
    memFrame h0 h30, hb, hq⟩, hr⟩

theorem holds_run
    (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W) (b : BitVec 64) :
    (∀ s, Hyp I hI real invF (summary b) s →
      ∃ t, RunG (UserCycle real invF) ((summary b).fuel s) s t ∧ Returns (summary b) s t ∧
        Resumes real invF s t) ∧
    (∀ s m t, Hyp I hI real invF (summary b) s → m ≤ (summary b).fuel s →
      RunG (UserCycle real invF) m s t →
      (m < (summary b).fuel s → (summary b).Region t.regs._PC) ∧
        (m = (summary b).fuel s → Returns (summary b) s t ∧ Resumes real invF s t)) ∧
    (summary b).Region (summary b).entry := by
  have run : ∀ s, Hyp I hI real invF (summary b) s →
      (∃ t, RunG (UserCycle real invF) fastLen s t ∧ FinR (real := real) (chosen b s) s t) ∧
      (∀ t, RunG (UserCycle real invF) fastLen s t → FinR (real := real) (chosen b s) s t) ∧
      (∀ m, m < fastLen → ∀ t, RunG (UserCycle real invF) m s t →
        t.regs._PC = (chosen b s).pcAt m) := by
    rintro s ⟨hpc, ⟨-, -, hok, hro, h0⟩, hR, hq, -⟩
    have hp : s.regs._PC = (chosen b s).pcAt 0 := by rw [pcAt0]; exact hpc
    exact localRun I hI hCL hS4 hP hClean hDraws hcanon (chosen b s) hok hro s hp
      ⟨⟨hp, h0⟩, hR, hq⟩
  have e0 : pcOf (idx 0) = foEntry := by decide
  refine ⟨fun s hh => ?_, fun s m t hh hm hr => ?_, ⟨0, by decide, by rw [e0]; rfl⟩⟩
  · obtain ⟨⟨t, hr, hf⟩, -⟩ := run s hh
    obtain ⟨hel, -, -, -, h0⟩ := hh.2.1
    exact ⟨t, hr, returns_of_fin h0 hel hf⟩
  · obtain ⟨-, hall, hpcs⟩ := run s hh
    obtain ⟨hel, -, -, -, h0⟩ := hh.2.1
    refine ⟨fun hlt => ⟨m, hlt, ?_⟩, fun heq => ?_⟩
    · rw [hpcs m hlt t hr, pcAt_split _ m hlt]
      rfl
    · subst heq
      exact returns_of_fin h0 hel (hall t hr)

omit hP hClean hDraws in
theorem entryFacts (b : BitVec 64) : EntryFacts real invF (summary b) := by
  rintro s hpc ⟨-, ⟨c, acc, hac, hin, hoa⟩, hok, -, h0⟩
  obtain ⟨e0, e1, e2, e3, hw, hca, -, -, hal⟩ := pcAt_code hok h0 0 (by decide)
  refine ⟨⟨e0, e1, e2, e3, hw, ?_⟩, fun c acc sF B hbt =>
    site_0 hCL hS4 (chosen b s) hok s s h0 B hbt⟩
  obtain ⟨hcls, hl, hi, he, h3, hr, hn1, hn2⟩ := fo_static 0 (by decide)
  rw [← hw] at hcls hl hi he h3 hr hn1 hn2
  obtain ⟨f, h1, h2⟩ := hcls
  have hpc' : (seeReset s).regs._PC = (chosen b s).pcAt 0 := by
    show s.regs._PC = _
    rw [hpc, pcAt0]
    rfl
  refine ⟨⟨c, acc, hac, hin, hoa⟩, ?_, ?_, ⟨f, h1, h2⟩, hl, hi, he, h3,
    fun f0 g a b => hr f0 g a b⟩
  · rw [hpc']; exact hal
  · rw [hpc']; exact hca

omit hCL hS4 hP hClean hDraws in
/-- **The footprint is EL0-writable** (`Inv.wr` at the entry). -/
theorem footprintWritable (b : BitVec 64) :
    FootprintWritable I hI real invF (summary b) := by
  rintro s x hh ⟨r, hr, j, hj, rfl⟩
  obtain ⟨-, -, -, -, h0⟩ := hh.2.1
  have hw := h0.wr r hr j hj
  generalize r.1 + BitVec.ofNat 64 j = x at hw ⊢
  have hs : el0Write? (seeReset s) x = el0Write? s x := by
    simp only [el0Write?, IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset]; rfl
  rw [hs] at hw
  obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.mp hw
  exact ⟨w.1, by simp [IsaWitness.Std.Leak.el0WritePA?, hw']⟩

/-- **The Local fast path of `lean_free_object` holds** at every load base `b`. -/
theorem holds
    (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W) (b : BitVec 64) :
    Holds I hI real invF (summary b) :=
  let ⟨h1, h2, h3⟩ := holds_run I hI hCL hS4 hP hClean hDraws hcanon b
  ⟨h1, h2, h3, entryFacts hCL hS4 b, footprintWritable I hI b⟩

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
