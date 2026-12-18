/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Summary
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Post
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Abi
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Words
/-!
# `Release.TwoRun.CalleeSummary.DecRef.Holds`: the Local fast path holds (D2309 C3)

`holds`: `Holds` for `summary α b` at every load base `b`: the 46-cycle run (`localRun`), its
return (`ReleasedX`, the ABI, system and memory frames, `BTYPE = 0`, quiet, `Resumes`), the
entry facts (`site_0`, the entry word) and the footprint's writability (as `Alloc.Holds`).
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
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
theorem returns_of_fin (α : Type) {b : BitVec 64} {s t : State} (hok : (chosen b s).Ok)
    (h0 : Inv (chosen b s) s 0 s) (hel : s.regs.PSTATE.EL = 0#2)
    (hf : FinR (real := real) (chosen b s) s t) :
    Returns (summary α b) s t ∧ Resumes real invF s t := by
  obtain ⟨hp, h46, hq, hb, hr⟩ := hf
  exact ⟨⟨hp, released_at α hok h46, abiFrame h0 h46 hel, sysFrame h46,
    memFrame h0 h46, hb, hq⟩, hr⟩

theorem holds_run
    (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W) (α : Type) (b : BitVec 64) :
    (∀ s, Hyp I hI real invF (summary α b) s →
      ∃ t, RunG (UserCycle real invF) ((summary α b).fuel s) s t ∧ Returns (summary α b) s t ∧
        Resumes real invF s t) ∧
    (∀ s m t, Hyp I hI real invF (summary α b) s → m ≤ (summary α b).fuel s →
      RunG (UserCycle real invF) m s t →
      (m < (summary α b).fuel s → (summary α b).Region t.regs._PC) ∧
        (m = (summary α b).fuel s → Returns (summary α b) s t ∧ Resumes real invF s t)) ∧
    (summary α b).Region (summary α b).entry := by
  have run : ∀ s, Hyp I hI real invF (summary α b) s →
      (∃ t, RunG (UserCycle real invF) fastLen s t ∧ FinR (real := real) (chosen b s) s t) ∧
      (∀ t, RunG (UserCycle real invF) fastLen s t → FinR (real := real) (chosen b s) s t) ∧
      (∀ m, m < fastLen → ∀ t, RunG (UserCycle real invF) m s t →
        t.regs._PC = (chosen b s).pcAt m) := by
    rintro s ⟨hpc, ⟨-, -, -, hok, hro, h0⟩, hR, hq, -⟩
    have hp : s.regs._PC = (chosen b s).pcAt 0 := by rw [pcAt0]; exact hpc
    exact localRun I hI hCL hS4 hP hClean hDraws hcanon (chosen b s) hok hro s hp
      ⟨⟨hp, h0⟩, hR, hq⟩
  have e0 : entry + BitVec.ofNat 64 (4 * idx 0) = entry := by decide
  refine ⟨fun s hh => ?_, fun s m t hh hm hr => ?_, ⟨0, by decide, by rw [e0]; rfl⟩⟩
  · obtain ⟨⟨t, hr, hf⟩, -⟩ := run s hh
    obtain ⟨-, hel, -, hok, -, h0⟩ := hh.2.1
    exact ⟨t, hr, returns_of_fin α hok h0 hel hf⟩
  · obtain ⟨-, hall, hpcs⟩ := run s hh
    obtain ⟨-, hel, -, hok, -, h0⟩ := hh.2.1
    refine ⟨fun hlt => ⟨m, hlt, ?_⟩, fun heq => ?_⟩
    · rw [hpcs m hlt t hr, pcAt_split _ m hlt]
      rfl
    · subst heq
      exact returns_of_fin α hok h0 hel (hall t hr)

omit hP hClean hDraws in
theorem site_0 (e : Ent) (hok : e.Ok) (s : State) (hI : Inv e s 0 s)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF s c acc (words 0) sF) (hbt : (seeReset s).regs.PSTATE.BTYPE = 0#2) :
    Site 0 (seeReset s) := by
  have := hok.spAl
  obtain ⟨sl1, sl2⟩ := hok.spLo
  have hsp : (seeReset s).regs.SP_EL0 = e.sp := by
    show s.regs.SP_EL0 = _
    rw [hI.sp]; simp [Ent.spAt]
  have hva : KitLdpPost.baseVal x0.Rn (seeReset s).regs +
      Forms.LoadStore.StpPre.offset x0 = e.sp - 64#64 := by
    have ho : Forms.LoadStore.StpPre.offset x0 = 0xffffffffffffffc0#64 := by decide +kernel
    rw [ho]
    show (seeReset s).regs.SP_EL0 + _ = _
    rw [hsp]
    bv_omega
  refine Step.siteStpPre_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words 0) x0 B.H hbt
    hI.rdd (fun _ => ?_) (fun i hi => ?_) ?_ ?_
  · rw [hsp]; exact Push.spA_of _ (by bv_omega)
  · rw [hva]
    exact hI.wr (e.sp - 64#64, 16) (by simp [Ent.stores]) i hi
  · rw [hva]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    bv_omega
  · rw [hva]; bv_omega

omit hP hClean hDraws in
theorem entryFacts (α : Type) (b : BitVec 64) : EntryFacts real invF (summary α b) := by
  rintro s hpc ⟨-, -, ⟨c, acc, hac, hin, hoa⟩, hok, -, h0⟩
  obtain ⟨e0, e1, e2, e3, hw, hca, -, -, hal⟩ := pcAt_code hok h0 0 (by decide)
  refine ⟨⟨e0, e1, e2, e3, hw, ?_⟩, fun c acc sF B hbt =>
    site_0 hCL hS4 (chosen b s) hok s h0 B hbt⟩
  obtain ⟨hcls, hl, hi, he, h3, hr, hn1, hn2⟩ := dec_static 0 (by decide)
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
theorem footprintWritable (α : Type) (b : BitVec 64) :
    FootprintWritable I hI real invF (summary α b) := by
  rintro s x hh ⟨r, hr, j, hj, rfl⟩
  obtain ⟨-, -, -, -, -, h0⟩ := hh.2.1
  have hw := h0.wr r hr j hj
  generalize r.1 + BitVec.ofNat 64 j = x at hw ⊢
  have hs : el0Write? (seeReset s) x = el0Write? s x := by
    simp only [el0Write?, IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset]; rfl
  rw [hs] at hw
  obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.mp hw
  exact ⟨w.1, by simp [IsaWitness.Std.Leak.el0WritePA?, hw']⟩

/-- **The Local fast path of `lean_dec_ref_cold` holds** at every load base `b`. -/
theorem holds
    (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W) (α : Type) (b : BitVec 64) :
    Holds I hI real invF (summary α b) :=
  let ⟨h1, h2, h3⟩ := holds_run I hI hCL hS4 hP hClean hDraws hcanon α b
  ⟨h1, h2, h3, entryFacts hCL hS4 α b, footprintWritable I hI α b⟩

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
