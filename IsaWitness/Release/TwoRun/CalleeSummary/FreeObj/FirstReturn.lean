/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Post
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.KeepAll
public import IsaWitness.Release.TwoRun.CalleeSummary.Bridge
public import IsaWitness.Release.Export.LineCert.Line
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



open IsaWitness.Std.Translate
open IsaWitness.Release.Export.CardNoRetry IsaWitness.Release.Export.CardNoRetryG
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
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

private theorem savePrefix
    (e : Ent) (hok : e.Ok) (hro : e.RetOk) (s : State)
    (hpc : s.regs._PC = e.pcAt 0) (h0 : TInv I hI (real := real) invF words Site (MP e s) 0 s) :
    ∀ m, m ≤ fastLen → ∀ t, RunG (UserCycle real invF) m s t → Saved s t := by
  have hret : e.g0[30].toNat < 2 ^ 55 := by have := hro.2.1; omega
  have h0' : TInv I hI (real := real) invF words Site (MH e s) 0 s :=
    ⟨⟨h0.1, Step.Keeps.refl _⟩, h0.2⟩
  have hN : ∀ (k : Nat) (u t : State), k + 1 < fastLen →
      TInv I hI (real := real) invF words Site (MH e s) k u →
      UserCycle real invF u t → ∃ e0 e1 e2 e3 : BitVec 8,
        CodeFetchView.codeWord e0 e1 e2 e3 = words (k + 1) ∧
        NextWordFacts invF (seeReset t) e0 e1 e2 e3 := fun k u t hk hT hc =>
    hN_at I hI hCL hS4 hP hClean hDraws e hok s k u t hk (tinv_mh I hI hT) hc
  have hS : ∀ (k : Nat) (u t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      k + 1 < fastLen →
      TInv I hI (real := real) invF words Site (MH e s) k u → UserCycle real invF u t →
      Start real invF t c acc (words (k + 1)) sF →
      (seeReset t).regs.PSTATE.BTYPE = 0#2 → Site (k + 1) (seeReset t) :=
    fun k u t c acc sF hk hT hc B hbt =>
      hSall I hI hCL hS4 hP hClean hDraws e hok hret s k u t c acc sF hk (tinv_mh I hI hT) hc B hbt
  intro m
  induction m with
  | zero =>
    intro _ t run
    cases run
    exact ⟨fun _ => rfl, extraKept_refl _⟩
  | succ m ih =>
    intro hm t run
    obtain ⟨u, hu, cy⟩ := runG_unsnoc run
    have lt : m < fastLen := hm
    have pre := trace_framed_prefix I hI invF words Site e.pcAt fastLen (MH e s)
      (fun k u t hk hT hc => frame I hI hCL hS4 hP hClean hDraws k u t hk hT.2.1 hc)
      hN hS (hMH I hI hCL hS4 hP hClean hDraws e hok s) s hpc h0' m lt u hu
    exact (ih (Nat.le_of_lt lt) u hu).trans
      (savedAt I hI hCL hS4 hP hClean hDraws m lt u t pre.2.2.1 cy)

variable (lb : BitVec 64)
open IsaWitness.ModelIface.Arch.Export.QuietPoll
open IsaWitness.Std.Cycle.Call IsaWitness.Release.Export.UserCallView

/-- First-return inversion for the v2 free trace. Only machine entry facts are used.
In particular no register-rooted heap, caller header or Related proof is required.
Return the actual final invariant so a client can read the exact updated bytes. -/
theorem free_first_return
    (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {St : Type} (π : St → State) {step : St → St → Prop}
    (hs : ∀ a b, step a b → UserCycle real invF (π a) (π b))
    {terminal : St → Prop} {s t : St} {n : Nat} {ret : BitVec 64}
    (hpc : (π s).regs._PC = (summary lb).entry)
    (hlr : (π s).regs.gpr[30] = ret)
    (outside : ¬ (summary lb).Region ret)
    (hel : (π s).regs.PSTATE.EL = 0#2)
    (hok : (chosen lb (π s)).Ok) (hro : (chosen lb (π s)).RetOk)
    (h0 : Inv (chosen lb (π s)) (π s) 0 (π s))
    (ready : LineCert.Ready I hI (real := real) invF words Site 0 (seeReset (π s)))
    (quiet : QuietPend (π s).regs)
    (run : RunUntil step (CallStopW (userCallView ∘ π) terminal s ret) n s t)
    (retPC : (π t).regs._PC = ret) :
    n = fastLen ∧ Inv (chosen lb (π s)) (π s) 30 (π t) ∧
      Saved (π s) (π t) ∧ Returns (summary lb) (π s) (π t) := by
  have hp : (π s).regs._PC = (chosen lb (π s)).pcAt 0 := by rw [pcAt0]; exact hpc
  obtain ⟨_, finish, pcs⟩ :=
    localRun I hI hCL hS4 hP hClean hDraws hcanon (chosen lb (π s)) hok hro (π s) hp
      ⟨⟨hp, h0⟩, ready, quiet⟩
  have lo : fastLen ≤ n := by
    apply Nat.le_of_not_gt
    intro lt
    apply outside
    refine ⟨n, lt, ?_⟩
    rw [← retPC, pcs n lt _ (Bridge.runG_of_runS π hs (Bridge.runS_of_runUntil run)),
      pcAt_split _ n lt]
    rfl
  obtain ⟨u, hu, ns⟩ := Bridge.runUntil_prefix run fastLen lo
  have fin := finish _ (Bridge.runG_of_runS π hs hu)
  have hi : n ≤ fastLen := by
    apply Nat.le_of_not_gt
    intro lt
    have r := (returns_of_fin h0 hel fin).1
    exact ns (by decide) lt (.inl ⟨r.1.trans hlr, r.2.2.1.2.1⟩)
  have eq := Nat.le_antisymm hi lo
  subst n
  have last := finish _ (Bridge.runG_of_runS π hs (Bridge.runS_of_runUntil run))
  have saved := savePrefix I hI hCL hS4 hP hClean hDraws (chosen lb (π s)) hok hro
    (π s) hp ⟨⟨hp, h0⟩, ready, quiet⟩ fastLen (Nat.le_refl _) _
    (Bridge.runG_of_runS π hs (Bridge.runS_of_runUntil run))
  exact ⟨rfl, last.2.1, saved, (returns_of_fin h0 hel last).1⟩

end HM

open IsaWitness.Std.UserView.Abi IsaWitness.Release.Export.UserCallView

theorem preserved [IsaWitness.ModelIface.Step.StepFacts] {s t : State}
    (ha : AbiFrame s t) (hs : Saved s t) :
    Preserved (userCallView s).toView (userCallView t).toView :=
  ⟨fun i hi _ => ha.1 i.val i.isLt hi, ha.2.1,
    fun i _ _ => congrArg (fun x : BitVec 128 => x.extractLsb' 0 64) (hs.1 i),
    hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

/-- Project the call ABI without exposing internal frame witnesses to the caller. -/
theorem callPreserved [IsaWitness.ModelIface.Step.StepFacts] {s t : State} {e : Ent}
    (h0 : Inv e s 0 s) (hf : Inv e s 30 t) (hel : s.regs.PSTATE.EL = 0#2)
    (hs : Saved s t) :
    Preserved (userCallView s).toView (userCallView t).toView ∧
      (userCallView t).tpidr = (userCallView s).tpidr :=
  ⟨preserved (abiFrame h0 hf hel) hs, hf.tls.trans h0.tls.symm⟩

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
