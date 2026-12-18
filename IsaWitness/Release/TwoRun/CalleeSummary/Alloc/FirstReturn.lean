/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Holds
public import IsaWitness.Release.TwoRun.CalleeSummary.Bridge
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
set_option linter.unusedSectionVars false
set_option autoImplicit false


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
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases →
        ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

open IsaWitness.Std.Translate
variable (lb : BitVec 64)
open IsaWitness.ModelIface.Arch.Export.QuietPoll
open IsaWitness.Std.Cycle.Call IsaWitness.Release.Export.UserCallView

/-- First-return inversion for the v2 warm trace. Only machine entry facts are used.
In particular no register-rooted heap, caller header or Related proof is required.
Return the actual final invariant so a client can read the exact updated bytes. -/
theorem warm_first_return
    (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {St : Type} (π : St → State) {step : St → St → Prop}
    (hs : ∀ a b, step a b → UserCycle real invF (π a) (π b))
    {terminal : St → Prop} {s t : St} {n : Nat} {ret : BitVec 64}
    (hpc : (π s).regs._PC = (summary Unit lb).entry)
    (hlr : (π s).regs.gpr[30] = ret)
    (outside : ¬ (summary Unit lb).Region ret)
    (hel : (π s).regs.PSTATE.EL = 0#2)
    (hok : (chosen lb (π s)).Ok) (hro : (chosen lb (π s)).RetOk)
    (h0 : Inv (chosen lb (π s)) (π s) 0 (π s))
    (ready : LineCert.Ready I hI (real := real) invF words Site 0 (seeReset (π s)))
    (quiet : QuietPend (π s).regs)
    (run : RunUntil step (CallStopW (userCallView ∘ π) terminal s ret) n s t)
    (retPC : (π t).regs._PC = ret) :
    n = warmLen ∧ Inv (chosen lb (π s)) (π s) 27 (π t) ∧
      Returns (summary Unit lb) (π s) (π t) := by
  have hp : (π s).regs._PC = (chosen lb (π s)).pcAt 0 := by rw [Ent.pcAt0]; exact hpc
  obtain ⟨_, finish, pcs⟩ :=
    warmRun I hI hCL hS4 hP hClean hDraws hcanon (chosen lb (π s)) hok hro (π s) hp
      ⟨⟨hp, h0⟩, ready, quiet⟩
  have lo : warmLen ≤ n := by
    apply Nat.le_of_not_gt
    intro lt
    apply outside
    refine ⟨n, lt, ?_⟩
    rw [← retPC, pcs n lt _ (Bridge.runG_of_runS π hs (Bridge.runS_of_runUntil run)),
      Ent.pcAt_lt _ lt]
    rfl
  obtain ⟨u, hu, ns⟩ := Bridge.runUntil_prefix run warmLen lo
  have fin := finish _ (Bridge.runG_of_runS π hs hu)
  have hi : n ≤ warmLen := by
    apply Nat.le_of_not_gt
    intro lt
    have r := (returns_of_fin Unit lb hok h0 hel fin).1
    exact ns (by decide) lt (.inl ⟨r.1.trans hlr, r.2.2.1.2.1⟩)
  have eq := Nat.le_antisymm hi lo
  subst n
  have last := finish _ (Bridge.runG_of_runS π hs (Bridge.runS_of_runUntil run))
  exact ⟨rfl, last.2.1, (returns_of_fin Unit lb hok h0 hel last).1⟩

end HM
end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
end
