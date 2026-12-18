/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Cycles
public import IsaWitness.Release.Function.IsCanonical.Static0
public import IsaWitness.Release.Function.IsCanonical.Static1
public import IsaWitness.Release.Function.IsCanonical.Static2
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.FrameNext
/-!
# `Release.Function.IsCanonical.FrameFacts`: the early exit's per-word closed facts (D2496 Ph1)

`nextFacts` (the next word in the code image), `nonRaiser`, `notEret`, `ordinary` (the avoid fact
of each non-final word) and `frame` (the rebuild frame and `BTYPE` across each cycle).
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.Function.IsCanonical
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (raw_of)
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
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

open IsaWitness.Release.Export.CardNoRetry IsaWitness.Release.Export.CardNoRetryG

omit I hI hCL hS4 hP hClean hDraws in
theorem nextFacts (k : Nat) (hk : k + 1 < exitLen) :
    CodeFetchView.codeWord (img (4 * (k + 1))) (img (4 * (k + 1) + 1))
      (img (4 * (k + 1) + 2)) (img (4 * (k + 1) + 3)) = words (k + 1) ∧
    4 * (k + 1) + 3 < codeLen :=
  match k, hk with
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | 7, _ => by decide +kernel
  | 8, _ => by decide +kernel
  | 9, _ => by decide +kernel
  | 10, _ => by decide +kernel
  | 11, _ => by decide +kernel
  | 12, _ => by decide +kernel
  | 13, _ => by decide +kernel
  | k + 14, hk => by simp only [exitLen] at hk; omega

omit I hI hCL hS4 hP hClean hDraws in
theorem nonRaiser (k : Nat) (hk : k < exitLen) : NonRaiserWord (words k) = true :=
  match k, hk with
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | 7, _ => by decide +kernel
  | 8, _ => by decide +kernel
  | 9, _ => by decide +kernel
  | 10, _ => by decide +kernel
  | 11, _ => by decide +kernel
  | 12, _ => by decide +kernel
  | 13, _ => by decide +kernel
  | 14, _ => by decide +kernel
  | k + 15, hk => by simp only [exitLen] at hk; omega

omit I hI hCL hS4 hP hClean hDraws in
theorem notEret (k : Nat) (hk : k + 1 < exitLen) : (words k).extractLsb' 12 20 ≠ eretTop :=
  match k, hk with
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | 7, _ => by decide +kernel
  | 8, _ => by decide +kernel
  | 9, _ => by decide +kernel
  | 10, _ => by decide +kernel
  | 11, _ => by decide +kernel
  | 12, _ => by decide +kernel
  | 13, _ => by decide +kernel
  | k + 14, hk => by simp only [exitLen] at hk; omega

theorem ordinary (k : Nat) (hk : k + 1 < exitLen) :
    FormAvoidsOkPL @scallPT userPcall invF (rebuildAvoid ++ btLocs) (words k) := by
  match k, hk with
  | 0, _ => exact hav_0
  | 1, _ => exact hav_1
  | 2, _ => exact hav_2
  | 3, _ => exact hav_3
  | 4, _ => exact hav_4
  | 5, _ => exact hav_5
  | 6, _ => exact hav_6
  | 7, _ => exact hav_7
  | 8, _ => exact hav_8
  | 9, _ => exact hav_9
  | 10, _ => exact hav_10
  | 11, _ => exact hav_11
  | 12, _ => exact hav_12
  | 13, _ => exact hav_13
  | k + 14, hk => simp only [exitLen] at hk; omega

theorem frame (k : Nat) (s t : State) (hk : k < exitLen)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hc : UserCycle real invF s t) :
    Agree rebuildLocs (seeReset s).regs t.regs ∧
      (k + 1 < exitLen → (seeReset t).regs.PSTATE.BTYPE = 0#2) := by
  obtain ⟨c, acc, sf, B⟩ := start_of_ready I hI invF words Site k s hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbn, -⟩ := id hR
  by_cases hl : k + 1 < exitLen
  · have hav := ordinary I hI hCL hS4 hP hClean hDraws k hl
    exact ⟨raw_of B (formAvoidsOkPL_append_left hav) hc,
      fun _ => (next_btype_s3 B hav (notEret k hl) hc).trans hbn⟩
  · have : k = 14 := by unfold exitLen at *; omega
    subst k
    exact ⟨raw_of B hav_14 hc, fun h => absurd h hl⟩

end HM

end IsaWitness.Release.Function.IsCanonical
