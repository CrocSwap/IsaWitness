/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Cycles
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Words
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.AvoidBl
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid0
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid1
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid2
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid3
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid4
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid5
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid6
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid7
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.FrameNext
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.RetBT
/-!
# `Release.TwoRun.CalleeSummary.DecRef.FrameFacts`: the trace's per-step frame (D2309 C3)

`frame`: each step keeps the rebuild locations and ends with `BTYPE = 0` (the `mrs` at 28 via
`tls_frame`, the `ret` at 38 via `Step.ret_btype_K`). `hN_at`: the next word's fetch facts (as
`Alloc.hN_at`, over the two code images by `pcAt_code`).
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



open IsaWitness.Release.Export.CardNoRetry IsaWitness.Release.Export.CardNoRetryG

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
open IsaWitness.Std.Translate

omit hCL hS4 hP hClean hDraws in
theorem ordinary (k : Nat) (hk : k + 1 < fastLen) (h28 : k ≠ 28) (h38 : k ≠ 38) :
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
  | 14, _ => exact hav_14
  | 15, _ => exact hav_15
  | 16, _ => exact hav_16
  | 17, _ => exact hav_17
  | 18, _ => exact hav_18
  | 19, _ => exact hav_19
  | 20, _ => exact hav_20
  | 21, _ => exact hav_21
  | 22, _ => exact hav_22
  | 23, _ => exact hav_23
  | 24, _ => exact hav_24
  | 25, _ => exact hav_25
  | 26, _ => exact hav_26
  | 27, _ => exact hav_27
  | 28, _ => contradiction
  | 29, _ => exact hav_29
  | 30, _ => exact hav_30
  | 31, _ => exact hav_31
  | 32, _ => exact hav_32
  | 33, _ => exact hav_33
  | 34, _ => exact hav_34
  | 35, _ => exact hav_35
  | 36, _ => exact hav_36
  | 37, _ => exact hav_37
  | 38, _ => contradiction
  | 39, _ => exact hav_39
  | 40, _ => exact hav_40
  | 41, _ => exact hav_41
  | 42, _ => exact hav_42
  | 43, _ => exact hav_43
  | 44, _ => exact hav_44
  | k + 45, hk => simp only [fastLen] at hk; omega

theorem frame (k : Nat) (s t : State) (hk : k < fastLen)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hc : UserCycle real invF s t) :
    Agree rebuildLocs (seeReset s).regs t.regs ∧
      (k + 1 < fastLen → (seeReset t).regs.PSTATE.BTYPE = 0#2) := by
  obtain ⟨c, acc, sf, B⟩ := start_of_ready I hI invF words Site k s hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbn, -⟩ := id hR
  by_cases h28 : k = 28
  · subst k
    obtain ⟨raw, bt⟩ := tls_frame I hI hS4 s t hR hc
    exact ⟨raw, fun _ => bt.trans hbn⟩
  by_cases h38 : k = 38
  · subst k
    obtain ⟨c0, acc0, H, hcs, hWR, hRS, hf, -, hsite, -⟩ := hR
    have hend := kit_hend_of (w := words 38) H hcs hWR hRS hc.1
    have hbt := Step.ret_btype_K I hI hCL hS4 hP hClean hDraws H hc (words 38) hf
      (by decide +kernel) ⟨30#5⟩ (by decide +kernel) hsite.1 (hti_of_s3 hS4 H (words 38))
      (by decide +kernel) hend
    exact ⟨raw_of B hav_38 hc, fun _ => hbt⟩
  by_cases hl : k + 1 < fastLen
  · have hav := ordinary k hl h28 h38
    exact ⟨raw_of B (formAvoidsOkPL_append_left hav) hc,
      fun _ => (next_btype_s3 B hav (notEret k hl) hc).trans hbn⟩
  · have h46 : fastLen = 46 := rfl
    have : k = 45 := by omega
    subst k
    exact ⟨raw_of B hav_45 hc, fun h => absurd h hl⟩

def MP (e : Ent) (s0 : State) (k : Nat) (s : State) : Prop := s.regs._PC = e.pcAt k ∧ Inv e s0 k s

/-- **The next word's facts after step `k`.** -/
theorem hN_at (e : Ent) (hok : e.Ok) (s0 : State) (k : Nat) (s t : State)
    (hk : k + 1 < fastLen) (hT : TInv I hI (real := real) invF words Site (MP e s0) k s)
    (hc : UserCycle real invF s t) :
    ∃ e0 e1 e2 e3 : BitVec 8, CodeFetchView.codeWord e0 e1 e2 e3 = words (k + 1) ∧
      NextWordFacts invF (seeReset t) e0 e1 e2 e3 := by
  obtain ⟨⟨hpc, hInv⟩, hR, hq⟩ := hT
  obtain ⟨hpc', hInv'⟩ := hMall I hI hCL hS4 hP hClean hDraws e hok s0 k s t hk hpc
    ⟨hInv, hR, hq⟩ hc
  obtain ⟨e0, e1, e2, e3, hw, hca, hfb, hlo1, hal⟩ := pcAt_code hok hInv' (k + 1) hk
  obtain ⟨-, -, -, -, -, -, -, hlo0, -⟩ := pcAt_code hok hInv k (by omega)
  refine ⟨e0, e1, e2, e3, hw,
    Step.nextWordFacts_of_frame I hI invF words Site (fun _ _ h => h) k s t hR
    (frame I hI hCL hS4 hP hClean hDraws k s t (by omega) hR hc).1 hc
    (by rw [hpc']; exact hal) (by rw [hw]; exact dec_static (k + 1) hk) ?_ ?_ ?_⟩
  · show t.regs._PC.getLsbD 55 = s.regs._PC.getLsbD 55
    rw [hpc', hpc, hlo1, hlo0]
  · show CodeFetchView.CodeAtPC (seeReset t) t.regs._PC _ _ _ _
    rw [hpc']
    exact hca
  · intro c hc' a ha i hi
    have hcfg : Translate.cfgAt (seeReset t) (e.pcAt (k + 1)) = some c := by
      rw [SvebViewKeep.cfgAt_sameHalf (seeReset t) _ (e.pcAt k) (by rw [hlo1, hlo0]),
        hInv'.cfg, ← hInv.cfg, ← hpc]
      exact hc'
    have ha' : a ∈ (Translate.translate c (Translate.memOf (seeReset t))
        IsaWitness.Std.UserView.fetchAccess (e.pcAt (k + 1))).reads := by
      rw [← hpc']
      exact ha
    exact hfb c hcfg a ha' i hi

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
