/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.InstrFrame.CycleFrameOk
/-!
# The cycle frame with a split call-site precondition (M1a P5-6a, Doug D1746, D-NIGHT-1216)

`cycle_agree_split`: as `cycle_agree_P`, but the call-site precondition `Pcall` and the call-site
scope `Scall` are not assumed at the cycle start. `Pcall` holds at the executing state `sX` of
every reach (`hPX`, from S3 there) and is carried through the program by `PDetermined Pcall als`,
where the program frame list `als` contains the cycle frame list `ls`. `Scall` reaches every call
of both programs through the run scopes at `Scall`. The cycle frame itself stays on `ls`, which
the reach and end footprints avoid. This is the frame for sve-v's `CycleKeepsUserSplit`.
-/
@[expose] public section
namespace IsaWitness.Std.Cycle.InstrFrame
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.SummaryPhase0
open IsaWitness.ModelIface.Step.S3ExecChain (userMidFp)
set_option autoImplicit false

theorem agree_sub {ls als : List Loc} (hsub : ∀ l ∈ ls, l ∈ als) {a b : Regs}
    (h : Agree als a b) : Agree ls a b :=
  agree_of_singletons fun _ hl => agree_one h (hsub _ hl)

section Cycle
variable {canon : InventoryWitnesses} [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [lr : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [hD : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts (agree_refl agree_trans)

/-- **P5-6a.** The cycle frame on `ls` under `FormAvoidsOk Scall Pcall` over `als ⊇ ls`, with
`Pcall` supplied at each reach's executing state. -/
theorem cycle_agree_split {Scall : ∀ {α : Type}, State → Call α → Prop} {Pcall : State → Prop}
    {ls als : List Loc}
    (hreachD : ∀ l ∈ ls, ∀ x ∈ prefixFp ++ fetchFp ++ userMidFp, x.overlaps l = false)
    (hendD : ∀ l ∈ ls, ∀ x ∈ endFp, x.overlaps l = false)
    (hsub : ∀ l ∈ ls, l ∈ als) (hP : PDetermined Pcall als)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv s c acc) (hcs : CfgScope s) (hWR : WitnessedRetry inv s c acc)
    (hRS : S3RunScope real @LandScopeQ357S inv s) (hRSc : S3RunScope real Scall inv s)
    (hRTc : S3RetryScope real Scall inv s)
    (hPX : ∀ sF sX drawn w, ReachExec s sF sX drawn w → Pcall sX)
    {w : BitVec 32} {sF t : State}
    (hfetch : __FetchInstr s.regs._PC s = .ok (.__A64, w) sF)
    (hav : FormAvoidsOk Scall Pcall inv als w)
    (hcyc : InstrCycle real inv s t) : Agree ls s.regs t.regs := by
  obtain ⟨hrun, hout, hnoexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnoexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch' hexec hmid _ _ =>
    obtain ⟨sF', drawn, hreach⟩ := hexec
    have ew : w' = w := by
      rw [hfetch] at hfetch'
      cases hfetch'
      rfl
    subst ew
    have a1 : Agree ls s.regs sX.regs :=
      reachExec_agree hreachD hS4 (fetchHyp_of_s3 H) hreach
    have hPX' : Pcall sX := hPX sF' sX drawn w' hreach
    obtain ⟨hcsIn, hctx, harm⟩ := hform
    have a2 : Agree als sX.regs sExec.regs := by
      rcases harm with ⟨_, rfl⟩ | ⟨d0, c0, e, hd0, hc0, hctx0, hrun0, hsee, _, _⟩
      · exact agreeL_refl
      · have := formProg_agree_P (real := real) hP H hc0 (hav d0 (.inl hd0))
          (hRTc sF' sX drawn w' d0 c0 hreach hd0 hc0 hctx0) sX hPX'
          (by rw [hrun0]; exact .inr ⟨e, rfl, hsee⟩)
        rwa [hrun0] at this
    have hdc : classify inv w' = some d ∨ ∃ see, classifyAbove inv see w' = some d := by
      rcases harm with ⟨hd, _⟩ | ⟨_, _, _, _, _, _, _, _, hab, _⟩
      · exact .inl hd
      · exact .inr ⟨_, hab⟩
    have hPx : Pcall sExec := hP sX sExec a2 hPX'
    have hAx := hRSc sF' sX sExec drawn w' d cs hreach ⟨hcsIn, hctx, harm⟩
    have a3 : Agree als sExec.regs sMid.regs := by
      rcases hmid with h | ⟨h, hel⟩
      · have := formProg_agree_P (real := real) hP H hcsIn (hav d hdc) hAx sExec hPx
          (by rw [h]; trivial)
        rwa [h] at this
      · have := formProg_agree_P (real := real) hP H hcsIn (hav d hdc) hAx sExec hPx
          (by rw [h]; exact .inl ⟨rfl, hel⟩)
        rwa [h] at this
    have hform : ExecForm real inv w' sX sExec d cs := ⟨hcsIn, hctx, harm⟩
    have a4 : Agree ls sMid.regs t.regs := agree_of_singletons fun l hl => by
      rcases hmid with h | ⟨h, hel⟩
      · exact endAgree H hcs hWR hRS hrun hreach hform h l (hendD l hl)
      · exact endAgree_taken H hcs hWR hRS hrun hreach hform h hel l
          (fun x hx => hendD l hl x (List.mem_append_right _ hx))
    exact agreeL_trans (agreeL_trans (agreeL_trans a1 (agree_sub hsub a2))
      (agree_sub hsub a3)) a4

end Cycle

end IsaWitness.Std.Cycle.InstrFrame
