/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Tail.Sites
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.SitesC3
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Sites
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.FramePrefix
public import IsaWitness.Release.Export.LineCert.LoopRun
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.Function.IsCanonical.Tail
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

open IsaWitness.Std.Translate

omit hCL hS4 hP hClean hDraws in
theorem tinv_mp {e : Ent} {s0 : State} {k : Nat} {s : State}
    (h : TInv I hI (real := real) invF words Site (MP e s0) k s) :
    s.regs._PC = e.pcAt k ∧ TInv I hI (real := real) invF words Site (Inv e s0) k s :=
  ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩


/-- **The next step's site** at the cycle's end state. -/
theorem hSall (e : Ent) (hok : e.Ok)
    (s0 : State) (k : Nat)
    (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State)
    (hk : k + 1 < lenT) (hT : TInv I hI (real := real) invF words Site (MP e s0) k s)
    (hc : UserCycle real invF s t) (B : Start real invF t c acc (words (k + 1)) sF)
    (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) : Site (k + 1) (seeReset t) := by
  obtain ⟨hpc, hT'⟩ := tinv_mp I hI hT
  have hI1 := (hMall I hI hCL hS4 hP hClean hDraws e hok s0 k s t hk hpc hT' hc).2
  match k, hk with
  | 0, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 1) B.H hbt
  | 1, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 2) B.H hbt
  | 2, _ => exact site_3 hCL hS4 e hok s0 t hI1 B hbt
  | 3, _ => exact site_4 hCL hS4 e hok s0 t hI1 B hbt
  | 4, _ => exact site_5 hCL hS4 e hok s0 t hI1 B hbt
  | 5, _ => exact site_6 hCL hS4 e hok s0 t hI1 B hbt
  | 6, _ =>
    refine Step.siteRet_of (inv := invF) (hCL := hCL) (hS4 := hS4) (words 7) B.H hbt ?_
    show (t.regs.gpr[30]).toNat < 2 ^ 55
    rw [hI1.gpr, lr e]
    exact hok.lr
  | k + 7, hk => simp only [lenT] at hk; omega

omit I hI hCL hS4 hP hClean hDraws in
theorem tail_static (k : Nat) (hk : k < lenT) : LineCert.WordStatic (words k) :=
  match k, hk with
  | 0, _ => static_42
  | 1, _ => static_46
  | 2, _ => static_47
  | 3, _ => static_48
  | 4, _ => static_49
  | 5, _ => static_50
  | 6, _ => static_51
  | 7, _ => static_52
  | k + 8, hk => by simp only [lenT] at hk; omega

omit I hI hCL hS4 hP hClean hDraws in
theorem idx_code (k : Nat) (hk : k < lenT) : 4 * idx k + 3 < codeLen := by
  unfold lenT at hk
  unfold idx codeLen
  split <;> omega

theorem toRet (e : Ent) (hok : e.Ok)
    (s : State)
    (hpc : s.regs._PC = e.pcAt 0) (h0 : TInv I hI (real := real) invF words Site (MP e s) 0 s)
    (m : Nat) (hm : m < lenT) (t : State) (r : RunG (UserCycle real invF) m s t) :
    t.regs._PC = e.pcAt m ∧ TInv I hI (real := real) invF words Site (MP e s) m t := by
  have hN : ∀ (k : Nat) (u t : State), k + 1 < lenT →
      TInv I hI (real := real) invF words Site (MP e s) k u →
      UserCycle real invF u t → ∃ e0 e1 e2 e3 : BitVec 8,
        CodeFetchView.codeWord e0 e1 e2 e3 = words (k + 1) ∧
        NextWordFacts invF (seeReset t) e0 e1 e2 e3 := fun k u t hk hT hc => by
    obtain ⟨hw, hcl⟩ := nextFacts k hk
    have h0' := idx_code k (by omega)
    exact hN_at I hI hCL hS4 hP hClean hDraws e hok s k u t hk hT hc (tail_static (k + 1) hk) hw
      hcl (e.pc0_al hok (by omega) (by omega)) (code_low e hok _ (by omega))
      (code_low e hok _ (by omega))
  have hS : ∀ (k : Nat) (u t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      k + 1 < lenT → TInv I hI (real := real) invF words Site (MP e s) k u →
      UserCycle real invF u t → Start real invF t c acc (words (k + 1)) sF →
      (seeReset t).regs.PSTATE.BTYPE = 0#2 → Site (k + 1) (seeReset t) :=
    fun k u t c acc sF hk hT hc B hbt =>
      hSall I hI hCL hS4 hP hClean hDraws e hok s k u t c acc sF hk hT hc B hbt
  have hM : ∀ k u t, k + 1 < lenT → u.regs._PC = e.pcAt k →
      TInv I hI (real := real) invF words Site (MP e s) k u → UserCycle real invF u t →
      t.regs._PC = e.pcAt (k + 1) ∧ MP e s (k + 1) t := fun k u t hk hpc' hT hc => by
    have h := hMall I hI hCL hS4 hP hClean hDraws e hok s k u t hk hpc' (tinv_mp I hI hT).2 hc
    exact ⟨h.1, h.1, h.2⟩
  exact trace_framed_prefix I hI invF words Site e.pcAt lenT (MP e s)
    (fun k u t hk hT hc => frame I hI hCL hS4 hP hClean hDraws k u t hk hT.2.1 hc)
    hN hS hM s hpc h0 m hm t r

/-- The eight cycles after FreeSmallCtor return to the LR saved by isCanonical. -/
theorem tailRun (e : Ent) (hok : e.Ok) (s t : State) (hpc : s.regs._PC = e.pcAt 0)
    (h0 : TInv I hI (real := real) invF words Site (MP e s) 0 s)
    (r : RunG (UserCycle real invF) lenT s t) :
    t.regs._PC = e.saved[30] ∧ Inv e s 8 t := by
  obtain ⟨u, pre, last⟩ := runG_split (a := 7) (b := 1) r
  have h := toRet I hI hCL hS4 hP hClean hDraws e hok s hpc h0 7 (by decide) u pre
  cases last with
  | succ step rest =>
    cases rest
    exact hM7 I hI hCL hS4 hP hClean hDraws e hok s u _ (tinv_mp I hI h.2).2 step

end HM
end IsaWitness.Release.Function.IsCanonical.Tail
