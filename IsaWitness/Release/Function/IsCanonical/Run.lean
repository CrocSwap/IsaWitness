/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Return
public import IsaWitness.Release.Function.IsCanonical.Arms
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.FramePrefix
/-!
# `Release.Function.IsCanonical.Run`: the early exit's run (D2496 Ph1)

`exitRun`: `isCanonical` on an entry whose limbs OR to a value with a high word set (`Ent.Ok`)
returns after 15 cycles to `X30` with `X0 = 0`, nothing written (`FinR`).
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

open IsaWitness.Std.Translate

omit I hI hCL hS4 hP hClean hDraws in
/-- Every early-exit word is static (`static_k`). -/
theorem exit_static (k : Nat) (hk : k < exitLen) : LineCert.WordStatic (words k) :=
  match k, hk with
  | 0, _ => static_0
  | 1, _ => static_1
  | 2, _ => static_2
  | 3, _ => static_3
  | 4, _ => static_4
  | 5, _ => static_5
  | 6, _ => static_6
  | 7, _ => static_7
  | 8, _ => static_8
  | 9, _ => static_9
  | 10, _ => static_10
  | 11, _ => static_11
  | 12, _ => static_12
  | 13, _ => static_13
  | 14, _ => static_14
  | k + 15, hk => by simp only [exitLen] at hk; omega

/-- **The early exit runs**: from the entry, the 15-cycle run exists, every 15-cycle run ends in
`FinR`, and each shorter prefix is on the trace PCs (`trace_framed_run`). -/
theorem exitRun
    (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (e : Ent) (hok : e.Ok) (hro : e.RetOk) (s : State)
    (hpc : s.regs._PC = e.pcAt 0) (h0 : TInv I hI (real := real) invF words Site (MP e s) 0 s) :
    (∃ t, RunG (UserCycle real invF) exitLen s t ∧ FinR e s t) ∧
      (∀ t, RunG (UserCycle real invF) exitLen s t → FinR e s t) ∧
      (∀ m, m < exitLen → ∀ t, RunG (UserCycle real invF) m s t →
        t.regs._PC = e.pcAt m) := by
  have hret : e.g0[30].toNat < 2 ^ 55 := by have := hro.2; omega
  have h0' : TInv I hI (real := real) invF words Site (MH e s) 0 s :=
    ⟨⟨h0.1, Step.Keeps.refl _⟩,
      h0.2⟩
  have hN : ∀ (k : Nat) (u t : State), k + 1 < exitLen →
      TInv I hI (real := real) invF words Site
      (MH e s) k u →
      UserCycle real invF u t → ∃ e0 e1 e2 e3 : BitVec 8,
        CodeFetchView.codeWord e0 e1 e2 e3 = words (k + 1) ∧
        NextWordFacts invF (seeReset t) e0 e1 e2 e3 := fun k u t hk hT hc => by
    obtain ⟨hw, hcl⟩ := nextFacts k hk
    exact hN_at I hI hCL hS4 hP hClean hDraws e hok s k u t hk (tinv_mh I hI hT) hc (exit_static
        (k + 1) hk) hw hcl (e.pc0_al hok (by omega) (by omega)) (code_low e hok _ (by omega))
        (code_low e hok _ (by omega))
  have hS : ∀ (k : Nat) (u t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      k + 1 < exitLen →
      TInv I hI (real := real) invF words Site (MH e s) k u → UserCycle real
          invF u t →
      Start real invF t c acc (words (k + 1)) sF →
      (seeReset t).regs.PSTATE.BTYPE = 0#2 → Site (k + 1) (seeReset t) :=
    fun k u t c acc sF hk hT hc B hbt =>
      hSall I hI hCL hS4 hP hClean hDraws e hok hret s k u t c acc sF hk (tinv_mh I hI hT) hc B hbt
  have R := trace_framed_run I hI invF words Site e.pcAt exitLen (by decide) (MH e s) (FinR e s)
    (fun k hk => harmAll I hI hS4 hcanon k hk) nonRaiser
    (fun k u t hk hT hc => frame I hI hCL hS4 hP hClean hDraws k u t hk hT.2.1 hc)
    hN hS (hMH I hI hCL hS4 hP hClean hDraws e hok s)
    (fun u t _ hT hc => lastR I hI hCL hS4 hP hClean hDraws e hok hro s h0.1.2 u t hT hc) s hpc h0'
  refine ⟨R.1, R.2, fun m hm t r => ?_⟩
  exact (trace_framed_prefix I hI invF words Site e.pcAt exitLen (MH e s)
    (fun k u t hk hT hc => frame I hI hCL hS4 hP hClean hDraws k u t hk hT.2.1 hc)
    hN hS (hMH I hI hCL hS4 hP hClean hDraws e hok s) s hpc h0' m hm t r).1
end HM

end IsaWitness.Release.Function.IsCanonical
