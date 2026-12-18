/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Main.Sites
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.FramePrefix
/-!
# `Release.Function.IsCanonical.Main.Prefix`: segment A up to the allocator call (D2496 Ph1 I2)

`toBl`: every run of `m < 24` cycles from the entry follows segment A's trace
(`trace_framed_prefix`): the guard (`b.eq` taken), the frame, the size and the packing, up to the
`bl` to the allocator at step 23, where `CallRule.callRule` takes over (I3).
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.Function.IsCanonical.Main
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
/-- Every segment-A word is static (`static_k` at `idx k`). -/
theorem segA_static (k : Nat) (hk : k < lenA) : LineCert.WordStatic (words k) :=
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
  | 13, _ => static_15
  | 14, _ => static_16
  | 15, _ => static_17
  | 16, _ => static_18
  | 17, _ => static_19
  | 18, _ => static_20
  | 19, _ => static_21
  | 20, _ => static_22
  | 21, _ => static_23
  | 22, _ => static_24
  | 23, _ => static_25
  | k + 24, hk => by simp only [lenA] at hk; omega

omit I hI hCL hS4 hP hClean hDraws in
theorem idx_code (k : Nat) (hk : k < lenA) : 4 * idx k + 3 < codeLen := by
  have : codeLen = 228 := rfl
  unfold idx lenA at *
  split <;> omega

omit hCL hS4 hP hClean hDraws in
theorem tinv_mp' {e : Ent} {s0 : State} {k : Nat} {s : State}
    (h : TInv I hI (real := real) invF words Site (MP e s0) k s) :
    s.regs._PC = e.pcAt k ∧ TInv I hI (real := real) invF words Site (Inv e s0) k s :=
  ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

/-- **Segment A reaches the allocator call**: from the entry, every run of `m ≤ 23` cycles is on
the trace (PC `Ent.pcAt m`, the invariant and the next word's cycle-start bundle). At `m = 23` the
state is at the `bl` (word 25): `X0 = 40`, `X20`-`X23` the packed limbs, `SP = e.sp - 64`, the
frame written. -/
theorem toBl (e : Ent) (hok : e.Ok) (s : State)
    (hpc : s.regs._PC = e.pcAt 0) (h0 : TInv I hI (real := real) invF words Site (MP e s) 0 s)
    (m : Nat) (hm : m < lenA) (t : State) (r : RunG (UserCycle real invF) m s t) :
    t.regs._PC = e.pcAt m ∧ TInv I hI (real := real) invF words Site (MP e s) m t := by
  have hN : ∀ (k : Nat) (u t : State), k + 1 < lenA →
      TInv I hI (real := real) invF words Site (MP e s) k u →
      UserCycle real invF u t → ∃ e0 e1 e2 e3 : BitVec 8,
        CodeFetchView.codeWord e0 e1 e2 e3 = words (k + 1) ∧
        NextWordFacts invF (seeReset t) e0 e1 e2 e3 := fun k u t hk hT hc => by
    obtain ⟨hw, hcl⟩ := nextFacts k hk
    have h0' := idx_code k (by omega)
    exact hN_at I hI hCL hS4 hP hClean hDraws e hok s k u t hk hT hc (segA_static (k + 1) hk) hw
      hcl (e.pc0_al hok (by omega) (by omega)) (code_low e hok _ (by omega))
      (code_low e hok _ (by omega))
  have hS : ∀ (k : Nat) (u t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      k + 1 < lenA → TInv I hI (real := real) invF words Site (MP e s) k u →
      UserCycle real invF u t → Start real invF t c acc (words (k + 1)) sF →
      (seeReset t).regs.PSTATE.BTYPE = 0#2 → Site (k + 1) (seeReset t) :=
    fun k u t c acc sF hk hT hc B hbt =>
      hSall I hI hCL hS4 hP hClean hDraws e hok s k u t c acc sF hk hT hc B hbt
  have hM : ∀ k u t, k + 1 < lenA → u.regs._PC = e.pcAt k →
      TInv I hI (real := real) invF words Site (MP e s) k u → UserCycle real invF u t →
      t.regs._PC = e.pcAt (k + 1) ∧ MP e s (k + 1) t := fun k u t hk hpc' hT hc => by
    have h := hMall I hI hCL hS4 hP hClean hDraws e hok s k u t hk hpc' (tinv_mp' I hI hT).2 hc
    exact ⟨h.1, h.1, h.2⟩
  exact trace_framed_prefix I hI invF words Site e.pcAt lenA (MP e s)
    (fun k u t hk hT hc => frame I hI hCL hS4 hP hClean hDraws k u t hk hT.2.1 hc)
    hN hS hM s hpc h0 m hm t r

end HM

end IsaWitness.Release.Function.IsCanonical.Main
