/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Main.Prefix
public import IsaWitness.Release.Export.CallBlEntry
public import IsaWitness.Release.Export.SvebCardKit
/-!
# `Release.Function.IsCanonical.Main.AllocSite`: the allocator call site meets `BlEntryW` (I3)

At segment A's last state (step 23, the `bl` at word 25), `CallBlEntry.blEntryW_cycle` gives
`callRule`'s `BlEntryW` for any callee contract `C` at the allocator's entry
`allocAt e = e.pc0 - 0x902b4` (`v2 0x14e1bc` at the load base): the cycle-start bundle, the
fetched word, the BTI site and the end frame come from the trace invariant; the callee's
reservation and pre at the entry are the composition's (the heap model's, D2497).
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
open IsaWitness.Std.Cycle.Call IsaWitness.Std.UserView.Abi IsaWitness.Release.Export.CallRule

/-- The allocator's entry at the load base: `bl`'s target from word 25. -/
abbrev allocAt (e : Ent) : BitVec 64 := e.pc0 + 0xfffffffffff6fd4c#64

omit I hI hCL hS4 hP hClean hDraws in
/-- The allocator's entry is `lb + 0x14e1bc`, low. -/
theorem allocAt_toNat (e : Ent) (hok : e.Ok) : (allocAt e).toNat = e.b.toNat + 0x14e1bc := by
  have h1 := e.pc0_toNat hok
  have h2 := e.pc0_bound hok
  have : codeLen = 228 := rfl
  rw [BitVec.toNat_add, h1]
  simp only [BitVec.toNat_ofNat]
  omega

/-- **The allocator call site meets `BlEntryW`** (any contract `C`, ghost `g`). -/
theorem blEntry_alloc (e : Ent) (hok : e.Ok) (s0 t : State) (hpc : t.regs._PC = e.pcAt 23)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 23 t)
    {σ : Type} {proj : State → CallViewW} {Resv : CallViewW → Nat → Prop}
    {C : CallContractW σ} {g : σ}
    (hppc : ∀ y, (proj y).pc = y.regs._PC) (hplr : ∀ y, (proj y).gpr 30 = y.regs.gpr[30])
    (hpsp : ∀ y, (proj y).sp = y.regs.SP_EL0)
    (hres : ∀ u, InstrCycle real invF (seeReset t) u → Resv (proj u) C.stack)
    (hpre : ∀ u, InstrCycle real invF (seeReset t) u → C.pre (proj u) g) :
    CallRule.BlEntryW (InstrCycle real invF) proj Resv (allocAt e) C g (seeReset t) := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, -, hsite, -⟩ := hR
  have htgt : IsaWitness.Forms.Impl.Forms.Branch.BL.target x25 (seeReset t).regs = allocAt e := by
    show t.regs._PC + _ = _
    rw [hpc, show e.pcAt 23 = e.pc0 + BitVec.ofNat 64 100 from rfl, BitVec.add_assoc]
    exact congrArg (e.pc0 + ·) (by decide +kernel)
  have hlow : (IsaWitness.Forms.Impl.Forms.Branch.BL.target x25 (seeReset t).regs).toNat <
      2 ^ 55 := by
    rw [htgt, allocAt_toNat e hok]
    have := e.pc0_bound hok
    have : codeLen = 228 := rfl
    omega
  have hal : SpAligned (proj (seeReset t)).toView := by
    show (proj (seeReset t)).sp.toNat % 16 = 0
    rw [hpsp]
    show t.regs.SP_EL0.toNat % 16 = 0
    rw [hInv.sp]
    show (e.sp - 64#64).toNat % 16 = 0
    have := hok.spAl
    have := hok.spLo
    bv_omega
  rw [← htgt]
  exact CallBlEntry.blEntryW_cycle I hI hppc hplr hpsp hCL hS4 hP hClean hDraws H H.ready.el0
    (words 23) hf (by decide +kernel) x25 enc_25 hsite hlow
    (fun u hu => kit_hend_of H hcs hWR hRS hu.1) hal hres hpre

end HM

end IsaWitness.Release.Function.IsCanonical.Main
