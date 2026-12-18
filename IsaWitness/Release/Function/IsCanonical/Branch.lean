/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.RegCycle
public import IsaWitness.Release.Function.IsCanonical.Avoid2
/-!
# `Release.Function.IsCanonical.Branch`: the early exit's `b.eq` and `ret` (D2496 Ph1)

Step 12, `b.eq` (+12): the invariant's condition (`Inv.ne`) makes it fall through to PC + 4.
Step 14, `ret`: to `X30`, the entry's return address.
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
open Push (rdv rdv_eq)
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

/-- **Trace step 12** (`b.eq`, not taken). -/
theorem hM12 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (pc : s.regs._PC = e.pc0 + 48#64)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 12 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 13 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have htg : IsaWitness.Forms.Impl.Forms.Branch.Cond.target x12.imm19 s.regs =
      e.pc0 + BitVec.ofNat 64 60 := by
    show s.regs._PC + _ = _
    rw [pc, BitVec.add_assoc]
    exact congrArg (e.pc0 + ·) (by decide +kernel)
  have low : (IsaWitness.Forms.Impl.Forms.Branch.Cond.target x12.imm19 s.regs).toNat < 2 ^ 55 := by
    rw [htg, e.pc0_add_toNat hok (by decide)]
    have := e.pc0_bound hok; have : codeLen = 228 := rfl; omega
  obtain ⟨hpc, hgt, hkV, sExec, ⟨sF, drawn, reach⟩, hm⟩ :=
    Step.bcondStepF I hI invF words Site hCL hS4 hP hClean hDraws 12 x12 s t (by decide +kernel)
      enc_12 (fun u h => h) low hR hcyc
  obtain ⟨_, _, H, -⟩ := id hR
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 12 s hR
  have raw := raw_of B (SvebM1b.formAvoidsOkPL_append_left hav_12) hcyc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hcyc
  refine ⟨?_, Inv.next hok hInv B raw hcyc (by rw [hgt, hInv.gpr]; rfl)
    (by rw [hkV.1.1, hInv.sp]; rfl) hkV.2.2.2.2.1 hkV.2.2.2.2.2 (fun q hq => ?_)
    (fun q _ _ => by
      rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, Step.el0ReadByte_seeReset])
    (fun h => absurd h (by decide))⟩
  · rw [hpc, show x12.cond = 0#4 from rfl, hInv.ne rfl]
    rfl
  · rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, hInv.view q hq]
    rfl

/-- **Trace step 14** (`ret`). -/
theorem hM14 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 14 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = e.g0[30] ∧ Inv e s0 15 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨hpc, hgt, hkV, sExec, ⟨sF, drawn, reach⟩, hm⟩ :=
    Step.retStepF I hI invF words Site hCL hS4 hP hClean hDraws 14 x14 s t (by decide +kernel)
      enc_14 rfl (fun u h => h) hR hcyc
  obtain ⟨_, _, H, -⟩ := id hR
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 14 s hR
  have hav' : FormAvoidsOkPL @scallPT userPcall invF
      IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid (words 14) := hav_14
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hcyc
  refine ⟨?_, Inv.next hok hInv B raw hcyc (by rw [hgt, hInv.gpr]; rfl)
    (by rw [hkV.1.1, hInv.sp]; rfl) hkV.2.2.2.2.1 hkV.2.2.2.2.2 (fun q hq => ?_)
    (fun q _ _ => by
      rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, Step.el0ReadByte_seeReset])
    (fun h => absurd h (by decide))⟩
  · rw [hpc, hInv.gpr]
    exact e.g14_30
  · rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, hInv.view q hq]
    rfl

end HM

end IsaWitness.Release.Function.IsCanonical
