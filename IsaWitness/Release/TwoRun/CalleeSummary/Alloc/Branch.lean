/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Tls
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Avoid3
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.GAt
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Branch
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
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

open IsaWitness.Release.Export.KitBranch

theorem hM16 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (pc : s.regs._PC = e.pc0 + 64#64)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 16 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 17 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 16 s hR
  have raw := raw_of B (formAvoidsOkPL_append_left hav_16) hcyc
  obtain ⟨-, -, -, cfg⟩ := Inv.hops B raw hcyc
  obtain ⟨_, _, H, hcs, hWR, hRS, hf, hel, hs, -⟩ := hR
  have hend := kit_hend_of (w := words 16) H hcs hWR hRS hcyc.1
  have htg : IsaWitness.Forms.Impl.Forms.Branch.Compare.target x16.imm19 s.regs =
      e.pc0 + BitVec.ofNat 64 108 := by
    show s.regs._PC + _ = _
    rw [pc, BitVec.add_assoc]
    exact congrArg (e.pc0 + ·) (by decide +kernel)
  have low : (IsaWitness.Forms.Impl.Forms.Branch.Compare.target x16.imm19 s.regs).toNat <
      2 ^ 55 := by
    rw [htg, e.pc0_add_toNat hok (by decide)]
    have := e.pc0_bound hok; have : codeLen = 132 := rfl; omega
  obtain ⟨hp, hg, -, sx, ⟨sf, dr, reach⟩, hm⟩ :=
    cbz_gpr_K I hI hCL hS4 hP hClean hDraws H hcyc hel (words 16) hf (by decide +kernel)
      x16 enc_16 (hs _) low hend
  have hu := cbz_userV1_K I hI hCL hS4 hP hClean hDraws H hcyc hel (words 16) hf
    (by decide +kernel) x16 enc_16 (hs _) hend
  refine ⟨?_, Inv.next hok hInv B raw hcyc (hg.trans hInv.gpr)
    (hu.1.1.trans hInv.sp) hu.2.2.2.2.1 hu.2.2.2.2.2 (fun q hq => ?_)
    (fun q _ _ => by
      rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm cfg q, Step.el0ReadByte_seeReset])⟩
  · rw [hp, ite_eq_right]
    · rfl
    change ¬ (s.regs.gpr[0] == 0#64) = true
    rw [hInv.gpr, e.g16_0, beq_iff_eq]
    exact hok.warm
  · rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm cfg q, hInv.view q hq]
    rfl

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
