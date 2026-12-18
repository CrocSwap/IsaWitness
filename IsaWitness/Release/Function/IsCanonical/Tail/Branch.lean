/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Tail.RegCycle
public import IsaWitness.Release.Function.IsCanonical.Avoid9
public import IsaWitness.Release.Function.IsCanonical.Avoid11
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.RetF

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

omit I hI hCL hS4 hP hClean hDraws in
theorem lr (e : Ent) : (e.gAt 7)[30] = e.saved[30] := by
  simp [Ent.gAt, Ent.stepG]

theorem hM0 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (pc : s.regs._PC = e.pcAt 0)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 0 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = e.pcAt 1 ∧ Inv e s0 1 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have htg : IsaWitness.Forms.Impl.Forms.Branch.B.target x42 s.regs =
      e.pc0 + BitVec.ofNat 64 184 := by
    show s.regs._PC + _ = _
    rw [pc, show e.pcAt 0 = e.pc0 + 168#64 from rfl, BitVec.add_assoc]
    exact congrArg (e.pc0 + ·) (by decide +kernel)
  have low : (IsaWitness.Forms.Impl.Forms.Branch.B.target x42 s.regs).toNat < 2 ^ 55 := by
    rw [htg, e.pc0_add_toNat hok (by decide)]
    have := e.pc0_bound hok; have : codeLen = 228 := rfl; omega
  obtain ⟨_, _, H, hcs, hWR, hRS, hf, hel, site, -⟩ := id hR
  have hend := kit_hend_of (w := words 0) H hcs hWR hRS hcyc.1
  obtain ⟨hpc, hgt, -, sExec, ⟨sF, drawn, reach⟩, hm⟩ :=
    KitBranch.b_gpr_K I hI hCL hS4 hP hClean hDraws H hcyc hel (words 0) hf
      (by decide +kernel) x42 enc_42 site low hend
  have hkV := KitBranch.b_userV1_K I hI hCL hS4 hP hClean hDraws H hcyc hel (words 0) hf
    (by decide +kernel) x42 enc_42 site hend
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 0 s hR
  have raw := raw_of B (SvebM1b.formAvoidsOkPL_append_left hav_42) hcyc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hcyc
  refine ⟨?_, Inv.next hok hInv B raw hcyc (hgt.trans hInv.gpr)
    (hkV.1.1.trans hInv.sp) hkV.2.2.2.2.1 hkV.2.2.2.2.2 (fun q hq => ?_)
    (fun q _ _ => by
      rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, Step.el0ReadByte_seeReset])
    (fun h => absurd h (by decide))⟩
  · exact hpc.trans htg
  · rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, hInv.view q hq]
    rfl

theorem hM7 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 7 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = e.saved[30] ∧ Inv e s0 8 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨hpc, hgt, hkV, sExec, ⟨sF, drawn, reach⟩, hm⟩ :=
    Step.retStepF I hI invF words Site hCL hS4 hP hClean hDraws 7 x52 s t (by decide +kernel)
      enc_52 rfl (fun u h => h) hR hcyc
  obtain ⟨_, _, H, -⟩ := id hR
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 7 s hR
  have hav' : FormAvoidsOkPL @scallPT userPcall invF
      IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid (words 7) := hav_52
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hcyc
  refine ⟨?_, Inv.next hok hInv B raw hcyc (by rw [hgt, hInv.gpr]; rfl)
    (by rw [hkV.1.1, hInv.sp]; rfl) hkV.2.2.2.2.1 hkV.2.2.2.2.2 (fun q hq => ?_)
    (fun q _ _ => by
      rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, Step.el0ReadByte_seeReset])
    (fun h => absurd h (by decide))⟩
  · rw [hpc, hInv.gpr]
    exact lr e
  · rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, hInv.view q hq]
    rfl

end HM

end IsaWitness.Release.Function.IsCanonical.Tail
