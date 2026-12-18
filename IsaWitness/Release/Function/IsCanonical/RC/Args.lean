/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.RC.FreeCall
public import IsaWitness.Release.Function.IsCanonical.Card.St

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.Function.IsCanonical.RC
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (raw_of)
set_option linter.unusedSectionVars false
set_option autoImplicit false


open IsaWitness.Std.Cycle.Call IsaWitness.Std.UserView.Abi
open IsaWitness.Release.Export.UserCallView (userCallView)

private theorem gprBL {u : State} {g : Vector (BitVec 64) 31} {lr : VA}
    (h : u.regs.gpr = g.set 30 lr (by decide)) (i : Fin 31) (hi : i.val ≠ 30) :
    (userCallView u).gpr i = g[i] := by
  show u.regs.gpr[i] = _
  rw [h]
  apply Vector.getElem_set_ne
  exact Ne.symm hi

private theorem h0 (e : Ent) : (e.gAt 5)[0] = e.blk := by simp [Ent.gAt, Ent.stepG]
private theorem h19 (e : Ent) : (e.gAt 5)[19] = e.blk := by simp [Ent.gAt, Ent.stepG, Ent.blk]
theorem g5_20 (e : Ent) : (e.gAt 5)[20] = e.g0[0] := by simp [Ent.gAt, Ent.stepG]

theorem g5_saved (e : Ent) (i : Nat) (lo : 24 ≤ i) (hi : i ≤ 28) :
    (e.gAt 5)[i] = e.g0[i] := by
  simp (disch := omega) only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds, ite_eq_right]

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


theorem freeArgs (e : Ent) (hok : e.Ok) (s0 t u : State) (hpc : t.regs._PC = e.pcAt 5)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 5 t)
    (hc : InstrCycle real invF (seeReset t) u)
    (hfree : e.b.toNat + 0x2e535c < 2 ^ 55) :
    (userCallView u).gpr 0 = e.blk ∧ (userCallView u).gpr 19 = e.blk ∧
    (userCallView u).gpr 20 = e.g0[0] ∧
    (∀ x, KitMem.Untagged x → (userCallView u).toView.mem x = e.V x) := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, -, hsite, -⟩ := id hR
  have htgt : IsaWitness.Forms.Impl.Forms.Branch.BL.target x41 (seeReset t).regs = freeAt e := by
    show t.regs._PC + _ = _
    rw [hpc, show e.pcAt 5 = e.pc0 + BitVec.ofNat 64 164 from rfl, BitVec.add_assoc]
    exact congrArg (e.pc0 + ·) (by decide +kernel)
  have hlow : (IsaWitness.Forms.Impl.Forms.Branch.BL.target x41 (seeReset t).regs).toNat <
      2 ^ 55 := by
    rw [htgt, freeAt_toNat e hok]
    have := e.pc0_bound hok
    have : codeLen = 228 := rfl
    omega
  have hend := kit_hend_of (w := words 5) H hcs hWR hRS hc.1
  obtain ⟨-, hg, -, sExec, ⟨sF, drawn, reach⟩, hm⟩ :=
    KitBranch.bl_gpr_K I hI hCL hS4 hP hClean hDraws H hc H.ready.el0
      (words 5) hf (by decide +kernel) x41 enc_41 hsite hlow hend
  obtain ⟨_, _, _, B⟩ := start_of_ready I hI invF words Site 5 t hR
  have raw := raw_of B (SvebM1b.formAvoidsOkPL_append_left hav_41) hc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hc
  have hv : ∀ x, KitMem.Untagged x → (userCallView u).toView.mem x = e.viewAt 5 x :=
    fun x hx => (Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg x).trans (hInv.view x hx)
  have hg' : u.regs.gpr = (e.gAt 5).set 30 (t.regs._PC + 4#64) (by decide) := by
    rw [← hInv.gpr]
    exact hg
  exact ⟨(gprBL hg' ⟨0, by decide⟩ (by decide)).trans (h0 e),
    (gprBL hg' ⟨19, by decide⟩ (by decide)).trans (h19 e),
    (gprBL hg' ⟨20, by decide⟩ (by decide)).trans (g5_20 e), hv⟩

end HM
end IsaWitness.Release.Function.IsCanonical.RC
