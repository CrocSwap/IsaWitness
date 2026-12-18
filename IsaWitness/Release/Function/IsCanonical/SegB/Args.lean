/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.SegB.LessSite
public import IsaWitness.Release.Function.IsCanonical.Card.St
public import IsaWitness.Release.Function.IsCanonical.SegB.Readback
/-! BL 35 carries the fresh block and the persistent modulus to the comparison. -/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.Function.IsCanonical.SegB
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (raw_of)
set_option linter.unusedSectionVars false
set_option autoImplicit false


open IsaWitness.Std.Cycle.Call IsaWitness.Std.UserView.Abi
open IsaWitness.Release.Export.UserCallView (userCallView)

private theorem modulusLimb (e : Ent) (v : View) (w : VA)
    (hv : ∀ x, KitMem.Untagged x → v.mem x = e.viewAt 9 x)
    (hlo : e.nv.toNat + 40 ≤ 2 ^ 55)
    (hout : ∀ j < 40, ¬ e.foot (addr e.nv j))
    (n : Nat) (hn : n ≤ 32) (hr : e.Reads (addr e.nv n) w) :
    readLE v (addr e.nv n) 8 = some w.toNat := by
  apply readLimb
  intro i hi
  have hu : KitMem.Untagged (addr (addr e.nv n) i) := by
    apply KitMem.Untagged.of_lt
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have ha : addr (addr e.nv n) i = addr e.nv (n + i) := by
    unfold addr
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  refine (hv _ hu).trans ((e.viewAt_out 9 ?_).trans (hr i hi))
  rw [ha]
  exact hout _ (by omega)

private theorem gprBL {u : State} {g : Vector (BitVec 64) 31} {lr : VA}
    (h : u.regs.gpr = g.set 30 lr (by decide)) (i : Fin 31) (hi : i.val ≠ 30) :
    (userCallView u).gpr i = g[i] := by
  show u.regs.gpr[i] = _
  rw [h]
  apply Vector.getElem_set_ne
  exact Ne.symm hi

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


theorem lessArgs (e : Ent) (hok : e.Ok) (s0 t u : State) (hpc : t.regs._PC = e.pcAt 9)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 9 t)
    (hc : InstrCycle real invF (seeReset t) u)
    (b0 b1 b2 b3 : VA) (hlo : e.nv.toNat + 40 ≤ 2 ^ 55)
    (hout : ∀ j < 40, ¬ e.foot (addr e.nv j))
    (h0 : e.Reads (addr e.nv 8) b0)
    (h1 : e.Reads (addr e.nv 16) b1)
    (h2 : e.Reads (addr e.nv 24) b2)
    (h3 : e.Reads (addr e.nv 32) b3)
    : (userCallView u).gpr 0 = e.blk ∧ (userCallView u).gpr 1 = e.nv ∧
      (userCallView u).gpr 19 = e.blk ∧
      readLE (userCallView u).toView e.blk 8 = some e.hdr.toNat ∧
      readLE (userCallView u).toView (addr e.blk 8) 8 = some e.g0[20].toNat ∧
      readLE (userCallView u).toView (addr e.blk 16) 8 = some e.g0[21].toNat ∧
      readLE (userCallView u).toView (addr e.blk 24) 8 = some e.g0[22].toNat ∧
      readLE (userCallView u).toView (addr e.blk 32) 8 = some e.g0[23].toNat ∧
      readLE (userCallView u).toView (addr e.nv 8) 8 = some b0.toNat ∧
      readLE (userCallView u).toView (addr e.nv 16) 8 = some b1.toNat ∧
      readLE (userCallView u).toView (addr e.nv 24) 8 = some b2.toNat ∧
      readLE (userCallView u).toView (addr e.nv 32) 8 = some b3.toNat := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, -, hsite, -⟩ := id hR
  have htgt : IsaWitness.Forms.Impl.Forms.Branch.BL.target x35 (seeReset t).regs = lessAt e := by
    show t.regs._PC + _ = _
    rw [hpc, show e.pcAt 9 = e.pc0 + BitVec.ofNat 64 140 from rfl, BitVec.add_assoc]
    exact congrArg (e.pc0 + ·) (by decide +kernel)
  have hlow : (IsaWitness.Forms.Impl.Forms.Branch.BL.target x35 (seeReset t).regs).toNat <
      2 ^ 55 := by
    rw [htgt, lessAt_toNat e hok]
    have := e.pc0_bound hok
    have : codeLen = 228 := rfl
    omega
  have hend := kit_hend_of (w := words 9) H hcs hWR hRS hc.1
  obtain ⟨-, hg, -, sExec, ⟨sF, drawn, reach⟩, hm⟩ :=
    KitBranch.bl_gpr_K I hI hCL hS4 hP hClean hDraws H hc H.ready.el0
      (words 9) hf (by decide +kernel) x35 enc_35 hsite hlow hend
  obtain ⟨_, _, _, B⟩ := start_of_ready I hI invF words Site 9 t hR
  have raw := raw_of B (SvebM1b.formAvoidsOkPL_append_left hav_35) hc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hc
  have hv : ∀ x, KitMem.Untagged x → (userCallView u).toView.mem x = e.viewAt 9 x :=
    fun x hx => (Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg x).trans (hInv.view x hx)
  have hg' : u.regs.gpr = (e.gAt 9).set 30 (t.regs._PC + 4#64) (by decide) := by
    rw [← hInv.gpr]
    exact hg
  obtain ⟨hh, r0, r1, r2, r3⟩ := blockRead e hok _ hv
  refine ⟨?_, ?_, ?_, hh, r0, r1, r2, r3,
    modulusLimb e _ _ hv hlo hout 8 (by decide) h0,
    modulusLimb e _ _ hv hlo hout 16 (by decide) h1,
    modulusLimb e _ _ hv hlo hout 24 (by decide) h2,
    modulusLimb e _ _ hv hlo hout 32 (by decide) h3⟩
  · exact (gprBL hg' ⟨0, by decide⟩ (by decide)).trans e.g9_0
  · exact (gprBL hg' ⟨1, by decide⟩ (by decide)).trans e.g9_1
  · exact (gprBL hg' ⟨19, by decide⟩ (by decide)).trans e.g9_19

end HM
end IsaWitness.Release.Function.IsCanonical.SegB
