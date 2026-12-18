/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Tail.RegCycle
public import IsaWitness.Release.Function.IsCanonical.Avoid9
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Flags
public import IsaWitness.Release.Function.IsCanonical.Orr
public import IsaWitness.Release.Export.KitL1Bits
public import IsaWitness.Release.Export.KitL1Prog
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




private theorem ne_true (p : ProcState) (h : p.Z = 0#1) :
    IsaWitness.Forms.Impl.Forms.Conditional.holds 1#4 p = true := by
  rw [KitL1.holds_nzcv, h]
  rcases Push.bit1_cases p.N with hn | hn <;> rcases Push.bit1_cases p.C with hc | hc <;>
    rcases Push.bit1_cases p.V with hv | hv <;> rw [hn, hc, hv] <;> decide

private theorem selected (e : Ent) (s : State) (hel : s.regs.PSTATE.EL = 0#2)
    (hz : s.regs.PSTATE.Z = e.z) :
    KitL1.selectU true false (IsaWitness.Forms.Impl.Forms.Conditional.Csinc.operands x47)
      (projRegs s) = e.result := by
  rw [KitL1.selectU_val, KitL1.holdsU_eq _ _ hel]
  simp only [x47, IsaWitness.Forms.Impl.Forms.Conditional.Csinc.operands, KitL1.rd32G,
    show (31#5 : BitVec 5).toNat = 31 from rfl, ↓reduceIte, KitL1.alter_csinc]
  unfold Ent.result
  by_cases h : e.g0[20] = 1#64
  · have hz1 : s.regs.PSTATE.Z = 1#1 := by rw [hz, Ent.z, h]; rfl
    rw [DecRef.ne_false_of_flags _ hz1, ite_eq_left h]
    rfl
  · have hz0 : s.regs.PSTATE.Z = 0#1 := by
      have hne : e.g0[20] - 1#64 ≠ 0#64 := by bv_omega
      rw [hz, Ent.z, beq_eq_false_iff_ne.mpr hne]; rfl
    rw [ne_true _ hz0, ite_eq_right h]
    rfl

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

open IsaWitness.Forms.Impl.Forms.Conditional

theorem hM2 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 2 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 3 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨_, _, H, hcs, hWR, hRS, hf, hel, site, -⟩ := id hR
  have hend := kit_hend_of (w := words 2) H hcs hWR hRS hcyc.1
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, -, pc, hm, hg, -, sp, -, -, -, tls, ro⟩ :=
    KitL1.condSel_user I hI hCL hS4 hP hClean hDraws H hcyc hel (words 2) hf _
      Csinc.data rfl (by decide +kernel) Csinc.form.seeIndex [] true false
      (Csinc.operands x47) x47 enc_47
      (KitL1.selShape_cases true false Csinc.operands _ [] x47 real)
      (site Csinc.form.seeIndex) hend
  obtain ⟨_, _, _, B⟩ := start_of_ready I hI invF words Site 2 s hR
  have raw := raw_of B (SvebM1b.formAvoidsOkPL_append_left hav_47) hcyc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hcyc
  refine ⟨pc, Inv.next hok hInv B raw hcyc ?_ (sp.trans hInv.sp) tls ro (fun q hq => ?_)
    (fun q _ _ => by
      rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, Step.el0ReadByte_seeReset])
    (fun h => absurd h (by decide))⟩
  · rw [hg, selected e _ hel (hInv.ne rfl)]
    exact congrArg (fun g : Vector (BitVec 64) 31 => g.setIfInBounds 0 e.result) hInv.gpr
  · rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, hInv.view q hq]
    rfl

end HM
end IsaWitness.Release.Function.IsCanonical.Tail
