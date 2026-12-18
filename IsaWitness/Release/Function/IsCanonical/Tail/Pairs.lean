/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Tail.Load
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.PairCycle
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.LdpOffF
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


theorem hM3 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 3 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 4 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 3 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_48
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hcyc
  obtain ⟨hpc, hgt, hkV, hrd⟩ := Step.ldpStepRB I hI invF words Site hCL hS4 hP hClean hDraws 3
    x48 (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 48#64))
    (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 48#64 + 8#64)) s t (by decide +kernel)
    enc_48
        rfl
    (by decide) (by decide) (by decide) (fun u h => h) hR hcyc hInv.rdd hcfg
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ (by rw [hkV.1.1, hInv.sp]; rfl)
    hkV.2.2.2.2.1 hkV.2.2.2.2.2 (fun q hq => ?_)
    (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset]) (fun h => absurd h (by decide))⟩
  · rw [hgt, hInv.gpr]
    have ha : KitLdpPost.baseVal 31#5 (seeReset s).regs = e.sp := hInv.sp
    have l : rdv 8 (seeReset s) (e.sp + 48#64) = e.saved[20] :=
      rdv_eq (hInv.slot hok 48 (by decide) _ hok.r20)
    have h : rdv 8 (seeReset s) (e.sp + 56#64) = e.saved[19] :=
      rdv_eq (hInv.slot hok 56 (by decide) _ hok.r19)
    rw [ha, l, show e.sp + 48#64 + 8#64 = e.sp + 56#64 by rw [BitVec.add_assoc]; rfl, h]
    rfl
  · rw [hrd q hq.low, hInv.view q hq]
    rfl

theorem hM5 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 5 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 6 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 5 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_50
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hcyc
  obtain ⟨hpc, hgt, hkV, hrd⟩ := Step.ldpStepRB I hI invF words Site hCL hS4 hP hClean hDraws 5
    x50 (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 32#64))
    (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 32#64 + 8#64)) s t (by decide +kernel)
    enc_50
        rfl
    (by decide) (by decide) (by decide) (fun u h => h) hR hcyc hInv.rdd hcfg
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ (by rw [hkV.1.1, hInv.sp]; rfl)
    hkV.2.2.2.2.1 hkV.2.2.2.2.2 (fun q hq => ?_)
    (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset]) (fun h => absurd h (by decide))⟩
  · rw [hgt, hInv.gpr]
    have ha : KitLdpPost.baseVal 31#5 (seeReset s).regs = e.sp := hInv.sp
    have l : rdv 8 (seeReset s) (e.sp + 32#64) = e.saved[22] :=
      rdv_eq (hInv.slot hok 32 (by decide) _ hok.r22)
    have h : rdv 8 (seeReset s) (e.sp + 40#64) = e.saved[21] :=
      rdv_eq (hInv.slot hok 40 (by decide) _ hok.r21)
    rw [ha, l, show e.sp + 32#64 + 8#64 = e.sp + 40#64 by rw [BitVec.add_assoc]; rfl, h]
    rfl
  · rw [hrd q hq.low, hInv.view q hq]
    rfl

theorem hM6 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 6 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 7 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 6 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_51
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hcyc
  obtain ⟨hpc, hgt, hspt, hrd⟩ := Step.ldpPostStepR I hI invF words Site hCL hS4 hP hClean
    hDraws 6 x51 (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs))
    (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 8#64)) s t (by decide +kernel) enc_51
    rfl (by decide) (by decide) (by decide) (by decide) (fun u h => h) hR hcyc hInv.rdd hcfg
  have hk := Step.ldpPostKeep I hI invF words Site hCL hS4 hP hClean hDraws 6 x51
    (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs))
    (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 8#64)) s t (by decide +kernel) enc_51
    rfl (by decide) (by decide) (fun u h => h) hR hcyc
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ ?_ hk.2.2.2.2.1 hk.2.2.2.2.2
    (fun q hq => ?_) (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset])
    (fun h => absurd h (by decide))⟩
  · rw [hgt, ite_eq_left_of_eq_true _ _ (eq_true (by decide)), hInv.gpr]
    have ha : KitLdpPost.baseVal 31#5 (seeReset s).regs = e.sp := hInv.sp
    have l : rdv 8 (seeReset s) e.sp = e.saved[29] := by
      have h := hInv.slot hok 0 (by decide) e.saved[29]
        (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hok.r29)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
      exact rdv_eq h
    have h : rdv 8 (seeReset s) (e.sp + 8#64) = e.saved[30] :=
      rdv_eq (hInv.slot hok 8 (by decide) _ hok.r30)
    rw [ha, l, h]
    rfl
  · have ho : IsaWitness.Forms.Impl.Forms.LoadStore.LdpPost.offset x51 = 64#64 := by decide +kernel
    rw [hspt, ite_eq_left_of_eq_true _ _ (eq_true (by decide)), ho]
    show s.regs.SP_EL0 + 64#64 = _
    rw [hInv.sp]
    rfl
  · rw [hrd q hq.low, hInv.view q hq]
    rfl

end HM
end IsaWitness.Release.Function.IsCanonical.Tail
