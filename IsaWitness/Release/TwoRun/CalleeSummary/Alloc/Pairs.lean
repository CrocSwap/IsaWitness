/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Tls
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.GAt
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Avoid0
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Avoid2
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Avoid5
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.HM4
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.RetF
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

open Push (rdv rdv_eq pbytes2_64 stp_byte sdv)

theorem hM0 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 0 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 1 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 0 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_0
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hcyc
  have hva : KitLdpPost.baseVal x0.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset x0 = e.sp - 32#64 := by
    have ho : IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset x0 =
        0xffffffffffffffe0#64 := by decide +kernel
    rw [ho]
    show s.regs.SP_EL0 + _ = _
    rw [hInv.sp]
    show e.sp + _ = _
    bv_omega
  have hna : KitMem.WriteNoAlias (seeReset s) (KitLdpPost.baseVal x0.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset x0)
      (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) := by
    rw [hva, pbytes2_64]; exact hInv.wna (e.sp - 32#64, 16) (by simp [Ent.stores])
  obtain ⟨hpc, hgt, hspt, hfr, hrb⟩ := Step.stpPreStepF I hI invF words Site hCL hS4 hP hClean
    hDraws 0 x0 s t (by decide +kernel) enc_0 rfl (by decide) (fun u h => h) hR hcyc
    hInv.rdd hna hcfg
  have hk := Step.stpPreKeep I hI invF words Site hCL hS4 hP hClean hDraws 0 x0 s t
    (by decide +kernel) enc_0 rfl (by decide) (fun u h => h) hR hcyc
  rw [hva] at hfr hrb
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ ?_ hk.2.2.2.2.1 hk.2.2.2.2.2 (fun q hq => ?_)
    (fun q hq hnf => by
      rw [hfr q hq (by rw [pbytes2_64]; exact hnf (e.sp - 32#64, 16) (by simp [Ent.stores])),
        Step.el0ReadByte_seeReset])⟩
  · rw [hgt, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), hInv.gpr]; rfl
  · rw [hspt, ite_eq_left_of_eq_true _ _ (eq_true (by decide)), hva]; rfl
  · show _ = Push.Ent.wr e.V (e.sp - 32#64) 16 (Push.Ent.le (e.g0[30] ++ e.g0[29])) q
    unfold Push.Ent.wr
    by_cases h : (q - (e.sp - 32#64)).toNat < 16
    · simp only [h, ↓reduceIte]
      have hq' : q = e.sp - 32#64 + BitVec.ofNat 64 (q - (e.sp - 32#64)).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        bv_omega
      conv => lhs; rw [hq']
      rw [hrb _ (by rw [pbytes2_64]; exact h), stp_byte _ _ _ h, sdv _ _ (by decide),
        sdv _ _ (by decide), hInv.gpr]
      rfl
    · simp only [h, ↓reduceIte]
      rw [hfr q hq.low (fun hf => h ((Push.Ent.lt_iff_inFoot (by decide)).mpr
        (e.inFootX_of_inFoot hok (r := (e.sp - 32#64, 16)) (by simp [Ent.stores]) hq
          (by rw [← pbytes2_64]; exact hf)))), hInv.view q hq]
      rfl

theorem hM10 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 10 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 11 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 10 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_10
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hcyc
  obtain ⟨hpc, hgt, hkV, hrd⟩ := Step.ldpStepR I hI invF words Site hCL hS4 hP hClean hDraws 10
    x10 (fun u => rdv 8 u (KitLdpPost.baseVal 10#5 u.regs))
    (fun u => rdv 8 u (KitLdpPost.baseVal 10#5 u.regs + 8#64)) s t (by decide +kernel) enc_10 rfl
    (by decide) (by decide) (by decide) (by decide) (fun u h => h) hR hcyc hInv.rdd hcfg
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ (by rw [hkV.1.1, hInv.sp]; rfl)
    hkV.2.2.2.2.1 hkV.2.2.2.2.2 (fun q hq => ?_)
    (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset])⟩
  · rw [hgt, hInv.gpr]
    have ha : KitLdpPost.baseVal 10#5 (seeReset s).regs = e.tls + 32#64 := by
      rw [Step.baseVal_rd64 (by decide)]
      show s.regs.gpr[10] = _
      rw [hInv.gpr, e.g10_10]
    rw [ha]
    have hv : ∀ i < 16, KitMem.Untagged (e.tls + 32#64 + BitVec.ofNat 64 i) := by
      intro i hi
      apply KitMem.Untagged.of_lt
      have := hok.tlsLo
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have h1 : rdv 8 (seeReset s) (e.tls + 32#64) = e.counter := by
      apply rdv_eq
      intro j hj
      rw [hInv.view _ (hv j (by omega))]
      exact hok.pairLo j hj
    have h2 : rdv 8 (seeReset s) (e.tls + 32#64 + 8#64) = e.heap := by
      apply rdv_eq
      intro j hj
      rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
      · exact hok.pairHi j hj
      · have := hok.tlsLo
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
    rw [h1, h2]
    rfl
  · rw [hrd q hq.low, hInv.view q hq]
    rfl

theorem hM25 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 25 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 26 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 25 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_25
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hcyc
  obtain ⟨hpc, hgt, hspt, hrd⟩ := Step.ldpPostStepR I hI invF words Site hCL hS4 hP hClean
    hDraws 25 x25 (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs))
    (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 8#64)) s t (by decide +kernel) enc_25
    rfl (by decide) (by decide) (by decide) (by decide) (fun u h => h) hR hcyc hInv.rdd hcfg
  have hk := Step.ldpPostKeep I hI invF words Site hCL hS4 hP hClean hDraws 25 x25
    (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs))
    (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 8#64)) s t (by decide +kernel) enc_25
    rfl (by decide) (by decide) (fun u h => h) hR hcyc
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ ?_ hk.2.2.2.2.1 hk.2.2.2.2.2 (fun q hq => ?_)
    (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset])⟩
  · rw [hgt, ite_eq_left_of_eq_true _ _ (eq_true (by decide)), hInv.gpr]
    show ((e.gAt 25).setIfInBounds 29 (rdv 8 (seeReset s)
      (KitLdpPost.baseVal 31#5 (seeReset s).regs))).setIfInBounds 30
      (rdv 8 (seeReset s) (KitLdpPost.baseVal 31#5 (seeReset s).regs + 8#64)) = _
    have ha : KitLdpPost.baseVal 31#5 (seeReset s).regs = e.sp - 32#64 := hInv.sp
    rw [ha]
    have h1 : rdv 8 (seeReset s) (e.sp - 32#64) = e.g0[29] := by
      apply rdv_eq
      intro j hj
      rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
      · exact hok.fp j hj
      · have := hok.spLo
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
    have h2 : rdv 8 (seeReset s) (e.sp - 32#64 + 8#64) = e.g0[30] := by
      apply rdv_eq
      intro j hj
      rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
      · exact hok.lr j hj
      · have := hok.spLo
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
    rw [h1, h2]
    rfl
  · have ho : IsaWitness.Forms.Impl.Forms.LoadStore.LdpPost.offset x25 = 32#64 := by
      decide +kernel
    rw [hspt, ite_eq_left_of_eq_true _ _ (eq_true (by decide)), ho]
    show s.regs.SP_EL0 + 32#64 = _
    rw [hInv.sp]
    show e.sp - 32#64 + 32#64 = e.sp
    bv_omega
  · rw [hrd q hq.low, hInv.view q hq]
    rfl

theorem hM26 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 26 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = e.g0[30] ∧ Inv e s0 27 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨hpc, hgt, hkV, sExec, ⟨sF, drawn, reach⟩, hm⟩ :=
    Step.retStepF I hI invF words Site hCL hS4 hP hClean hDraws 26 x26 s t (by decide +kernel)
      enc_26 rfl (fun u h => h) hR hcyc
  obtain ⟨_, _, H, -⟩ := id hR
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 26 s hR
  have hav' : FormAvoidsOkPL @scallPT userPcall invF
      IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid (words 26) := hav_26
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hcyc
  refine ⟨?_, Inv.next hok hInv B raw hcyc (by rw [hgt, hInv.gpr]; rfl)
    (by rw [hkV.1.1, hInv.sp]; simp [Ent.spAt]) hkV.2.2.2.2.1 hkV.2.2.2.2.2 (fun q hq => ?_)
    (fun q _ _ => by
      rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, Step.el0ReadByte_seeReset])⟩
  · rw [hpc, hInv.gpr]
    exact e.g26_30
  · rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, hInv.view q hq]
    rfl


end HM

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
