/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.SegB.RegCycle
public import IsaWitness.Release.Function.IsCanonical.Avoid5
public import IsaWitness.Release.Function.IsCanonical.Avoid6
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.HM4
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.StpOffF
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


open IsaWitness.Std.Translate
open Push (pbytes2_64 stp_byte sdv)
private theorem pbytes2_32 : IsaWitness.Forms.Impl.LdstKit.pbytes2 32 = 8 := by decide

private theorem sdw (r : Regs) (Rt : BitVec 5) (hRt : Rt.toNat < 31) :
    IsaWitness.Forms.Impl.LdstKit.storeData 32 Rt r = (r.gpr[Rt.toNat]'hRt).setWidth 32 := by
  have h31 : Rt.toNat ≠ 31 := by omega
  simp [IsaWitness.Forms.Impl.LdstKit.storeData, h31, hRt]
  rfl

private theorem stp_byteW (d1 d2 : BitVec 32) (j : Nat) (hj : j < 8) :
    (KitStp.stpLEW d1 d2).extractLsb' (8 * j) 8 = Push.Ent.le (d2 ++ d1) j := by
  have hlo : ∀ k < 32, (KitStp.stpLEW d1 d2).getLsbD k = d1.getLsbD k := fun k hk => by
    have := congrArg (fun v => BitVec.getLsbD v k) (KitStp.stpLEW_lo d1 d2)
    simpa [BitVec.getLsbD_extractLsb', hk] using this
  have hhi : ∀ k < 32, (KitStp.stpLEW d1 d2).getLsbD (32 + k) = d2.getLsbD k := fun k hk => by
    have := congrArg (fun v => BitVec.getLsbD v k) (KitStp.stpLEW_hi d1 d2)
    simpa [BitVec.getLsbD_extractLsb', hk] using this
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Push.Ent.le, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_append]
  by_cases h : 8 * j + i < 32
  · rw [hlo _ h]; simp [h]
  · have := hhi (8 * j + i - 32) (by omega)
    rw [show 32 + (8 * j + i - 32) = 8 * j + i by omega] at this
    rw [this]; simp [h]

private theorem viewWrite {e : Ent} {s0 s t : State} {k n : Nat} {a : BitVec 64}
    (hok : e.Ok) (hi : Inv e s0 k s) (hm : (a,n) ∈ e.stores) (hn : n ≤ 2^64)
    (f : Nat → BitVec 8)
    (hr : ∀ j < n, el0ReadByte? t (a + BitVec.ofNat 64 j) = some (f j))
    (hf : ∀ q : BitVec 64, q.getLsbD 55 = false → ¬ KitMem.InFoot a n q →
      el0ReadByte? t q = el0ReadByte? (seeReset s) q)
    (q : BitVec 64) (hq : KitMem.Untagged q) :
    el0ReadByte? t q = Push.Ent.wr (e.viewAt k) a n f q := by
  unfold Push.Ent.wr
  split
  · rename_i h
    conv => lhs; rw [show q = a + BitVec.ofNat 64 (q - a).toNat by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega]
    exact hr _ h
  · rename_i h
    exact (hf q hq.low (fun hqf => h ((Push.Ent.lt_iff_inFoot hn).mpr
      (e.inFootX_of_inFoot hok hm hq hqf)))).trans (hi.view q hq)

set_option maxHeartbeats 250000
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

theorem hM0 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 0 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 1 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 0 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_26
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hcyc
  have hva : KitLdpPost.baseVal x26.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x26 = e.blk + 8#64 := by
    have ho : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x26 = 8#64 := by
      decide +kernel
    rw [ho]
    rw [Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[0] + 8#64 = _
    rw [hInv.gpr, e.g0_0]
  have hna : KitMem.WriteNoAlias (seeReset s) (KitLdpPost.baseVal x26.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x26)
      (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) := by
    rw [hva, pbytes2_64]; exact hInv.wna (e.blk + 8#64, 16) (List.Mem.head _)
  obtain ⟨hpc, hgt, hspt, hfr, hrb⟩ := Step.stpOffStepF I hI invF words Site hCL hS4 hP hClean
    hDraws 0 x26 s t (by decide +kernel) enc_26 rfl (by decide) (fun u h => h) hR hcyc
    hInv.rdd hna hcfg
  have hk := Step.stpOffKeep I hI invF words Site hCL hS4 hP hClean hDraws 0 x26 s t
    (by decide +kernel) enc_26 rfl (by decide) (fun u h => h) hR hcyc
  rw [hva] at hfr hrb
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ ?_ hk.2.2.2.2.1 hk.2.2.2.2.2 (fun q hq => ?_)
    (fun q hq hnf => by
      rw [hfr q hq (by rw [pbytes2_64]; exact hnf (e.blk + 8#64, 16) (List.Mem.head _)),
        Step.el0ReadByte_seeReset])⟩
  · exact hgt.trans (hInv.gpr.trans (by simp only [Ent.gAt, Ent.stepG]))
  · rw [hspt, hInv.sp]
  · show _ = Push.Ent.wr (e.viewAt 0) (e.blk + 8#64) 16 (Push.Ent.le (e.g0[21] ++ e.g0[20])) q
    have d1 : IsaWitness.Forms.Impl.LdstKit.storeData 64 x26.Rt s.regs = e.g0[20] := by
      exact (sdv s.regs 20#5 (by decide)).trans
          (congrArg (fun g : Vector (BitVec 64) 31 => g[20]) hInv.gpr)
    have d2 : IsaWitness.Forms.Impl.LdstKit.storeData 64 x26.Rt2 s.regs = e.g0[21] := by
      exact (sdv s.regs 21#5 (by decide)).trans
          (congrArg (fun g : Vector (BitVec 64) 31 => g[21]) hInv.gpr)
    rw [pbytes2_64] at hfr
    refine viewWrite hok hInv (a := e.blk + 8#64) (n := 16) (List.Mem.head _) (by decide)
      _ ?_ hfr q hq
    intro j hj
    rw [hrb j (by rw [pbytes2_64]; exact hj), stp_byte _ _ _ hj, d1, d2]

theorem hM6 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 6 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 7 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 6 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_32
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hcyc
  have hva : KitLdpPost.baseVal x32.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x32 = e.blk := by
    have ho : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x32 = 0#64 := by
      decide +kernel
    rw [ho]
    rw [Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[0] + 0#64 = _
    rw [hInv.gpr, e.g6_0, BitVec.add_zero]
  have hna : KitMem.WriteNoAlias (seeReset s) (KitLdpPost.baseVal x32.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x32)
      (IsaWitness.Forms.Impl.LdstKit.pbytes2 32) := by
    rw [hva, pbytes2_32]; exact hInv.wna (e.blk, 8) (List.Mem.tail _ (List.Mem.head _))
  obtain ⟨hpc, hgt, hspt, hfr, hrb⟩ := stpOffWStepF I hI invF words Site hCL hS4 hP hClean
    hDraws 6 x32 s t (by decide +kernel) enc_32 rfl (by decide) (fun u h => h) hR hcyc
    hInv.rdd hna hcfg
  have hk := stpOffWKeep I hI invF words Site hCL hS4 hP hClean hDraws 6 x32 s t
    (by decide +kernel) enc_32 rfl (by decide) (fun u h => h) hR hcyc
  rw [hva] at hfr hrb
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ ?_ hk.2.2.2.2.1 hk.2.2.2.2.2 (fun q hq => ?_)
    (fun q hq hnf => by
      rw [hfr q hq (by rw [pbytes2_32]; exact hnf (e.blk, 8) (List.Mem.tail _ (List.Mem.head _))),
        Step.el0ReadByte_seeReset])⟩
  · exact hgt.trans (hInv.gpr.trans (by simp only [Ent.gAt, Ent.stepG]))
  · rw [hspt, hInv.sp]
  · show _ = Push.Ent.wr (e.viewAt 6) (e.blk) 8 (Push.Ent.le e.hdr) q
    have d1 : IsaWitness.Forms.Impl.LdstKit.storeData 32 x32.Rt s.regs = 1#32 := by
      exact (sdw s.regs 8#5 (by decide)).trans (congrArg (BitVec.setWidth 32)
          ((congrArg (fun g : Vector (BitVec 64) 31 => g[8]) hInv.gpr).trans e.g6_8))
    have d2 : IsaWitness.Forms.Impl.LdstKit.storeData 32 x32.Rt2 s.regs = e.h.setWidth 32 := by
      exact (sdw s.regs 9#5 (by decide)).trans
          ((congrArg (BitVec.setWidth 32)
            ((congrArg (fun g : Vector (BitVec 64) 31 => g[9]) hInv.gpr).trans e.g6_9)).trans (by simp))
    rw [pbytes2_32] at hfr
    refine viewWrite hok hInv (a := e.blk) (n := 8) (List.Mem.tail _ (List.Mem.head _)) (by decide)
      _ ?_ hfr q hq
    intro j hj
    rw [hrb j (by rw [pbytes2_32]; exact hj), stp_byteW _ _ _ hj, d1, d2]
    rfl

theorem hM8 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 8 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 9 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 8 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_34
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hcyc
  have hva : KitLdpPost.baseVal x34.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x34 = e.blk + 24#64 := by
    have ho : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x34 = 24#64 := by
      decide +kernel
    rw [ho]
    rw [Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[0] + 24#64 = _
    rw [hInv.gpr, e.g8_0]
  have hna : KitMem.WriteNoAlias (seeReset s) (KitLdpPost.baseVal x34.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x34)
      (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) := by
    rw [hva, pbytes2_64]; exact hInv.wna (e.blk + 24#64, 16)
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  obtain ⟨hpc, hgt, hspt, hfr, hrb⟩ := Step.stpOffStepF I hI invF words Site hCL hS4 hP hClean
    hDraws 8 x34 s t (by decide +kernel) enc_34 rfl (by decide) (fun u h => h) hR hcyc
    hInv.rdd hna hcfg
  have hk := Step.stpOffKeep I hI invF words Site hCL hS4 hP hClean hDraws 8 x34 s t
    (by decide +kernel) enc_34 rfl (by decide) (fun u h => h) hR hcyc
  rw [hva] at hfr hrb
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ ?_ hk.2.2.2.2.1 hk.2.2.2.2.2 (fun q hq => ?_)
    (fun q hq hnf => by
      rw [hfr q hq (by rw [pbytes2_64]; exact hnf (e.blk + 24#64, 16)
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))),
        Step.el0ReadByte_seeReset])⟩
  · exact hgt.trans (hInv.gpr.trans (by simp only [Ent.gAt, Ent.stepG]))
  · rw [hspt, hInv.sp]
  · show _ = Push.Ent.wr (e.viewAt 8) (e.blk + 24#64) 16 (Push.Ent.le (e.g0[23] ++ e.g0[22])) q
    have d1 : IsaWitness.Forms.Impl.LdstKit.storeData 64 x34.Rt s.regs = e.g0[22] := by
      exact (sdv s.regs 22#5 (by decide)).trans
          ((congrArg (fun g : Vector (BitVec 64) 31 => g[22]) hInv.gpr).trans e.g8_22)
    have d2 : IsaWitness.Forms.Impl.LdstKit.storeData 64 x34.Rt2 s.regs = e.g0[23] := by
      exact (sdv s.regs 23#5 (by decide)).trans
          ((congrArg (fun g : Vector (BitVec 64) 31 => g[23]) hInv.gpr).trans e.g8_23)
    rw [pbytes2_64] at hfr
    refine viewWrite hok hInv (a := e.blk + 24#64) (n := 16)
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (by decide)
      _ ?_ hfr q hq
    intro j hj
    rw [hrb j (by rw [pbytes2_64]; exact hj), stp_byte _ _ _ hj, d1, d2]


end HM

end IsaWitness.Release.Function.IsCanonical.SegB
