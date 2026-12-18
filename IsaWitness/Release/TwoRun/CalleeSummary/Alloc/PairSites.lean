/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Next
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.HS2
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
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases →
        ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

open IsaWitness.Std.Translate
open Push (rdv rdv_eq ldVal bit55_of_lt spA_of)

omit hP hClean hDraws in
theorem site_10 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 10 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 10) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 10 (seeReset t) := by
  have low := hok.tlsLo
  have ha : KitLdpPost.baseVal 10#5 (seeReset t).regs = e.tls + 32#64 := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[10] = _
    rw [hI.gpr, e.g10_10]
  have l : ∀ i < 8, el0ReadByte? (seeReset t) (e.tls + 32#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.counter i) := by
    intro i hi
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.pairLo i hi
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  have h : ∀ i < 8, el0ReadByte? (seeReset t) (e.tls + 32#64 + 8#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.heap i) := by
    intro i hi
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.pairHi i hi
    · rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
  show siteLdpB (words 10) x10
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 10#5 (seeReset t).regs))
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 10#5 (seeReset t).regs + 8#64)) (seeReset t)
  rw [ha, rdv_eq l, rdv_eq h]
  have hb : KitLdpPost.baseVal x10.Rn (seeReset t).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x10 = e.tls + 32#64 := by
    rw [show x10.Rn = 10#5 from rfl, ha,
      show IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x10 = 0#64 by decide,
      BitVec.add_zero]
  refine LineCert.siteLdpB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    x10 e.counter e.heap (words 10) B.H hbt (fun h => absurd h (by decide))
    ⟨hI.rdd, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rw [hb, Push.pair16_le]
    rcases Nat.lt_or_ge i 8 with hi' | hi'
    · rw [l i hi', Push.le_app_lo _ _ i hi']
    · obtain ⟨j, rfl⟩ : ∃ j, i = 8 + j := ⟨i - 8, by omega⟩
      have eq : BitVec.ofNat 64 (8 + j) = 8#64 + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [eq, ← BitVec.add_assoc, h j (by omega), Push.le_app_hi _ _ j (by omega)]
  · rw [hb]
    exact hI.nl (e.tls + 32#64, 16) (by simp [Ent.loads]) i hi
  · rw [hb]
    exact low

omit hP hClean hDraws in
theorem site_25 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 25 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 25) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 25 (seeReset t) := by
  have sp := hok.spLo
  have al := hok.spAl
  have low : (e.sp - 32#64).toNat + 16 ≤ 2 ^ 55 := by bv_omega
  have ha : KitLdpPost.baseVal 31#5 (seeReset t).regs = e.sp - 32#64 := hI.sp
  have l : ∀ i < 8, el0ReadByte? (seeReset t) (e.sp - 32#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.g0[29] i) := by
    intro i hi
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.fp i hi
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  have h : ∀ i < 8, el0ReadByte? (seeReset t) (e.sp - 32#64 + 8#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.g0[30] i) := by
    intro i hi
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.lr i hi
    · rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
  show siteLdpPost (words 25) x25
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs))
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs + 8#64)) (seeReset t)
  rw [ha, rdv_eq l, rdv_eq h]
  have hb : KitLdpPost.baseVal x25.Rn (seeReset t).regs = e.sp - 32#64 := ha
  refine LineCert.siteLdpPost_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    x25 e.g0[29] e.g0[30] (words 25) B.H hbt (fun _ => ?_)
    ⟨hI.rdd, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · apply spA_of
    show t.regs.SP_EL0.toNat % 16 = 0
    rw [hI.sp]
    show (e.sp - 32#64).toNat % 16 = 0
    bv_omega
  · rw [hb, Push.pair16_le]
    rcases Nat.lt_or_ge i 8 with hi' | hi'
    · rw [l i hi', Push.le_app_lo _ _ i hi']
    · obtain ⟨j, rfl⟩ : ∃ j, i = 8 + j := ⟨i - 8, by omega⟩
      have eq : BitVec.ofNat 64 (8 + j) = 8#64 + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [eq, ← BitVec.add_assoc, h j (by omega), Push.le_app_hi _ _ j (by omega)]
  · rw [hb]
    exact hI.nl (e.sp - 32#64, 16) (by simp [Ent.loads]) i hi
  · rw [hb]
    exact low


end HM

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
