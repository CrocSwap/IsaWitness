/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Card.Dispatch
public import IsaWitness.Release.Function.IsCanonical.Card.St
public import IsaWitness.Release.Function.IsCanonical.SegB.Initial
/-! Enter the first LDP from either guard case, using the same card image. -/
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

open IsaWitness.Std.Cycle.Call IsaWitness.Std.UserView.Abi IsaWitness.Release.Export.CallRule
open IsaWitness.Release.Export.UserCallView (userCallView)
open IsaWitness.Release.Function.IsCanonical.Card

open CodeFetchView (fetchWord_of_code codeWord)

open Push (rdv rdv_eq)
open IsaWitness.Std.Translate
namespace Main
omit hP hClean hDraws in
theorem firstSite (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 0 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 0) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 0 (seeReset t) := by
  have lo := hok.aLo
  have ha : KitLdpPost.baseVal 0#5 (seeReset t).regs = e.a := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] = _
    rw [hI.gpr]
    rfl
  have l : ∀ i < 8, el0ReadByte? (seeReset t) (e.a + 8#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.l0 i) := by
    intro i hi
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.r0 i hi
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  have h : ∀ i < 8, el0ReadByte? (seeReset t) (e.a + 8#64 + 8#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.l1 i) := by
    intro i hi
    rw [show e.a + 8#64 + 8#64 = e.a + 16#64 by rw [BitVec.add_assoc]; rfl,
      hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.r1 i hi
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  show siteLdpB (words 0) x0
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 0#5 (seeReset t).regs + 8#64))
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 0#5 (seeReset t).regs + 8#64 + 8#64)) (seeReset t)
  rw [ha, rdv_eq l, rdv_eq h]
  have hb : KitLdpPost.baseVal x0.Rn (seeReset t).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x0 = e.a + 8#64 := by
    rw [show x0.Rn = 0#5 from rfl, ha,
      show IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x0 = 8#64 by decide]
  refine LineCert.siteLdpB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    x0 e.l0 e.l1 (words 0) B.H hbt (fun h => absurd h (by decide))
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
    exact hI.nl (e.a + 8#64, 16) (by simp [Ent.loads]) i hi
  · rw [hb]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

theorem start (e : Ent) (hok : e.Ok)
    (s : State) {R : MapRef} {imgs : List (BitVec 64 × Nat × (Nat → BitVec 8))}
    (hC : CardInv (real := real) R e.b imgs s)
    (hpc : s.regs._PC = e.pcAt 0) (hInv : Inv e s 0 s) :
    TInv I hI (real := real) invF words Site (MP e s) 0 s := by
  obtain ⟨⟨c, acc, sF, b0, b1, b2, b3, B, N⟩, hbn, hbt, hq, -⟩ := hC
  have h1 := fetchWord_of_code N.hcode
  have h2 := fetchWord_of_code (hInv.code.codeAt (k := 0) (by decide))
  have hp : (seeReset s).regs._PC = e.pc0 + BitVec.ofNat 64 0 := hpc
  rw [hp] at h1
  have heq : codeWord b0 b1 b2 b3 = words 0 :=
    (Option.some.inj (h1.symm.trans h2)).trans (by decide +kernel)
  have B' : Start real invF s c acc (words 0) sF := heq ▸ B
  exact ⟨⟨hpc, hInv⟩, ready_of_start I hI invF words Site 0 s B heq N
    (firstSite hCL hS4 e hok s s hInv B' hbt) hbn hbt, hq⟩

end Main
omit hP hClean hDraws in
theorem firstSite (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 0 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 0) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 0 (seeReset t) := by
  have lo := hok.aLo
  have ha : KitLdpPost.baseVal 0#5 (seeReset t).regs = e.a := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] = _
    rw [hI.gpr]
    rfl
  have l : ∀ i < 8, el0ReadByte? (seeReset t) (e.a + 8#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.l0 i) := by
    intro i hi
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.r0 i hi
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  have h : ∀ i < 8, el0ReadByte? (seeReset t) (e.a + 8#64 + 8#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.l1 i) := by
    intro i hi
    rw [show e.a + 8#64 + 8#64 = e.a + 16#64 by rw [BitVec.add_assoc]; rfl,
      hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.r1 i hi
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  show siteLdpB (words 0) x0
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 0#5 (seeReset t).regs + 8#64))
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 0#5 (seeReset t).regs + 8#64 + 8#64)) (seeReset t)
  rw [ha, rdv_eq l, rdv_eq h]
  have hb : KitLdpPost.baseVal x0.Rn (seeReset t).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x0 = e.a + 8#64 := by
    rw [show x0.Rn = 0#5 from rfl, ha,
      show IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x0 = 8#64 by decide]
  refine LineCert.siteLdpB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    x0 e.l0 e.l1 (words 0) B.H hbt (fun h => absurd h (by decide))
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
    exact hI.nl (e.a + 8#64, 16) (by simp [Ent.loads]) i hi
  · rw [hb]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

theorem start (e : Ent) (hok : e.Ok)
    (s : State) {R : MapRef} {imgs : List (BitVec 64 × Nat × (Nat → BitVec 8))}
    (hC : CardInv (real := real) R e.b imgs s)
    (hpc : s.regs._PC = e.pcAt 0) (hInv : Inv e s 0 s) :
    TInv I hI (real := real) invF words Site (MP e s) 0 s := by
  obtain ⟨⟨c, acc, sF, b0, b1, b2, b3, B, N⟩, hbn, hbt, hq, -⟩ := hC
  have h1 := fetchWord_of_code N.hcode
  have h2 := fetchWord_of_code (hInv.code.codeAt (k := 0) (by decide))
  have hp : (seeReset s).regs._PC = e.pc0 + BitVec.ofNat 64 0 := hpc
  rw [hp] at h1
  have heq : codeWord b0 b1 b2 b3 = words 0 :=
    (Option.some.inj (h1.symm.trans h2)).trans (by decide +kernel)
  have B' : Start real invF s c acc (words 0) sF := heq ▸ B
  exact ⟨⟨hpc, hInv⟩, ready_of_start I hI invF words Site 0 s B heq N
    (firstSite hCL hS4 e hok s s hInv B' hbt) hbn hbt, hq⟩

end HM
open Card IsaWitness.Std.Translate
private theorem rangeLow {a : BitVec 64} {n : Nat} (h : a.toNat + n ≤ 2 ^ 55) :
    LowRange a n := by
  intro j hj
  apply KitMem.Untagged.of_lt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

namespace Main
theorem storesLow (e : Ent) (hok : e.Ok) : ∀ r ∈ e.stores, LowRange r.1 r.2 := by
  have := hok.spLo
  intro r hr
  apply rangeLow
  simp only [Ent.stores, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> simp only <;> bv_omega

theorem loadsLow (e : Ent) (hok : e.Ok) : ∀ r ∈ e.loads, LowRange r.1 r.2 := by
  have := hok.aLo
  intro r hr
  apply rangeLow
  simp only [Ent.loads, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp only <;> bv_omega

theorem initial {real : Type} [SailReal real] [SailReal.Laws real]
    (e : Ent) (hok : e.Ok) (s : State) {R : MapRef}
    {imgs : List (BitVec 64 × Nat × (Nat → BitVec 8))}
    (hC : CardInv (real := real) R e.b imgs s) (hi : (entry, codeLen, img) ∈ imgs)
    (hg : s.regs.gpr = e.g0) (hs : s.regs.SP_EL0 = e.sp)
    (hv : ∀ x, KitMem.Untagged x → el0ReadByte? (seeReset s) x = e.V x)
    (hw : ∀ r ∈ e.stores, WritableRange (seeReset s) r.1 r.2)
    (hr : ∀ r ∈ e.loads, ∀ i < r.2,
      (el0ReadPA? (seeReset s) (r.1 + BitVec.ofNat 64 i)).isSome) :
    Inv e s 0 s := by
  obtain ⟨-, -, -, -, code, sep, -, -, wna, nl⟩ := hC
  have hc := code (entry, codeLen, img) hi
  refine ⟨hg, hs, TwoRunRegAgree.agree_refl _ _, hv, hc, sep,
    fun r h => wna _ _ (storesLow e hok r h) (hw r h), hw, ?_, fun _ => rfl,
    fun h => False.elim (Nat.noConfusion h),
    fun _ _ _ => rfl⟩
  intro r h i hlt
  apply nl _ _ (hr r h i hlt)
  exact loadsLow e hok r h i hlt

end Main
theorem storesLow (e : Ent) (_hok : e.Ok) : ∀ r ∈ e.stores, LowRange r.1 r.2 := by
  simp [Ent.stores]

theorem loadsLow (e : Ent) (hok : e.Ok) : ∀ r ∈ e.loads, LowRange r.1 r.2 := by
  have := hok.aLo
  intro r hr
  apply rangeLow
  simp only [Ent.loads, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp only <;> bv_omega

theorem initial {real : Type} [SailReal real] [SailReal.Laws real]
    (e : Ent) (hok : e.Ok) (s : State) {R : MapRef}
    {imgs : List (BitVec 64 × Nat × (Nat → BitVec 8))}
    (hC : CardInv (real := real) R e.b imgs s) (hi : (entry, codeLen, img) ∈ imgs)
    (hg : s.regs.gpr = e.g0) (hs : s.regs.SP_EL0 = e.sp)
    (hv : ∀ x, KitMem.Untagged x → el0ReadByte? (seeReset s) x = e.V x)
    (hw : ∀ r ∈ e.stores, WritableRange (seeReset s) r.1 r.2)
    (hr : ∀ r ∈ e.loads, ∀ i < r.2,
      (el0ReadPA? (seeReset s) (r.1 + BitVec.ofNat 64 i)).isSome) :
    Inv e s 0 s := by
  obtain ⟨-, -, -, -, code, sep, -, -, wna, nl⟩ := hC
  have hc := code (entry, codeLen, img) hi
  refine ⟨hg, hs, TwoRunRegAgree.agree_refl _ _, hv, hc, sep,
    fun r h => wna _ _ (storesLow e hok r h) (hw r h), hw, ?_, fun _ => rfl,
    fun h => False.elim (Nat.noConfusion h),
    fun _ _ _ => rfl⟩
  intro r h i hlt
  apply nl _ _ (hr r h i hlt)
  exact loadsLow e hok r h i hlt

end IsaWitness.Release.Function.IsCanonical
