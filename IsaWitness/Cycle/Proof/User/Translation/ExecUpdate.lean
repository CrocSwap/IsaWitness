/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.Cycle.Proof.S3V2.PartMid
public import IsaWitness.Cycle.Proof.S3V2.MemState
public import IsaWitness.Cycle.Interface.UserMemFetch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg

@[expose] public noncomputable section
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.Proof.S3V2
open IsaWitness.Std.Cycle.Proof.S3V2Surge
namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.LocAlg
open IsaWitness.ModelIface.Step.S3ExecChain (userMidFp)

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [hFW : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [hRA : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [hEC : IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]

omit hSec hTF hPW hFW hEC hMH in
private theorem agreeAt_of_restore_v2 {fp : Footprint} {before after : Regs}
    (hrest : Footprint.restore fp before after = before)
    {k : Loc} (hd : ∀ l ∈ fp, LocAlg.overlap k l = false) :
    LocAlg.AgreeAt k before after := by
  open Classical in
  let g : Regs → Regs := fun r => if r = before then after else r
  have fr : Footprint.Frames fp g := fun r => by
    dsimp only [g]; split
    · next h => subst h; exact hrest
    · exact hRA.restore_self fp r
  have h := hES.agree_of_disjoint fr (ls := [k])
    (fun k' hk' l hl => by rw [List.mem_singleton.mp hk']; exact hd l hl)
    before k (List.mem_singleton_self _)
  unfold LocAlg.AgreeAt
  simpa only [g, ↓reduceIte] using h

omit hMF hSec hTF hPW hFW hRA hES hEC hMH in
private theorem disjoint_of_check {fp : Footprint}
    (h : ArchFacts.translationControlLocs.all
      (fun x => fp.all (fun y => !LocAlg.overlap x y)) = true) :
    ∀ x ∈ ArchFacts.translationControlLocs, ∀ y ∈ fp, LocAlg.overlap x y = false := by
  intro x hx y hy
  simpa only [Bool.not_eq_true'] using List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy

omit hMF hSec hTF hPW hFW hRA hES hEC hMH in
private theorem userMidFp_transCtl_disj :
    ∀ k ∈ ArchFacts.translationControlLocs, ∀ l ∈ userMidFp, LocAlg.overlap k l = false :=
  disjoint_of_check (by decide +kernel)

omit hMF hSec hTF hPW hFW hRA hEC hMH in
private theorem fetchRegs_transCtl_agree (s4 : State) :
    Agree ArchFacts.translationControlLocs s4.regs (fetchRegs s4 s4.regs._PC) := by
  let fp : Footprint := [.field .BTypeCompatible, .bBool .__InstructionStep, .bBool .InGuardedPage]
  let gp : Bool := fetchGuarded s4 s4.regs._PC
  let g : Regs → Regs := fun r =>
    Register.InGuardedPage.set gp
      (Register.__InstructionStep.set false (Register.BTypeCompatible.set false r))
  have fr : Footprint.Frames fp g := fun r => by
    simp only [fp, g, Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
      Register.InGuardedPage, Register.__InstructionStep, Register.BTypeCompatible, Regs.ref_Bool]
    have h : (((r.bank_Bool.set .__InstructionStep false).set .InGuardedPage gp).set
        .__InstructionStep (r.bank_Bool .__InstructionStep)).set .InGuardedPage
        (r.bank_Bool .InGuardedPage) = r.bank_Bool := by
      funext k; simp only [RegMap.set]
      by_cases h1 : k = .InGuardedPage <;> by_cases h2 : k = .__InstructionStep <;> simp [h1, h2]
    rw [h]
  have hdisj : ∀ k ∈ ArchFacts.translationControlLocs, ∀ l ∈ fp, LocAlg.overlap k l = false :=
    disjoint_of_check (by unfold fp; decide +kernel)
  have hg : fetchRegs s4 s4.regs._PC = g s4.regs := by unfold fetchRegs; rfl
  rw [hg]
  exact hES.agree_of_disjoint fr hdisj s4.regs

omit hMF hSec hTF hPW hFW hRA hES hEC hMH in
private theorem descStep_refl_v2 (c : Translate.Cfg) (d : BitVec 64) : DescStep c d d :=
  ⟨fun _ _ _ => rfl, id, fun _ => rfl, .inr rfl⟩

omit hMF hSec hTF hPW hFW hRA hES hEC hMH in
private theorem takenInv_refl_v2 (s : State) : TakenInv s s :=
  ⟨rfl, fun _ h => (h rfl).elim, fun _ _ _ _ _ _ => descStep_refl_v2 _ _, fun _ h => h⟩

theorem reachExec_update [hf : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {canon inv : InventoryWitnesses} {s sF sX : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hCL : ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv s c acc) (hReach : ReachExec s sF sX drawn w) :
    TakenInv s sX ∧ (∀ va, Translate.cfgAt sX va = Translate.cfgAt s va) ∧
    ∃ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts, sX.mem = Translate.applyUpdate c.ee s.mem alt.update := by
  obtain ⟨s4, hRF, hF, hMid⟩ := hReach
  obtain ⟨hRegsF, hCF, htagsF, hregs4, hmem4, htags4, hCfg4,
    alt, haltMem, pa, a, nG, gp, haltOk, hmemF, _⟩ :=
    fetchInstr_ok_facts_v2 hCL hf.singleAlt hS4 H hRF hF
  obtain ⟨sX', hmid', hCX', hmemX', htagsX', hEncX', hItX', hrestX'⟩ :=
    hEC.userMid_step sF .__A64 w hCF
  have hsXEq : sX' = sX := (EStateM.Result.ok.inj (hmid'.symm.trans hMid)).2
  subst sX'
  have hCfgX : ∀ va, Translate.cfgAt sX va = Translate.cfgAt s va := fun va => by
    have h1 : Translate.cfgAt sX va = Translate.cfgAt sF va :=
      hCL sF sX va (fun k hk => agreeAt_of_restore_v2 hrestX' (userMidFp_transCtl_disj k hk))
    have h2 : Translate.cfgAt sF va = Translate.cfgAt s4 va :=
      hCL s4 sF va (by rw [hRegsF]; exact fetchRegs_transCtl_agree s4)
    exact h1.trans (h2.trans (hCfg4 va))
  have hMemX_eq : sX.mem = Translate.applyUpdate c.ee s.mem alt.update := hmemX'.trans hmemF
  have hIn0 : Translate.InScope s s.regs._PC acc c := by cases H.tr <;> assumption
  refine ⟨?_, hCfgX, alt, haltMem, hMemX_eq⟩
  have ht := htagsX'.trans htagsF
  cases hu : alt.update with
  | none =>
    rw [hu] at hMemX_eq
    exact takenInv_congr' hMemX_eq ht (takenInv_refl_v2 s)
  | some u =>
    rw [hu] at hMemX_eq
    exact takenInv_update_at' (takenInv_refl_v2 s) hIn0.cfg haltMem hu ht hMemX_eq

end IsaWitness.Cycle.Proof.User.Translation
