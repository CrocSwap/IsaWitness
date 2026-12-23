/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Arch.Interface.Facts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.BigEndian
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.RestoreAlg
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
import IsaWitness.Base.Tools.HostRegime

public section
namespace IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
private def atomNotSEE : Atom → Bool
  | .sysInt .SEE _ => false
  | _ => true

private theorem kmcAtoms_notSEE :
    kernelMaintainedCfgAtoms.all atomNotSEE = true := by decide

private def setSee (r : Regs) (v : Int) : Regs :=
  { r with bank_Int := IsaWitness.ModelIface.Model.RegMap.set r.bank_Int .SEE v }

private theorem atom_holds_setSee (a : Atom) (ha : atomNotSEE a = true) (r : Regs) (v : Int) :
    a.holds (setSee r v) = a.holds r := by
  cases a with
  | sysInt k w =>
    have hne : k ≠ .SEE := by intro e; subst e; simp [atomNotSEE] at ha
    simp [Atom.holds, setSee, IsaWitness.ModelIface.Model.RegMap.set, hne]
  | _ => rfl

public theorem seeKernel (r : Regs) (v : Int) (h : KernelMaintainedCfg r) :
    KernelMaintainedCfg (Register.SEE.set v r) := by
  refine ⟨fun a ha => ?_, h.2, h.3.congr rfl rfl rfl rfl rfl rfl, h.4⟩
  exact (atom_holds_setSee a (List.all_eq_true.mp kmcAtoms_notSEE a ha) r v).trans (h.atoms a ha)

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hBE : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
  [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [hRA : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]

theorem endianAtUser (k : AccessType) (s : State)
    (hEl0 : s.regs.PSTATE.EL = EL0) (hNRW : s.regs.PSTATE.nRW = 0#1)
    (hAA64 : featureAt s.regs .FEAT_AA64EL0 = true) (hNo32 : Regime.noAArch32Above s.regs)
    (hNoNV2 : featureAt s.regs .FEAT_NV2 = false) :
    Translate.runVal (BigEndian k) s = some (LdstKit.BigEnd.bigEnd0 s.regs) := by
  have hpre : LdstKit.BigEnd.bigEndPre s.regs := ⟨hEl0, hNRW, hNo32, hAA64⟩
  by_cases hnv : (k == AccessType.AccessType_NV2) = false
  · unfold Translate.runVal
    rw [hBE.bigEndian_run' k hnv s hpre]
  · have hk : k = .AccessType_NV2 := by cases k <;> first | rfl | exact absurd rfl hnv
    subst hk
    have hEq : BigEndian .AccessType_NV2 s = BigEndian .AccessType_GPR s := by
      have hdraw_regs : ∀ (a : Bool) (t : State),
          ((match occLabel 739 s with
            | EStateM.Result.ok l s1 => undefined_bool_at l () s1
            | EStateM.Result.error e s1 => EStateM.Result.error e s1) = .ok a t) →
          t.regs = s.regs := fun a t h => by
        have h0 : (match occLabel 739 s with
            | EStateM.Result.ok l s1 => undefined_bool_at l () s1
            | EStateM.Result.error e s1 => EStateM.Result.error e s1) =
            .ok (oracleChoiceSource.chooseAt .bool (nextLabel 739 s) s.choiceState)
              (bumpState 739 s) := rfl
        rw [h0] at h; cases h; rfl
      unfold BigEndian
      simp only [bind, EStateM.bind, pure, EStateM.pure]
      split
      · rename_i a s' hdraw
        have hs' : s'.regs = s.regs := hdraw_regs a s' hdraw
        have hfr : HaveNV2Ext () s' = .ok false s' := by
          unfold HaveNV2Ext
          have h1 := hMF.Model_EndOfDecode.feature_run .FEAT_NV2 s'
          rw [hs', hNoNV2] at h1
          exact h1
        simp only [hfr, Bool.false_and]
      · rfl
    unfold Translate.runVal
    rw [hEq, hBE.bigEndian_run' .AccessType_GPR rfl s hpre]

private theorem descStep_refl_v2 (c : Translate.Cfg) (d : BitVec 64) : DescStep c d d :=
  ⟨fun _ _ _ => rfl, id, fun _ => rfl, .inr rfl⟩

private theorem takenInv_refl_v2 (s : State) : TakenInv s s :=
  ⟨rfl, fun _ h => (h rfl).elim, fun _ _ _ _ _ _ => descStep_refl_v2 _ _, fun _ h => h⟩

/-- The decoder may change SEE and consume draws before the first byte.
All memory premises for an SVE walk transfer from the entry state. -/
public theorem walkFrame (hCL : ArchFacts.CfgAtControlLocal) {s u : State} {see : Int}
    (hb : DataMemoryBacked s) (h : Mem.Store.MemPremises s) (i : ExecInvW [] s s)
    (hr : u.regs = Register.SEE.set see s.regs) (hm : u.mem = s.mem) (phase : CycleExecReady u) :
    DataMemoryBacked u ∧ Mem.Store.MemPremises u ∧ ExecInvW [] u u := by
  have f : Footprint.Frames [.bInt .SEE] (Register.SEE.set see) := by
    intro r
    simp only [Footprint.restore,List.foldl,Loc.copy,Register.SEE,Regs.ref_Int]
    congr 1
    funext k
    by_cases h : k = .SEE <;> simp [h]
  have ag {ls : List Loc}
      (d : ∀ k ∈ ls, ∀ l ∈ ([.bInt .SEE] : Footprint), LocAlg.overlap k l = false) :
      Agree ls s.regs u.regs := by
    rw [hr]
    exact hES.agree_of_disjoint f d s.regs

  obtain ⟨h1,h2,h3,h4,_⟩ := i.1.1
  have ef : ExecFrame u.regs := by rw [hr]; exact h2
  have km : KernelMaintainedCfg u.regs := by
    rw [hr]
    refine ⟨fun a ha => ?_, h3.2, h3.3, h3.4⟩
    exact (atom_holds_setSee a (List.all_eq_true.mp kmcAtoms_notSEE a ha) s.regs see).trans
      (h3.atoms a ha)
  have it : Register.ShouldAdvanceIT.get u.regs = false := by rw [hr]; exact h4
  have inv : ExecInvW [] u u :=
    ⟨⟨⟨phase, ef, km, it, fun _ => rfl, takenInv_refl_v2 u⟩,
      fun k _ => hRA.restore_self [k] u.regs⟩, rfl⟩
  have cfg (va : BitVec 64) : Translate.cfgAt u va = Translate.cfgAt s va :=
    hCL _ _ va (ag (by decide +kernel))
  have r := phase.1.user
  have prev := h1.1.user
  refine ⟨?_,?_,inv⟩
  · have phys : Translate.memOf u = Translate.memOf s := by unfold Translate.memOf; rw [hm]
    refine ⟨fun va => (cfg va).symm ▸ hb.cfg va, ?_, ?_, ?_, ?_⟩
    · intro va c hc
      have h := hb.walkBacked va c ((cfg va).symm.trans hc)
      simpa only [phys,BackedRam,hm] using h
    · intro va c hc
      have h := hb.pageBacked va c ((cfg va).symm.trans hc)
      simpa only [phys,BackedRam,hm] using h
    · intro va c hc a hf hw alt ha pa attrs ng gp ho va2 c2 hc2
      rw [phys] at ha ⊢
      exact hb.tablesProtected va c ((cfg va).symm.trans hc) a hf hw alt ha pa attrs ng gp ho
        va2 c2 ((cfg va2).symm.trans hc2)
    · intro k
      have before := hb.littleEndian k
      rw [endianAtUser k s prev.el0 prev.aarch64 prev.aa64el0 prev.noAArch32Above h2.1.2.2]
        at before
      rw [endianAtUser k u r.el0 r.aarch64 r.aa64el0 r.noAArch32Above inv.1.1.2.1.1.2.2]
      change some (LdstKit.BigEnd.bigEnd0 u.regs) = some false
      rw [hr]
      exact before
  · refine ⟨?_,?_,?_⟩
    · rw [hr]; exact h.lse2
    · rw [hr]; exact h.noMTE2
    · obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (hb.cfg 0#64)
      obtain ⟨_,facts⟩ := hTF.cfgAt_facts ((cfg 0#64).trans hc)
      obtain ⟨_,old⟩ := hTF.cfgAt_facts hc
      have ha := h.noAlignCheck
      rw [hMH.alignmentEnforced_of_regime prev.el0 prev.noAArch32Above old.v1 old.regime] at ha
      rw [hMH.alignmentEnforced_of_regime r.el0 r.noAArch32Above facts.v1 facts.regime,hr]
      exact ha

end IsaWitness.Std.SveV1
