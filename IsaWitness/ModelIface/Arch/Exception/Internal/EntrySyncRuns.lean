/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Exception.Internal.Seg
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Exception.Internal.PostValuesEarly

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Forward execution through the synchronization plan and into the AArch64 entry tail. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception
open IsaWitness.Std.Regime

namespace IsaWitness.Std.Exception.Iesb

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false

private theorem insertIesb_off (el : BitVec 2) (s : State) :
    InsertIESBBeforeException el s = .ok false s := by
  have imp : __IMPDEF_boolean "Has Implicit Error Synchronization Barrier before Exception" s = .ok
      false s := rfl
  cases h : featureAt s.regs .FEAT_IESB <;>
    simp [InsertIESBBeforeException, HaveIESB, feature_run, h, imp, bind, EStateM.bind, pure_apply]

private theorem plan_insert (el : BitVec 2) (sync : Bool) (s : State) :
    (if sync then InsertIESBBeforeException el else pure false) s = .ok false s := by
  cases sync <;> simp [insertIesb_off, pure_apply]

private theorem factor_ok_ite {ε σ α : Type} (c : Prop) [Decidable c] (a b : α) (s : σ) :
    (if c then (EStateM.Result.ok a s : EStateM.Result ε σ α) else .ok b s) =
      .ok (if c then a else b) s := by split <;> rfl

theorem entrySyncPlan_ok (el : BitVec 2) (s : State) (hne : el ≠ EL0) :
    ∃ sync t, entrySyncPlan el s = .ok (false, sync) t ∧ t.regs = s.regs := by
  let u := bumpState 717 (bumpState 716 s)
  let v := bumpState 667 u
  have hSctlr : SCTLR_read el u = .ok (entrySctlr el s.regs) v := sctlr_entry_run el u hne
  have hU : u.regs = s.regs := rfl
  have hV : v.regs = s.regs := rfl
  have h1 : HaveIESB () u = .ok (featureAt s.regs .FEAT_IESB) u := feature_run _ _
  have h2 : HaveDoubleFaultExt () v = .ok (featureAt s.regs .FEAT_DoubleFault) v := feature_run _ _
  dsimp only [u] at h1 hSctlr
  cases hIESB : featureAt s.regs .FEAT_IESB
  · exact ⟨false, u, by
      simp [entrySyncPlan, bind, EStateM.bind, occLabel_run, PreSail.undefined_bool_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure_apply, h1, hIESB, u], hU⟩
  · let iesb := _get_SCTLRType_IESB (entrySctlr el s.regs) == 1#1
    let doubleFault := ((_get_SCR_EL3_Type_EA (Register.SCR_EL3.get s.regs) +++
          _get_SCR_EL3_Type_NMEA (Register.SCR_EL3.get s.regs)) == 0b11#2) && (el == EL3)
    let sync := if featureAt s.regs .FEAT_DoubleFault then iesb || doubleFault else iesb
    refine ⟨sync, v, ?_, hV⟩
    cases hDF : featureAt s.regs .FEAT_DoubleFault <;>
      cases en : (_get_SCTLRType_IESB (entrySctlr el s.regs) == 1#1) <;>
        simp [entrySyncPlan, bind, EStateM.bind, occLabel_run, PreSail.undefined_bool_at,
            PreSail.chooseAt,
          get, getThe, MonadStateOf.get, EStateM.get, pure_apply, h1, h2, hIESB, hSctlr, hDF, en,
          PreSail.readReg_apply, hV, plan_insert, insertIesb_off, sail_ite_apply, factor_ok_ite,
          sync, iesb, doubleFault]


theorem takeException_runs_tail (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (s : State) (hc : Iesb.EntryCtx el s) :
    ∃ sync t, t.regs = s.regs ∧
      AArch64_TakeException el rec ret off s = takeTail el rec ret off sync t := by
  have hEL : haveELB s.regs el = true := by
    have hq := hc.haveEL
    unfold Query at hq
    rw [IsaWitness.Std.Exception.haveEL_run] at hq
    injection hq
  have hH : haltedB s.regs = false := by
    have hq := hc.notHalted
    unfold Query at hq
    rw [IsaWitness.Std.Exception.halted_run] at hq
    injection hq
  obtain ⟨s1, h32, h1r, _, _, _⟩ := hc.targetA64
  have htx : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0 := by
    rcases hc.noTx with hf | hd
    · exact Or.inl (query_feat _ _ _ hf)
    · exact Or.inr hd
  obtain ⟨sync, t, hPlan, ht⟩ := entrySyncPlan_ok el s1 hc.el_ne0
  have hRegs := ht.trans h1r
  refine ⟨sync, t, hRegs, ?_⟩
  rw [takeException_runs_plan el rec ret off s s1 hEL h32 h1r hc.notBelow hH]
  simp only [bind, EStateM.bind, hPlan, Bool.false_eq_true, ite_false,
    afterSync_quiet el rec ret off sync t (hRegs ▸ htx)]

theorem takeTail_a64 (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (sync : Bool) (s : State) (hRW : s.regs.PSTATE.nRW = 0#1)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    takeTail el rec ret off sync s =
      (MaybeZeroSVEUppers el >>= fun _ => seg2 el rec ret off sync false) s := by
  rw [takeTail_unfold]
  simp only [bind, EStateM.bind, usingAArch32_run s hRW h64, Bool.false_eq_true, ite_false,
      pure_apply]

end IsaWitness.Std.Exception.Iesb
end

