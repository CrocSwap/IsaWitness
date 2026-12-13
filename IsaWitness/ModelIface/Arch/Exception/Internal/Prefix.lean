/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Tail
public import IsaWitness.ModelIface.Arch.Exception.Feat

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! **Generalised entry prefix.** `take_prefix` with both cases of the entry-barrier and transaction
conditions: FEAT_IESB absent, or present with SCTLR_ELx.IESB = 0 and no double-fault extension;
FEAT_TME absent,
or present with no transaction in progress. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
open IsaWitness.Std
set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-- `SCTLR_read` depends only on the registers (its UNKNOWN draw is discarded for every existing
  regime). -/
theorem sctlr_read_regs (el : BitVec 2) (v : BitVec 64) (s s' : State) (hr : s'.regs = s.regs)
    (h : QueryD (SCTLR_read el) s v) :
    ∃ u : State, SCTLR_read el s' = .ok v u ∧ u.regs = s'.regs ∧ u.mem = s'.mem ∧ u.tags = s'.tags
        := by
  obtain ⟨t, ht, -, -, -, -⟩ := h
  have hel : el = 0#2 ∨ el = 1#2 ∨ el = 2#2 ∨ el = 3#2 := by clear ht; revert el; decide
  rcases hel with rfl | rfl | rfl | rfl <;>
  simp (config := { decide := true }) only [SCTLR_read, bind, EStateM.bind, ArmFull.occLabel,
      occLabel_run,
    ArmFull.undefined_bitvector_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, readReg,
        PreSail.readReg, get,
    getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, EL1, EL2, EL3, Unreachable,
        bumpState, hr,
    ite_true, ite_false, ArmFull.assert, PreSail.assert, throw, throwThe, MonadExceptOf.throw,
        EStateM.throw,
    Bool.false_eq_true, EStateM.Result.ok.injEq, reduceCtorEq] at ht ⊢ <;>
  first
    | exact ⟨_, ⟨ht.1, rfl⟩, rfl, rfl, trivial⟩
    | done

theorem tstate_get (r : Regs) : Register.TSTATE.get r = r.TSTATE := rfl

theorem take_prefix_gen_off (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s
    s1 : State)
    (hEL : haveELB s.regs el = true) (h32 : ELUsingAArch32 el s = .ok false s1) (h1r : s1.regs =
        s.regs)
    (h1m : s1.mem = s.mem) (h1t : s1.tags = s.tags)
    (hle : s.regs.PSTATE.EL.toNat ≤ el.toNat) (hH : haltedB s.regs = false)
    (hI : featureAt s.regs .FEAT_IESB = false)
    (hT : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0) :
    ∃ s2 : State, s2.regs = s.regs ∧ s2.mem = s.mem ∧ s2.tags = s.tags ∧
      AArch64_TakeException el rec ret off s = takeTail el rec ret off false s2 := by
  have hge : (el.toNat ≥b s1.regs.PSTATE.EL.toNat) = true := by rw [h1r]; simpa [GE.ge] using hle
  have hH1 : haltedB s1.regs = false := by rw [h1r]; exact hH
  have hT' : featureAt s1.regs .FEAT_TME = false ∨
      (featureAt s1.regs .FEAT_TME = true ∧ s1.regs.TSTATE.depth = 0) := by
    rw [h1r]; cases h : featureAt s.regs .FEAT_TME <;> simp_all
  have hI1 : featureAt s1.regs .FEAT_IESB = false := by rw [h1r]; exact hI
  refine ⟨bumpState 717 (bumpState 716 s1), by simp [bumpState, h1r], by simp [bumpState, h1m],
    by simp [bumpState, h1t], ?_⟩
  rcases hT' with hT1 | ⟨hT1, hD⟩
  · unfold AArch64_TakeException
    simp (config := { decide := true }) only [bind, EStateM.bind, haveEL_run, hEL, h32, readReg,
        PreSail.readReg,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, pstate_get, tstate_get,
        ite_true,
    Bool.not_false, halted_run, hH1, ArmFull.assert, PreSail.assert, hge, Bool.false_eq_true,
        ite_false,
    ArmFull.occLabel, ArmFull.undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt,
        occLabel_run,
    isFeatureImplemented_run, HaveIESB, HaveTME, HaveDoubleFaultExt, modifyGet,
        MonadStateOf.modifyGet,
    EStateM.modifyGet, set, EStateM.set, bumpState, hI1, hT1]
    try rfl
  · unfold AArch64_TakeException
    simp (config := { decide := true }) only [bind, EStateM.bind, haveEL_run, hEL, h32, readReg,
        PreSail.readReg,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, pstate_get, tstate_get,
        ite_true,
    Bool.not_false, halted_run, hH1, ArmFull.assert, PreSail.assert, hge, Bool.false_eq_true,
        ite_false,
    ArmFull.occLabel, ArmFull.undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt,
        occLabel_run,
    isFeatureImplemented_run, HaveIESB, HaveTME, HaveDoubleFaultExt, modifyGet,
        MonadStateOf.modifyGet,
    EStateM.modifyGet, set, EStateM.set, bumpState, hI1, hT1, hD]
    try rfl

/-- **Generalised entry prefix.** Under the entry assertion, not halted, with no synchronous-error
barrier and no
transaction to fail, `AArch64_TakeException` is its literal tail run from a state with the same
registers and
memory (only the choice counters moved). -/
theorem take_prefix_gen (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s s1
    : State)
    (hEL : haveELB s.regs el = true) (h32 : ELUsingAArch32 el s = .ok false s1) (h1r : s1.regs =
        s.regs)
    (h1m : s1.mem = s.mem) (h1t : s1.tags = s.tags)
    (hle : s.regs.PSTATE.EL.toNat ≤ el.toNat) (hH : haltedB s.regs = false)
    (hI : featureAt s.regs .FEAT_IESB = false ∨
      ∃ v, QueryD (SCTLR_read el) s v ∧ _get_SCTLRType_IESB v = 0#1 ∧ featureAt s.regs
          .FEAT_DoubleFault = false)
    (hT : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0) :
    ∃ s2 : State, s2.regs = s.regs ∧ s2.mem = s.mem ∧ s2.tags = s.tags ∧
      AArch64_TakeException el rec ret off s = takeTail el rec ret off false s2 := by
  have hge : (el.toNat ≥b s1.regs.PSTATE.EL.toNat) = true := by rw [h1r]; simpa [GE.ge] using hle
  have hH1 : haltedB s1.regs = false := by rw [h1r]; exact hH
  have hT' : featureAt s1.regs .FEAT_TME = false ∨
      (featureAt s1.regs .FEAT_TME = true ∧ s1.regs.TSTATE.depth = 0) := by
    rw [h1r]; cases h : featureAt s.regs .FEAT_TME <;> simp_all
  rcases hI with hI | ⟨v, hv, hIE, hDF⟩
  · exact take_prefix_gen_off el rec ret off s s1 hEL h32 h1r h1m h1t hle hH hI hT
  · obtain ⟨u, hu, hur, hum, hut⟩ :=
      sctlr_read_regs el v s (bumpState 717 (bumpState 716 s1)) (by simp [bumpState, h1r]) hv
    have hb : (bumpState 717 (bumpState 716 s1)).regs = s1.regs := by simp [bumpState]
    have hur' : u.regs = s.regs := by simp [hur, hb, h1r]
    have hb1 : featureAt (bumpState 717 (bumpState 716 s1)).regs .FEAT_IESB = featureAt s.regs
        .FEAT_IESB := by
      rw [hb, h1r]
    have hDF1 : featureAt u.regs .FEAT_DoubleFault = false := by rw [hur']; exact hDF
    have hTu : featureAt u.regs .FEAT_TME = false ∨
        (featureAt u.regs .FEAT_TME = true ∧ u.regs.TSTATE.depth = 0) := by
            rw [hur', ← h1r]; exact hT'
    cases hI1 : featureAt s.regs .FEAT_IESB
    · exact take_prefix_gen_off el rec ret off s s1 hEL h32 h1r h1m h1t hle hH hI1 hT
    · refine ⟨u, hur', by simp [hum, bumpState, h1m], by simp [hut, bumpState, h1t], ?_⟩
      rcases hTu with hT1 | ⟨hT1, hD⟩
      · unfold AArch64_TakeException
        simp (config := { decide := true }) only [bind, EStateM.bind, haveEL_run, hEL, h32, readReg,
            PreSail.readReg,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, pstate_get, tstate_get,
          ite_true,
      Bool.not_false, halted_run, hH1, ArmFull.assert, PreSail.assert, hge, Bool.false_eq_true,
          ite_false,
      ArmFull.occLabel, ArmFull.undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt,
          occLabel_run,
      isFeatureImplemented_run, HaveIESB, HaveTME, HaveDoubleFaultExt, modifyGet,
          MonadStateOf.modifyGet,
      EStateM.modifyGet, set, EStateM.set, hb1, hI1, hu, hIE, hDF1, hT1]
        try rfl
      · unfold AArch64_TakeException
        simp (config := { decide := true }) only [bind, EStateM.bind, haveEL_run, hEL, h32, readReg,
            PreSail.readReg,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, pstate_get, tstate_get,
          ite_true,
      Bool.not_false, halted_run, hH1, ArmFull.assert, PreSail.assert, hge, Bool.false_eq_true,
          ite_false,
      ArmFull.occLabel, ArmFull.undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt,
          occLabel_run,
      isFeatureImplemented_run, HaveIESB, HaveTME, HaveDoubleFaultExt, modifyGet,
          MonadStateOf.modifyGet,
      EStateM.modifyGet, set, EStateM.set, hb1, hI1, hu, hIE, hDF1, hT1, hD]
        try rfl


end IsaWitness.Std.Exception
