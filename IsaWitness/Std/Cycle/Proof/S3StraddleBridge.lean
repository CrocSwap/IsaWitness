module
public import IsaWitness.Std.Cycle.Proof.S3StraddleGetWp
public import IsaWitness.Std.Cycle.Proof.S3StraddleFault
public import IsaWitness.Std.Cycle.Defs.Defs
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Regime
public import IsaWitness.Std.Arch.Translate.Internal.Facts
public import IsaWitness.Std.Arch.Exception.Feat

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Leak.WalkRegime IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof.S3StraddleGetWp

@[expose] public section

/-! # The kernel's `E0PD1` reaches the translation configuration (plan item 3.6)

`EL0E0pd1` (a `KernelMaintainedCfg` field) states `E0PD1 = 1` in the TCR of the EL0 translation regime. For an
address with bit 55 set, the configuration `cfgAt` reads then has `e0pd` set, so the access faults
(`S3StraddleFault.translate_e0pd`). -/

namespace IsaWitness.Std.Cycle.Proof.S3StraddleBridge
set_option autoImplicit false

/-- `ELIsInHost(EL0)` reads only the implemented features, SCR_EL3, SCR and HCR_EL2. -/
theorem host0R_congr {r1 r2 : Regs} (hf : r1.FeatureImpl = r2.FeatureImpl)
    (h3 : Register.SCR_EL3.get r1 = Register.SCR_EL3.get r2) (hs : Register.SCR.get r1 = Register.SCR.get r2)
    (hh : Register.HCR_EL2.get r1 = Register.HCR_EL2.get r2) : host0R r1 = host0R r2 := by
  unfold host0R el2EnabledR elUsingR secBelowR scrGen haveEL haveAArch64 haveAArch32EL featureAt
  rw [hf, h3, hs, hh]

theorem ite_imp {b1 b2 : Bool} {A B A' B' : Prop} (hb : b1 = b2) (hA : A' → A) (hB : B' → B) :
    (if b1 then A' else B') → (if b2 then A else B) := by
  subst hb; cases b1 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> assumption

/-- `EL0E0pd1` on the registers themselves. -/
theorem el0E0pd1_spec {r : Regs} (h : EL0E0pd1 r) :
    featureAt r .FEAT_E0PD = true ∧
      if host0R r then _get_TCR_EL2_Type_E0PD1 (Register.TCR_EL2.get r) = 1#1
      else _get_TCR_EL1_Type_E0PD1 (Register.TCR_EL1.get r) = 1#1 := by
  unfold EL0E0pd1 EL0E0pd1Of at h
  obtain ⟨hf, ht⟩ := h
  refine ⟨hf, ?_⟩
  rw [host0_fst] at ht
  revert ht
  apply ite_imp
  · apply host0R_congr <;> rfl
  · exact id
  · exact id

/-- The EL0 regime is EL2&0 exactly when EL0 is in the host. -/
theorem host0_of_regimeV {r : Regs} {g : Regime} (h : regimeV r = some g) :
    (g = .Regime_EL20 → host0R r = true) ∧ (g = .Regime_EL10 → host0R r = false) := by
  unfold regimeV at h
  cases hs : secV r.PSTATE.EL r <;> rw [hs] at h
  · cases h
  · simp only [Option.map_some, Option.some.injEq] at h
    subst h
    constructor <;> intro hg
    · cases hh : host0R r
      · exfalso; simp only [hh] at hg; split at hg <;> simp at hg
      · rfl
    · cases hh : host0R r
      · rfl
      · exfalso; simp only [hh] at hg; split at hg <;> simp at hg

/-- The bridge: under `EL0E0pd1`, the translation configuration of an address with bit 55 set has `e0pd`. -/
theorem e0pd_of_upper {s : State} {va : BitVec 64} {c : IsaWitness.Std.Translate.Cfg} (hcfg : cfgAt s va = some c)
    (h55 : va.getLsbD 55 = true) (hk : EL0E0pd1 s.regs) : c.e0pd = true := by
  obtain ⟨wp, F⟩ := cfgAt_facts hcfg
  have hrme : featureAt s.regs .FEAT_RME = false := by
    have h := F.rme
    unfold runVal HaveRME at h
    rw [Exception.isFeatureImplemented_run] at h
    simpa using h
  have hreg := F.regime
  rw [runVal_regime s hrme] at hreg
  have hrr : c.regime = .Regime_EL20 ∨ c.regime = .Regime_EL10 := by
    have hv := F.v1
    cases hg : c.regime <;> simp_all [isV1Regime]
  have hw := wp_e0pd_upper F.wpRun hrr h55
  obtain ⟨hf, ht⟩ := el0E0pd1_spec hk
  have hf' : (Register.FeatureImpl.get s.regs)[Sail.Int.toNatChecked (num_of_Feature Feature.FEAT_E0PD)]! = true :=
    hf
  rw [F.e0pd, hw, hf', ite_eq_left rfl]
  obtain ⟨h20, h10⟩ := host0_of_regimeV hreg
  rcases hrr with hg | hg
  · rw [h20 hg, ite_eq_left rfl] at ht
    rw [hg]; unfold tcrE0pd1; rw [ht]; rfl
  · rw [h10 hg] at ht
    simp only [Bool.false_eq_true, ite_false] at ht
    rw [hg]; unfold tcrE0pd1; rw [ht]; rfl

end IsaWitness.Std.Cycle.Proof.S3StraddleBridge
