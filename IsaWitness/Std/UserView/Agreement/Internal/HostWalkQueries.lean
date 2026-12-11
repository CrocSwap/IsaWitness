/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.UserView.El0ReleaseQueries
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Kit.Translate.Internal.Equiv

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Regime IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 20000

theorem hostGranule (tg : TGx) (s : State) : runVal (AArch64_HaveS1TG tg) s = some true := by
  cases tg <;> rfl

theorem hostNoOverlay {s : State} (absent : featureAt s.regs .FEAT_S1POE = false) (nv : BitVec 1) :
    runVal (AArch64_S1E0POEnabled .Regime_EL20 nv) s = some false := by
  have test : HaveS1POExt () s = .ok false s := (feature_run .FEAT_S1POE s).trans (by rw [absent])
  have actual : AArch64_S1E0POEnabled .Regime_EL20 nv s = .ok false s := by
    unfold AArch64_S1E0POEnabled
    refine (bind_okS (a := ()) (s' := s) rfl).trans ?_
    rw [bind_okS test]
    rfl
  simp only [runVal, actual]

theorem hostSizeBounds {s : State} (large : featureAt s.regs .FEAT_LVA = false)
    (larger : featureAt s.regs .FEAT_LVA3 = false) (small : featureAt s.regs .FEAT_TTST = true) (tg : TGx) :
    ∃ lo hi : Int, runVal (AArch64_S1MinTxSZ .Regime_EL20 0#1 0#1 tg) s = some lo ∧
      runVal (AArch64_MaxTxSZ tg) s = some hi ∧ lo ≤ 16 ∧ 16 ≤ hi := by
  have minQ : runVal (AArch64_S1MinTxSZ .Regime_EL20 0#1 0#1 tg) s = some (16 : Int) := by
    simp [runVal, AArch64_S1MinTxSZ, Have56BitVAExt, Have52BitVAExt, larger, large,
      bind, EStateM.bind, pure, EStateM.pure]
  cases tg with
  | TGx_4KB => refine ⟨16, 48, minQ, ?_, by decide, by decide⟩; simp [runVal, AArch64_MaxTxSZ, HaveSmallTranslationTableExt, small, bind, EStateM.bind, pure, EStateM.pure]
  | TGx_16KB => refine ⟨16, 48, minQ, ?_, by decide, by decide⟩; simp [runVal, AArch64_MaxTxSZ, HaveSmallTranslationTableExt, small, bind, EStateM.bind, pure, EStateM.pure]
  | TGx_64KB => refine ⟨16, 47, minQ, ?_, by decide, by decide⟩; simp [runVal, AArch64_MaxTxSZ, HaveSmallTranslationTableExt, small, bind, EStateM.bind, pure, EStateM.pure]


theorem hostCaches {s : State} (c : _get_SCTLR_EL2_Type_C (Register.SCTLR_EL2.get s.regs) = 1#1)
    (i : _get_SCTLR_EL2_Type_I (Register.SCTLR_EL2.get s.regs) = 1#1) :
    runVal (AArch64_S1DCacheEnabled .Regime_EL20) s = some true ∧
    runVal (AArch64_S1ICacheEnabled .Regime_EL20) s = some true := by
  constructor
  · change some (_get_SCTLR_EL2_Type_C (Register.SCTLR_EL2.get s.regs) == 1#1) = some true
    rw [c]; rfl
  · change some (_get_SCTLR_EL2_Type_I (Register.SCTLR_EL2.get s.regs) == 1#1) = some true
    rw [i]; rfl

theorem hostOutput40 (s : State) (tg : TGx)
    (lpa : featureAt s.regs .FEAT_LPA = false) (lpa2 : featureAt s.regs .FEAT_LPA2 = false)
    (raw : Register.__supported_pa_size.get s.regs = (40 : Int)) :
    runVal (AArch64_PhysicalAddressSize 0#1 2#3 tg) s = some (40 : Int) := by
  let first := bumpState 1478 s
  have seeded : ∃ value, (do let l ← occLabel 1478; undefined_int_at l () : SailM Int) s = .ok value first := ⟨_, rfl⟩
  obtain ⟨_, seed⟩ := seeded
  have lpa' : featureAt first.regs .FEAT_LPA = false := lpa
  have lpa2' : featureAt first.regs .FEAT_LPA2 = false := lpa2
  have slot : __IMPDEF_integer "Maximum Physical Address Size" first = .ok (40 : Int) first := by
    change EStateM.Result.ok (Register.__supported_pa_size.get s.regs) first = _
    rw [raw]
  have pa : AArch64_PAMax () first = .ok (40 : Int) first := by
    unfold AArch64_PAMax
    simp only [bind, EStateM.bind, slot]
    rfl
  have actual : AArch64_PhysicalAddressSize 0#1 2#3 tg s = .ok (40 : Int) first := by
    unfold AArch64_PhysicalAddressSize
    refine (bind_okS seed).trans ?_
    cases tg <;> simp (config := {decide := true}) [Have56BitPAExt, Have52BitIPAAndPASpaceExt,
      Have52BitPAExt, lpa', lpa2', pa, bind, EStateM.bind, pure, EStateM.pure] <;> decide
  simp only [runVal, actual]

/-- The profile's BBM feature fixes the service path. The raw implementation
level selects the nT policy and may differ between matching states. -/
theorem blockFault_from_level {s : State} (bbm : featureAt s.regs .FEAT_BBM = true) :
    runVal (AArch64_BlocknTFaults 0#1 (BitVec.ofNat 64 (1 <<< 16))) s =
      some (Register.__block_bbm_implemented.get s.regs == 1 || Register.__block_bbm_implemented.get s.regs == 2) := by
  have level : __IMPDEF_integer "Block BBM support level" s = .ok (Register.__block_bbm_implemented.get s.regs) s := rfl
  have service : AArch64_BlockBBMSupportLevel () s = .ok (Register.__block_bbm_implemented.get s.regs) s := by
    simp [AArch64_BlockBBMSupportLevel, HaveBlockBBM, bbm, level, bind, EStateM.bind]
  have useBit : __IMPDEF_boolean "BBM level 1 or 2 support nT bit causes Translation Fault" s = .ok true s := rfl
  simp (config := {decide := true}) [runVal, AArch64_BlocknTFaults, HaveBlockBBM, bbm, service, useBit,
    bind, EStateM.bind, ArmFull.assert, PreSail.assert, pure, EStateM.pure]

theorem hostTableValues (s : State) (va : BitVec 64) :
    (∃ e, runVal (AArch64_S1EPD .Regime_EL20 va) s = some e) ∧
      (∃ tt, runVal (AArch64_S1TTBR .Regime_EL20 va) s = some tt) := by
  cases range : AArch64_GetVARange va <;>
    simp only [AArch64_S1EPD, AArch64_S1TTBR, range] <;> constructor <;> exact ⟨_, rfl⟩

end IsaWitness.Std.UserView
end
