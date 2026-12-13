/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryProfileOwnerRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCatchRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.AbortHandoff
public import IsaWitness.ModelIface.Arch.Exception.Feat
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryProfileReads
public import IsaWitness.ModelIface.Core.Tools.ReadCongr

/-! Statistical profiling eligibility returns at a nonzero AArch64 exception target. -/

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime

namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

private theorem drawSecurity_ok (l : ChoiceLabel) (s : State) :
    ∃ v, undefined_SecurityState l () s = .ok v s := by
  exact ⟨_, rfl⟩

omit hMF in
private def profileTge : SailM Bool := do
  if ← EL2Enabled () then
    let hcr ← readReg Register.HCR_EL2
    pure (_get_HCR_EL2_Type_TGE hcr == 1#1)
  else pure false

omit hMF in
private def profileGate (el : BitVec 2) : SailM Bool := do
  let tge_set ← profileTge
  let w__7 ← (( do (ProfilingBufferOwner ()) ) : SailM (SecurityState × (BitVec 2)) )
  let (tup__0, tup__1) := (w__7 : (SecurityState × (BitVec 2)))
  let owning_ss : SecurityState := tup__0
  let owning_el : (BitVec 2) := tup__1
  let w__9 ← (( do
    if ((((BitVec.toNat owning_el) <b (BitVec.toNat el)) || (tge_set && (owning_el == EL1))) : Bool)
    then (pure true)
    else
      (do
        let w__8 ← (( do (SecurityStateAtEL el) ) : SailM SecurityState )
        (pure (((bne owning_ss w__8) : Bool)))) ) : SailM Bool )
  if (w__9 : Bool)
  then (pure (false))
  else
    (do
      let spe_bit ← (( do (undefined_bitvector_at (← occLabel 592) 1) ) : SailM (BitVec 1) )
      let questionMark := el
      let spe_bit ← (( do
        if ((questionMark == EL3) : Bool)
        then
          (do
            (Unreachable ())
            (pure (spe_bit)))
        else
          (do
            if ((questionMark == EL2) : Bool)
            then
              (do
                let w__10 ← (( do readReg Register.PMSCR_EL2 ) : SailM (BitVec 64) )
                let spe_bit := ((_get_PMSCR_EL2_Type_E2SPE w__10) : (BitVec 1))
                (pure (spe_bit)))
            else
              (do
                if ((questionMark == EL1) : Bool)
                then
                  (do
                    let w__11 ← (( do readReg Register.PMSCR_EL1 ) : SailM (BitVec 64) )
                    let spe_bit := ((_get_PMSCR_EL1_Type_E1SPE w__11) : (BitVec 1))
                    (pure (spe_bit)))
                else
                  (do
                    if ((questionMark == EL0) : Bool)
                    then
                      (do
                        if (tge_set : Bool)
                        then
                          (do
                            let w__12 ← (( do readReg Register.PMSCR_EL2 ) : SailM (BitVec 64) )
                            (pure ((_get_PMSCR_EL2_Type_E0HSPE w__12))))
                        else
                          (do
                            let w__13 ← (( do readReg Register.PMSCR_EL1 ) : SailM (BitVec 64) )
                            (pure ((_get_PMSCR_EL1_Type_E0SPE w__13)))))
                    else (pure (spe_bit))))) ) : SailM (BitVec 1) )
      (pure ((spe_bit == 1#1))))

private theorem profileTge_ok (s : State) :
    ∃ b t, profileTge s = .ok b t ∧ t.regs = s.regs := by
  let t := (el2Enabled s).2
  have e : EL2Enabled () s = .ok (el2Enabled s).1 t := el2Enabled_run s
  refine ⟨if (el2Enabled s).1 then _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get t.regs) == 1#1 else
      false,
    t, ?_, el2Enabled_regs s⟩
  cases h : (el2Enabled s).1 <;>
    simp [profileTge, bind, EStateM.bind, e, h, PreSail.readReg_apply, pure_apply]

private theorem profileGate_ok (el : BitVec 2) (s : State) (hne : el ≠ EL0)
    (noRme : featureAt s.regs .FEAT_RME = false) (no32 : noAArch32Above s.regs)
    (enabled : el = EL2 → (el2Enabled s).1 = true) :
    ∃ b t, profileGate el s = .ok b t := by
  obtain ⟨tge, u, hu, hRegs⟩ := profileTge_ok s
  obtain ⟨ss, own, v, hv, hvu, hOwn⟩ := profilingOwner_ok u (hRegs ▸ noRme)
  have hvRegs := hvu.trans hRegs
  have hen : el = EL2 → (el2Enabled v).1 = true := fun h =>
    (IsaWitness.Std.Exception.el2Enabled_congr s v hvRegs no32.2.2).trans (enabled h)
  obtain ⟨security, w, hw, _⟩ := securityAtEL_noRme_class el v (hvRegs ▸ noRme) (hvRegs ▸ no32) hen
  rcases IsaWitness.Std.Kit.Tools.ReadCongr.bv2_cases el with rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · cases tge <;> rcases hOwn with rfl | rfl <;>
      simp (config := {decide := true}) [-Bool.exists_bool, profileGate, bind, EStateM.bind, hu, hv,
          hw, EL1, EL2, EL3, EL0,
        pure_apply, occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
            EStateM.get,
        MonadStateOf.get, PreSail.readReg_apply] <;>
      (first | split <;> exact ⟨_, _, rfl⟩ | exact ⟨_, _, rfl⟩)
  · cases tge <;> rcases hOwn with rfl | rfl <;>
      simp (config := {decide := true}) [-Bool.exists_bool, profileGate, bind, EStateM.bind, hu, hv,
          hw, EL1, EL2, EL3, EL0,
        pure_apply, occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
            EStateM.get,
        MonadStateOf.get, PreSail.readReg_apply] <;>
      (first | split <;> exact ⟨_, _, rfl⟩ | exact ⟨_, _, rfl⟩)
  · cases tge <;> rcases hOwn with rfl | rfl <;>
      simp (config := {decide := true}) [-Bool.exists_bool, profileGate, bind, EStateM.bind, hu, hv,
          EL1, EL2, EL3, EL0, pure_apply]


theorem statisticalProfile_entry_ok (el : BitVec 2) (s : State) (hne : el ≠ EL0)
    (noRme : featureAt s.regs .FEAT_RME = false) (no32 : noAArch32Above s.regs)
    (a64 : featureAt s.regs .FEAT_AA64EL0 = true) (current64 : s.regs.PSTATE.nRW = 0#1)
    (enabled : el = EL2 → (el2Enabled s).1 = true) :
    ∃ b t, StatisticalProfilingEnabled__1 el s = .ok b t ∧ t.regs = s.regs := by
  let u := bumpState 591 (bumpState 590 s)
  have hu : u.regs = s.regs := rfl
  obtain ⟨_, hd⟩ := drawSecurity_ok (nextLabel 591 (bumpState 590 s)) u
  have hSpe : HaveStatisticalProfiling () u = .ok (featureAt s.regs .FEAT_SPE) u :=
    by simp only [HaveStatisticalProfiling, feature_run, hu]
  have hA64 : UsingAArch32 () u = .ok false u :=
    usingAArch32_false u (hu ▸ current64) (by simp [hu, a64])
  obtain ⟨b, v, hv, hvu⟩ := profilingBuffer_ok u (hu ▸ noRme)
  have hvRegs := hvu.trans hu
  have hen : el = EL2 → (el2Enabled v).1 = true := fun h =>
    (IsaWitness.Std.Exception.el2Enabled_congr s v hvRegs no32.2.2).trans (enabled h)
  obtain ⟨answer, t, ht⟩ := profileGate_ok el v hne (hvRegs ▸ noRme) (hvRegs ▸ no32) hen
  suffices ∃ value out, StatisticalProfilingEnabled__1 el s = .ok value out by
    obtain ⟨value, out, hr⟩ := this
    have frame := Iesb.profilingAt_regs el s
    rw [hr] at frame
    exact ⟨value, out, hr, frame⟩
  cases hFeat : featureAt s.regs .FEAT_SPE
  · refine ⟨false, u, ?_⟩
    simp [StatisticalProfilingEnabled__1, bind, EStateM.bind, occLabel_run,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, EStateM.get, MonadStateOf.get,
      pure_apply, show bumpState 591 (bumpState 590 s) = u from rfl, hd, hSpe, hFeat]
  · cases b
    · refine ⟨false, v, ?_⟩
      simp [StatisticalProfilingEnabled__1, bind, EStateM.bind, occLabel_run,
        PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, EStateM.get,
            MonadStateOf.get,
        pure_apply, show bumpState 591 (bumpState 590 s) = u from rfl, hd, hSpe, hFeat, hA64, hv]
    · refine ⟨answer, t, ?_⟩
      simp only [StatisticalProfilingEnabled__1, bind, EStateM.bind, occLabel_run,
        PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, EStateM.get,
            MonadStateOf.get,
        pure_apply, show bumpState 591 (bumpState 590 s) = u from rfl, hd, hSpe, hFeat,
        Bool.not_true, Bool.false_eq_true, ite_false, hA64, hv]
      simpa only [profileGate, profileTge, bind, EStateM.bind, pure_apply,
          PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, EStateM.get,
          MonadStateOf.get] using ht

end IsaWitness.Std.Exception

