/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySveQueries
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySveFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySveEnableFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.PreEq
import IsaWitness.ModelIface.Core.Tools.Pilot.LoopOk
import IsaWitness.ModelIface.Core.Tools.ReadCongr

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! AArch64 entry finishes the optional SVE upper-register zeroing when SME is absent. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.Kit.StepRuntime IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false

omit hMF in
private abbrev FeatureRun (action : SailM Unit) (s : State) : Prop :=
  ∃ t, action s = .ok () t ∧ t.regs.FeatureImpl = s.regs.FeatureImpl

private theorem featureBind {a b : SailM Unit} {s : State} (ha : FeatureRun a s)
    (hb : ∀ t, t.regs.FeatureImpl = s.regs.FeatureImpl → FeatureRun b t) :
    FeatureRun (a >>= fun _ => b) s := by
  obtain ⟨t, ht, hc⟩ := ha
  obtain ⟨out, ho, hp⟩ := hb t hc
  exact ⟨out, by simp only [bind, EStateM.bind, ht, ho], hp.trans hc⟩

omit hMF in
private def forUnit (range : IntRange) (body : Int → SailM Unit) : SailM Unit := do
  for i in range do
    body i

private theorem forUnit_ok (range : IntRange) (body : Int → SailM Unit)
    (hBody : ∀ i t, FeatureRun (body i) t) (s : State) : FeatureRun (forUnit range body) s := by
  let step : (i : Int) → i ∈ range → Unit → SailM (ForInStep Unit) :=
    fun i _ _ => do
      body i
      pure (.yield ())
  have hs : ∀ i h u t, t.regs.FeatureImpl = s.regs.FeatureImpl →
      ∃ result out, step i h u t = .ok result out ∧ out.regs.FeatureImpl = s.regs.FeatureImpl := by
    intro i h u t same
    obtain ⟨out, hr, hf⟩ := hBody i t
    exact ⟨.yield (), out, by simp only [step, bind, EStateM.bind, hr, pure_apply], hf.trans same⟩
  have result := nativeIntRangeLoop_ok (fun t : State => t.regs.FeatureImpl = s.regs.FeatureImpl)
    range () step hs s rfl
  obtain ⟨⟨⟩, out, ho, hf⟩ := result
  refine ⟨out, ?_, hf⟩
  change EStateM.bind (nativeIntRangeLoop range () step) (fun _ => pure ()) s = _
  simp only [EStateM.bind, ho, pure_apply]

omit hMF in
private noncomputable def zeroZ (vl n : Int) : SailM Unit := do
  if ← ConstrainUnpredictableBool .Unpredictable_SVEZEROUPPER then
    let z ← readReg Register._Z
    let old ← readReg Register._Z
    writeReg Register._Z (vectorUpdate z (Sail.Int.toNatChecked n)
      (Sail.BitVec.castWidth (m := 2048) (Sail.BitVec.zeroExtend
        (Sail.BitVec.extractLsb (GetElem?.getElem! old (Sail.Int.toNatChecked n))
          (Sail.Int.toNatChecked (vl -i 1)) 0) MAX_VL)))
  else pure ()

omit hMF in
private noncomputable def zeroP (pl n : Int) : SailM Unit := do
  if ← ConstrainUnpredictableBool .Unpredictable_SVEZEROUPPER then
    let p ← readReg Register._P
    let old ← readReg Register._P
    writeReg Register._P (vectorUpdate p (Sail.Int.toNatChecked n)
      (Sail.BitVec.castWidth (m := 256) (Sail.BitVec.zeroExtend
        (Sail.BitVec.extractLsb (GetElem?.getElem! old (Sail.Int.toNatChecked n))
          (Sail.Int.toNatChecked (pl -i 1)) 0) MAX_PL)))
  else pure ()

omit hMF in
private noncomputable def zeroFfr (pl : Int) : SailM Unit := do
  if ← ConstrainUnpredictableBool .Unpredictable_SVEZEROUPPER then
    let old ← readReg Register._FFR
    writeReg Register._FFR (Sail.BitVec.castWidth (m := 256) (Sail.BitVec.zeroExtend
      (Sail.BitVec.extractLsb old (Sail.Int.toNatChecked (pl -i 1)) 0) MAX_PL))
  else pure ()

omit hMF in
private def entryZeroChoice (s : State) : Bool :=
  oracleChoiceSource.chooseAt .bool (nextLabel 514 s) (bumpState 514 s).choiceState

private theorem entryZeroChoice_run (s : State) :
    ConstrainUnpredictableBool .Unpredictable_SVEZEROUPPER s =
      .ok (entryZeroChoice s) (bumpState 514 s) := rfl

private theorem zeroZ_ok (vl n : Int) (s : State) : FeatureRun (zeroZ vl n) s := by
  unfold FeatureRun
  simp only [zeroZ, bind, EStateM.bind, entryZeroChoice_run]
  split <;> exact ⟨_, rfl, rfl⟩

private theorem zeroP_ok (pl n : Int) (s : State) : FeatureRun (zeroP pl n) s := by
  unfold FeatureRun
  simp only [zeroP, bind, EStateM.bind, entryZeroChoice_run]
  split <;> exact ⟨_, rfl, rfl⟩

private theorem zeroFfr_ok (pl : Int) (s : State) : FeatureRun (zeroFfr pl) s := by
  unfold FeatureRun
  simp only [zeroFfr, bind, EStateM.bind, entryZeroChoice_run]
  split <;> exact ⟨_, rfl, rfl⟩

omit hMF in
private noncomputable def zeroVectorUppers (vl : Int) : SailM Unit := do
  let pl : Int := Int.ediv (Sail.Int.toNatChecked vl) 8
  forUnit [0:31:1]i (zeroZ vl)
  forUnit [0:15:1]i (zeroP pl)
  zeroFfr pl

private theorem zeroVectorUppers_ok (vl : Int) (s : State) : FeatureRun (zeroVectorUppers vl) s :=
    by
  unfold zeroVectorUppers
  refine featureBind (forUnit_ok _ _ (zeroZ_ok vl) s) fun u _ => ?_
  refine featureBind (forUnit_ok _ _ (zeroP_ok _) u) fun v _ => ?_
  exact zeroFfr_ok _ v

omit hMF in
private noncomputable def lowerFP (target_el : BitVec 2) : SailM Bool := do
  if ((target_el == EL3) : Bool)
  then
    (do
      let w__3 ← (( do (EL2Enabled ()) ) : SailM Bool )
      if (w__3 : Bool)
      then
        (do
          (IsFPEnabled EL2))
      else
        (do
          (IsFPEnabled EL1)))
  else
    (do
      if ((target_el == EL2) : Bool)
      then
        (do
          let w__6 ← (( do (ELUsingAArch32 EL2) ) : SailM Bool )
          ArmFull.assert (! w__6) "sail-inputs/03-v8_base.sail:9456.44-9456.45"
          let w__7 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
          if (((_get_HCR_EL2_Type_TGE w__7) == 0#1) : Bool)
          then
            (do
              (IsFPEnabled EL1))
          else
            (do
              (IsFPEnabled EL0)))
      else
        (do
          let w__11 ← (( do
            if (((target_el == EL1) : Bool) : Bool)
            then
              (do
                let w__10 ← (( do (ELUsingAArch32 EL1) ) : SailM Bool )
                (pure (((! w__10) : Bool))))
            else (pure false) ) : SailM Bool )
          ArmFull.assert w__11 "sail-inputs/03-v8_base.sail:9463.63-9463.64"
          (IsFPEnabled EL0)))

omit hMF in
private noncomputable def zeroSmeTail : SailM Unit := do
  let w__26 ← (( do
    if ((← do
         (HaveSME ())) : Bool)
    then
      (do
        let w__25 ← (( do readReg Register.PSTATE ) : SailM ProcState )
        (pure (((w__25.ZA == 1#1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__26 : Bool)
  then
    (do
      let SVL ← (( do (CurrentSVL_read ()) ) : SailM Int )
      let accessiblevecs : Int := (Int.ediv (Sail.Int.toNatChecked (SVL)) 8)
      let w__27 ← (( do (MaxImplementedSVL ()) ) : SailM Int )
      let allvecs : Int := (fdiv_int w__27 8)
      let loop_n_lower : Nat := 0
      let loop_n_upper : Int := (accessiblevecs -i 1)
      (do
        let mut loop_vars := ()
        for n in [loop_n_lower:loop_n_upper:1]i do
          let () := loop_vars
          loop_vars ← do
            let w__28 ← (( do (ConstrainUnpredictableBool .Unpredictable_SMEZEROUPPER) ) :
              SailM Bool )
            if (w__28 : Bool)
            then
              (do
                let w__29 ← (( do readReg Register._ZA ) : SailM (Vector (BitVec 2048) 256) )
                let w__30 ← (( do readReg Register._ZA ) : SailM (Vector (BitVec 2048) 256) )
                writeReg Register._ZA (vectorUpdate w__29 (Sail.Int.toNatChecked (n))
                  (Sail.BitVec.castWidth (m := 2048) (Sail.BitVec.zeroExtend
                    (Sail.BitVec.extractLsb
                      (GetElem?.getElem! w__30 (Sail.Int.toNatChecked (n)))
                      (Sail.Int.toNatChecked ((SVL -i 1))) 0) MAX_VL))))
            else (pure (()))
        (pure loop_vars))
      let loop_n_lower : Int := accessiblevecs
      let loop_n_upper : Int := (allvecs -i 1)
      (do
        let mut loop_vars := ()
        for n in [loop_n_lower:loop_n_upper:1]i do
          let () := loop_vars
          loop_vars ← do
            let w__31 ← (( do (ConstrainUnpredictableBool .Unpredictable_SMEZEROUPPER) ) :
              SailM Bool )
            if (w__31 : Bool)
            then
              (do
                ArmFull.assert ((0 ≤b n) && (n <b 256))
                    "sail-inputs/03-v8_base.sail:9496.69-9496.70"
                let w__32 ← (( do readReg Register._ZA ) : SailM (Vector (BitVec 2048) 256) )
                writeReg Register._ZA (vectorUpdate w__32 (Sail.Int.toNatChecked (n))
                  (Sail.BitVec.castWidth (m := 2048) (Zeros (n := MAX_VL)))))
            else (pure (()))
        (pure loop_vars)))
  else (pure (()))

omit hMF in
private noncomputable def zeroSveStage (target_el : (BitVec 2)) (finish : Int → SailM Unit) : SailM
    Unit := do
  let _lower_enabled ← (( do (undefined_bool_at (← occLabel 682) ()) ) : SailM Bool )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do readReg Register.PSTATE ) : SailM ProcState )
         (pure ((((BitVec.toNat target_el) ≤b (BitVec.toNat w__0.EL)) : Bool)))) : Bool)
    then (pure true)
    else
      (do
        let w__1 ← (( do (IsSVEEnabled target_el) ) : SailM Bool )
        (pure (((! w__1) : Bool)))) ) : SailM Bool )
  if (w__2 : Bool)
  then (pure (()))
  else
    (do
      let lower_enabled ← lowerFP target_el
      if (lower_enabled : Bool)
      then
        (do
          let w__13 ← (( do readReg Register.PSTATE ) : SailM ProcState )
          let w__14 ← (( do (IsSVEEnabled w__13.EL) ) : SailM Bool )
          let VL ← (( do
            if (w__14 : Bool)
            then
              (do
                (CurrentVL_read ()))
            else (pure (128)) ) : SailM Int )
          finish VL)
      else (pure (())))

private theorem bindYieldUnit (action : SailM Unit) :
    (action >>= fun value => pure (ForInStep.yield value)) =
      (action >>= fun _ => pure (ForInStep.yield ())) := by
  congr 1

private theorem maybeZero_split (el : BitVec 2) :
    MaybeZeroSVEUppers el = zeroSveStage el (fun vl => do zeroVectorUppers vl; zeroSmeTail) := by
  simp only [MaybeZeroSVEUppers, zeroSveStage, lowerFP, zeroVectorUppers, zeroZ, zeroP, zeroFfr,
    zeroSmeTail, forUnit, bind_assoc, pure_bind, bind_pure, ite_bind_eq, ite_true, bindYieldUnit]
  try rfl

private theorem lowerFP_ok (el : BitVec 2) (s : State) (hne : el ≠ EL0)
    (h0 : s.regs.PSTATE.EL = EL0) (no0 : featureAt s.regs .FEAT_AA32EL0 = false)
    (no32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ b t, lowerFP el s = .ok b t ∧ t.regs = s.regs := by
  have fp (level : BitVec 2) (u : State) (hu : u.regs = s.regs) :
      ∃ b out, IsFPEnabled level u = .ok b out ∧ out.regs = s.regs := by
    obtain ⟨b, out, hr⟩ := fpEnabled_ok level u (hu ▸ h0) (hu ▸ no0) (hu ▸ no32) (hu ▸ h64)
    have hf := fpEnabled_regs level u
    rw [hr] at hf
    exact ⟨b, out, hr, hf.trans hu⟩
  have one := elUsingAbove_run EL1 s no32 (by decide)
  have two := elUsingAbove_run EL2 s no32 (by decide)
  have en := el2Enabled_run s
  obtain bad | rfl | rfl | rfl := IsaWitness.Std.Kit.Tools.ReadCongr.bv2_cases el
  · exact False.elim (hne bad)
  · obtain ⟨b, t, ht, hf⟩ := fp EL0 (elUsing EL1 s).2 (elUsing_regs EL1 s)
    refine ⟨b, t, ?_, hf⟩
    simp only [EL1] at one ht
    simp (config := {decide := true}) [lowerFP, one, ht, bind, EStateM.bind, pure_apply,
      ArmFull.assert, PreSail.assert, EL1, EL2, EL3]
  · let u := (elUsing EL2 s).2
    have hu : u.regs = s.regs := elUsing_regs EL2 s
    by_cases hBit : _get_HCR_EL2_Type_TGE (s.regs.bank_BitVec_64 .HCR_EL2) = 0#1
    · obtain ⟨value, t, ht, hf⟩ := fp EL1 u hu
      refine ⟨value, t, ?_, hf⟩
      try simp only [EL1, EL2] at ht
      change ELUsingAArch32 (2#2) s = .ok false u at two
      simp (config := {decide := true}) [lowerFP, two, ht, bind, EStateM.bind, pure_apply,
        ArmFull.assert, PreSail.assert, PreSail.readReg_apply, EL1, EL2, EL3, hu, hBit]
    · obtain ⟨value, t, ht, hf⟩ := fp EL0 u hu
      refine ⟨value, t, ?_, hf⟩
      try simp only [EL1, EL2] at ht
      change ELUsingAArch32 (2#2) s = .ok false u at two
      simp (config := {decide := true}) [lowerFP, two, ht, bind, EStateM.bind, pure_apply,
        ArmFull.assert, PreSail.assert, PreSail.readReg_apply, EL1, EL2, EL3, hu, hBit]
  · let u := (el2Enabled s).2
    have hu : u.regs = s.regs := el2Enabled_regs s
    cases h : (el2Enabled s).1
    · obtain ⟨b, t, ht, hf⟩ := fp EL1 u hu
      refine ⟨b, t, ?_, hf⟩
      simp only [EL1, EL2, u] at ht
      simp (config := {decide := true}) [lowerFP, en, h, u, ht, bind, EStateM.bind, pure_apply, EL1,
          EL2, EL3]
    · obtain ⟨b, t, ht, hf⟩ := fp EL2 u hu
      refine ⟨b, t, ?_, hf⟩
      simp only [EL1, EL2, u] at ht
      simp (config := {decide := true}) [lowerFP, en, h, u, ht, bind, EStateM.bind, pure_apply, EL1,
          EL2, EL3]


private theorem zeroAfter_ok (vl : Int) (s : State) (noSme : featureAt s.regs .FEAT_SME = false) :
    ∃ t, (zeroVectorUppers vl >>= fun _ => zeroSmeTail) s = .ok () t := by
  refine Exists.elim (featureBind (zeroVectorUppers_ok vl s) (fun t ht => ?_)) fun t ⟨hr, _⟩ =>
      ⟨t, hr⟩
  have hh : featureAt t.regs .FEAT_SME = false := by simpa [featureAt, ht] using noSme
  exact ⟨t, by simp [zeroSmeTail, HaveSME, feature_run, hh, bind, EStateM.bind, pure_apply], rfl⟩

theorem maybeZeroSVEUppers_ok (el : BitVec 2) (s : State) (hne : el ≠ EL0)
    (h0 : s.regs.PSTATE.EL = EL0) (noSme : featureAt s.regs .FEAT_SME = false)
    (no0 : featureAt s.regs .FEAT_AA32EL0 = false) (no32 : noAArch32Above s.regs)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) (ready : ImplementationParametersWellFormed
        s.regs) :
    ∃ t, MaybeZeroSVEUppers el s = .ok () t := by
  let u := bumpState 682 s
  have hu : u.regs = s.regs := rfl
  have lt : 0 < el.toNat := Nat.pos_of_ne_zero (fun h => hne (BitVec.eq_of_toNat_eq h))
  have above : (el.toNat ≤b u.regs.PSTATE.EL.toNat) = false := by
    change decide (el.toNat ≤ u.regs.PSTATE.EL.toNat) = false
    simpa [hu, h0, EL0] using Nat.not_le_of_lt lt
  obtain ⟨enabled, v, hv⟩ := sveEnabled_ok el u h0 noSme no32 aa64
  have hvRegs := sveEnabled_regs el u
  rw [hv] at hvRegs
  change v.regs = u.regs at hvRegs
  have regsV := hvRegs.trans hu
  have readP (x : State) : ArmFull.readReg Register.PSTATE x = .ok x.regs.PSTATE x := rfl
  have step : MaybeZeroSVEUppers el s =
      (if enabled then do
        let lower ← lowerFP el
        if lower then
          let p ← readReg Register.PSTATE
          let cur ← IsSVEEnabled p.EL
          let len ← (if cur then CurrentVL_read () else pure 128)
          zeroVectorUppers len
          zeroSmeTail
        else pure ()
      else pure ()) v := by
    rw [maybeZero_split]
    have hd : (do let l ← occLabel 682; undefined_bool_at l ()) s =
        .ok (oracleChoiceSource.chooseAt .bool (nextLabel 682 s) u.choiceState) u := rfl
    dsimp only [u] at hv above
    simp only [zeroSveStage, bind, EStateM.bind, occLabel_run, PreSail.undefined_bool_at,
        PreSail.chooseAt,
      get, getThe, EStateM.get, MonadStateOf.get, pure_apply, readP, above, hv,
      Bool.false_eq_true, ite_false, Bool.not_eq_true']
    cases enabled <;> simp [pure_apply]
  rw [step]
  cases enabled
  · exact ⟨v, rfl⟩
  · obtain ⟨lower, w, hw, hRegs⟩ := lowerFP_ok el v hne (regsV ▸ h0) (regsV ▸ no0) (regsV ▸ no32)
      (regsV ▸ aa64)
    have regsW := hRegs.trans regsV
    have elW : w.regs.PSTATE.EL = EL0 := regsW ▸ h0
    cases lower
    · exact ⟨w, by simp [bind, EStateM.bind, hw, pure_apply]⟩
    · obtain ⟨curr, x, hx⟩ := sveEnabled_ok EL0 w (regsW ▸ h0) (regsW ▸ noSme) (regsW ▸ no32) (regsW
        ▸ aa64)
      have fh := sveEnabled_regs EL0 w
      rw [hx] at fh
      change x.regs = w.regs at fh
      have regsX := fh.trans regsW
      cases curr
      · obtain ⟨out, ho⟩ := zeroAfter_ok 128 x (regsX ▸ noSme)
        refine ⟨out, ?_⟩
        simp only [ite_true, bind, EStateM.bind, hw, readP, elW, hx, Bool.false_eq_true, ite_false,
            pure_apply] at ⊢
        simpa only [bind, EStateM.bind] using ho
      · have len := SimdLength.currentLength_run x (regsX ▸ h0) (regsX ▸ no32) (regsX ▸ aa64) (regsX
          ▸ ready)
        let y := BtiStep.bumpsState (SimdLength.lengthSites (SimdAccess.streaming x.regs) x.regs) x
        have regsY : y.regs = s.regs := (BtiStep.bumpsState_regs _ x).trans regsX
        change CurrentVL_read () x = .ok (SimdLength.lengthAt x.regs) y at len
        obtain ⟨out, ho⟩ := zeroAfter_ok (SimdLength.lengthAt x.regs) y (regsY ▸ noSme)
        refine ⟨out, ?_⟩
        simp only [ite_true, bind, EStateM.bind, hw, readP, elW, hx, len, pure_apply]
        simpa only [bind, EStateM.bind] using ho

end IsaWitness.Std.Exception
end

