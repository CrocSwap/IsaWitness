/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.TwoRunFetch
import IsaWitness.Release.Export.SveV1.Step

/-!
# [X] `Release.Export.WalkCongr`: Closed Single-Run Walk Congruence & Weakened Two-Run Pair

Re-exports the CT walk congruence (b) top-level theorems with the closed `StepFacts` instance
(`IsaWitness.Std.SveV1.stepSupplier`) discharged so downstream CT proofs carry zero `[StepFacts]`
premises and require only `WalkRegsEq` (95 finite bank registers + `publicPstate`, `FeatureImpl`,
`VariantImplemented`, `TSTATE`) instead of `UserContentRegsEq` (~800 non-user registers).
-/

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
set_option autoImplicit false

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

/-- Closed `TScope`-scoped single-run register congruence of `AArch64_TranslateAddress`. -/
theorem translateAddress_walkCongr_closed (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : Bool) (size : Int) (el : acc.el = EL0) :
    WalkCongrOn TScope (AArch64_TranslateAddress va acc aligned size) :=
  translateAddress_walkCongr va acc aligned size el

/-- Closed O12: `AArch64_TranslateAddress` shape agreement under `pubMem`-only memory agreement
    (tables public; secret memory outside `pubMem` may differ arbitrarily; 0 `[StepFacts]`). -/
theorem translateAddress_ok_transfer_pubMem_closed
    {pubMem : Nat → Prop} {s1 s2 t1 : State} {va : BitVec 64} {acc : AccessDescriptor}
    {aligned : Bool} {size : Int} {ad : AddressDescriptor}
    (hs1 : TScope s1) (hel : acc.el = EL0) (hsame : SamePub pubMem s1 s2)
    (hrun1 : AArch64_TranslateAddress va acc aligned size s1 = .ok ad t1)
    (hreads : ∀ pa ∈ (eventDelta s1 t1).flatMap readBytes, pubMem pa) :
    ∃ t2, AArch64_TranslateAddress va acc aligned size s2 = .ok ad t2 ∧ SamePub pubMem t1 t2 :=
  translateAddress_ok_transfer_pubMem hs1 hel hsame hrun1 hreads

/-- Closed shape agreement for `AArch64_TranslateAddress` under `TScope` and `SameNonReg`. -/
theorem translateAddress_ok_transfer_closed
    {s1 s2 t1 : State} {va : BitVec 64} {acc : AccessDescriptor} {aligned : Bool} {size : Int}
    {ad : AddressDescriptor}
    (hs1 : TScope s1) (hel : acc.el = EL0) (hsame : SameNonReg s1 s2)
    (hrun1 : AArch64_TranslateAddress va acc aligned size s1 = .ok ad t1) :
    ∃ t2, AArch64_TranslateAddress va acc aligned size s2 = .ok ad t2 ∧
      SamePub (fun _ => True) t1 t2 :=
  translateAddress_ok_transfer hs1 hel hsame hrun1

/-- Closed weakened `WalkLeakDetermined`: requires only `WalkRegsEq`, not `UserContentRegsEq`. -/
theorem walkLeak_of_releaseControls_weak_closed (release : State → Prop)
    (controls : ∀ s, release s →
      runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
      _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
      _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1) :
    WalkLeakDeterminedWeak release :=
  walkLeak_of_releaseControls_weak release controls

/-- Closed direct drop-in two-run translation pair requiring only `WalkRegsEq`. -/
theorem translateAddress_pair_weak_closed
    {s1 s2 t1 t2 : State} {va : BitVec 64} {acc : AccessDescriptor} {aligned : Bool} {size : Int}
    {ad1 ad2 : AddressDescriptor}
    (hreg : runVal (TranslationRegime EL0) s1 = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s1.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s1.regs) = 0#1)
    (htlb : Register.__tlb_enabled.get s1.regs = false)
    (hrme : featureAt s1.regs .FEAT_RME = false)
    (hel : acc.el = EL0)
    (hwregs : WalkRegsEq s1.regs s2.regs)
    (hcs : s1.choiceState = s2.choiceState)
    (hocc : s1.choiceOcc = s2.choiceOcc)
    (hrun1 : AArch64_TranslateAddress va acc aligned size s1 = .ok ad1 t1)
    (hrun2 : AArch64_TranslateAddress va acc aligned size s2 = .ok ad2 t2)
    (hmem : ∀ pa ∈ (eventDelta s1 t1).flatMap readBytes, memOf s1 pa = memOf s2 pa) :
    ad1 = ad2 ∧ (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      WalkRegsEq t1.regs t2.regs ∧ t1.choiceState = t2.choiceState ∧
      t1.choiceOcc = t2.choiceOcc ∧
      ∀ pa, memOf s1 pa = memOf s2 pa → memOf t1 pa = memOf t2 pa :=
  translateAddress_pair_weak hreg hmde hhde htlb hrme hel hwregs hcs hocc hrun1 hrun2 hmem

/-- Closed `WalkCongr` for `CreateAccDescIFetch ()`. -/
theorem congrCreateAccDescIFetch_closed : WalkCongr (CreateAccDescIFetch ()) :=
  congrCreateAccDescIFetch


/-- Closed two-sided O12 shape agreement for `AArch64_TranslateAddress` under `pubMem`-only
    memory agreement (0 `[StepFacts]`). -/
theorem translateAddress_shape_iff_pubMem_closed
    {pubMem : Nat → Prop} {s1 s2 : State} {va : BitVec 64} {acc : AccessDescriptor}
    {aligned : Bool} {size : Int} {ad : AddressDescriptor}
    (hs1 : TScope s1) (hs2 : TScope s2) (hel : acc.el = EL0) (hsame : SamePub pubMem s1 s2)
    (hreads1 : ∀ t1, AArch64_TranslateAddress va acc aligned size s1 = .ok ad t1 →
      ∀ pa ∈ (eventDelta s1 t1).flatMap readBytes, pubMem pa)
    (hreads2 : ∀ t2, AArch64_TranslateAddress va acc aligned size s2 = .ok ad t2 →
      ∀ pa ∈ (eventDelta s2 t2).flatMap readBytes, pubMem pa) :
    (∃ t1, AArch64_TranslateAddress va acc aligned size s1 = .ok ad t1) ↔
    (∃ t2, AArch64_TranslateAddress va acc aligned size s2 = .ok ad t2) :=
  translateAddress_shape_iff_pubMem hs1 hs2 hel hsame hreads1 hreads2

/-- Closed `cfgAt` congruence under `WalkRegsEq` (0 `[StepFacts]`). -/
theorem cfgAt_eq_of_walkRegsEq_closed {s1 s2 : State} (hw : WalkRegsEq s1.regs s2.regs)
    (va : BitVec 64) : cfgAt s1 va = cfgAt s2 va :=
  cfgAt_eq_of_walkRegsEq hw va

end IsaWitness.Release.Export.WalkCongr
