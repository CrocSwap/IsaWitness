/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.GprPairBttCatalogue
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.GprPairBttCatalogue
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdpswNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairIndexNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadCross
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StoreCross
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairQuantity
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Mem
open IsaWitness.Std.Regime IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
    IsaWitness.Std.Mem.Store
open IsaWitness.Std.Exception
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false

variable {context : State → Prop}
    {readBacking writeBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}
    {signedBacking : BitVec 64 → AccessDescriptor → State → Prop}

open Forms.LoadStore.LdpOffset in
private theorem ldpOffset_branch_noME {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (backing : let cut := ldpEntryState x s
      let atBase := pairBaseState cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := ldpEntryState x s
  have cutRegs : cut.regs = (loadDecodeState form [] s).regs := by
    unfold cut ldpEntryState
    split
    · exact IsaWitness.Std.Regime.bump_regs _ _
    · rfl
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine ldpOffset_noME x s ready off lse
    (configuration.stackEntry s cut x.Rn cutRegs ready off encoding matched) ?_ ?_
  · dsimp only
    intro ordinary
    unfold PairLoadReady
    dsimp only
    intro spOK
    let atRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
    have regs := (pairTransfer_regs cut x.Rn).trans cutRegs
    have gpr : (pairLoadAccess (tc x) cut).acctype = .AccessType_GPR := rfl
    have data : DataLoadAcc (pairLoadAccess (tc x) cut) := ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl⟩
    exact configuration.read s regs ready off encoding matched (backing ordinary spOK) data gpr rfl
      (by unfold dsz; split <;> decide)
  · exact configuration.bumpedBti s cut cutRegs ready off encoding matched


open Forms.LoadStore.StpOffset in
private theorem stpOffset_branch_noME {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := loadDecodeState form [] s
      let atBase := pairBaseState cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := bigEndState (bumpState 4459 baseRead)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + offset x) (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := loadDecodeState form [] s
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine stpOffset_noME x s ready off lse
    (configuration.stackEntry s cut x.Rn rfl ready off encoding matched) ?_
    (configuration.bti [] s ready off encoding matched)
  dsimp only
  intro ordinary
  unfold PairStoreReady
  dsimp only
  intro spOK
  let baseRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
  let sampled := bumpState 4459 baseRead
  let atWrite := bigEndState sampled
  have regs : atWrite.regs = cut.regs :=
    (frame_bigEndState sampled).1.trans (pairTransfer_regs cut x.Rn)
  have gpr : (pairStoreAccess (tc x) cut).acctype = .AccessType_GPR := rfl
  have acc : StoreAcc (pairStoreAccess (tc x) cut) :=
    ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact configuration.write s regs ready off encoding matched (scope ordinary spOK) acc gpr _
    (by unfold dsz; split <;> decide)


open Forms.LoadStore.LdpPost in
private theorem ldpPost_branch_noME {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead base (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let before := loadDecodeState form [] s
  let early := indexedEodState 1208 (ovWB x) before
  let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) before
  have cutRegs := pairIndexLoadEntry_regs (ovWB x) (ovLDP x) before
  have earlyRegs := indexedEodState_regs 1208 (ovWB x) before
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine ldpPost_noME x s ready off lse
    (configuration.stackEntry s cut x.Rn cutRegs ready off encoding matched) ?_
    (configuration.bumpedBti s early earlyRegs ready off encoding matched)
    (configuration.bumpedBti s cut cutRegs ready off encoding matched)
  dsimp only
  intro ordinary
  unfold PairIndexLoadReady
  dsimp only
  intro spOK
  let atRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
  have regs := (pairTransfer_regs cut x.Rn).trans cutRegs
  have gpr : (pairLoadAccess (tc x) cut).acctype = .AccessType_GPR := rfl
  have data : DataLoadAcc (pairLoadAccess (tc x) cut) := ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl⟩
  exact configuration.read s regs ready off encoding matched (scope ordinary spOK) data gpr rfl
    (by unfold dsz; split <;> decide)

open Forms.LoadStore.StpPre in
private theorem stpPre_branch_noME {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := bigEndState (bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU baseRead))
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + offset x) (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let before := loadDecodeState form [] s
  let cut := indexedEodState 1209 (ovST x) before
  have cutRegs := indexedEodState_regs 1209 (ovST x) before
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine stpPre_noME x s ready off lse
    (configuration.stackEntry s cut x.Rn cutRegs ready off encoding matched) ?_
    (configuration.bumpedBti s cut cutRegs ready off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  unfold PairIndexStoreReady
  dsimp only
  intro spOK value
  let baseRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
  let sampled := bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU baseRead)
  let atWrite := bigEndState sampled
  have regs : atWrite.regs = before.regs :=
    (frame_bigEndState sampled).1.trans
      ((pairStoreDataState_regs x.Rn x.Rt x.Rt2 rtU baseRead).trans
       ((pairTransfer_regs cut x.Rn).trans cutRegs))
  have gpr : (pairStoreAccess (tc x) cut).acctype = .AccessType_GPR := rfl
  have acc : StoreAcc (pairStoreAccess (tc x) cut) :=
    ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact configuration.write s regs ready off encoding matched (scope rtU ordinary spOK) acc gpr
      value
    (by unfold dsz; split <;> decide)
open Forms.LoadStore.LdpPre in
private theorem ldpPre_branch_noME {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let before := loadDecodeState form [] s
  let early := indexedEodState 1208 (ovWB x) before
  let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) before
  have cutRegs := pairIndexLoadEntry_regs (ovWB x) (ovLDP x) before
  have earlyRegs := indexedEodState_regs 1208 (ovWB x) before
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine ldpPre_noME x s ready off lse
    (configuration.stackEntry s cut x.Rn cutRegs ready off encoding matched) ?_
    (configuration.bumpedBti s early earlyRegs ready off encoding matched)
    (configuration.bumpedBti s cut cutRegs ready off encoding matched)
  dsimp only
  intro ordinary
  unfold PairIndexLoadReady
  dsimp only
  intro spOK
  let atRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
  have regs := (pairTransfer_regs cut x.Rn).trans cutRegs
  have gpr : (pairLoadAccess (tc x) cut).acctype = .AccessType_GPR := rfl
  have data : DataLoadAcc (pairLoadAccess (tc x) cut) := ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl⟩
  exact configuration.read s regs ready off encoding matched (scope ordinary spOK) data gpr rfl
    (by unfold dsz; split <;> decide)

open Forms.LoadStore.StpPost in
private theorem stpPost_branch_noME {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := bigEndState (bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU baseRead))
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite base (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let before := loadDecodeState form [] s
  let cut := indexedEodState 1209 (ovST x) before
  have cutRegs := indexedEodState_regs 1209 (ovST x) before
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine stpPost_noME x s ready off lse
    (configuration.stackEntry s cut x.Rn cutRegs ready off encoding matched) ?_
    (configuration.bumpedBti s cut cutRegs ready off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  unfold PairIndexStoreReady
  dsimp only
  intro spOK value
  let baseRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
  let sampled := bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU baseRead)
  let atWrite := bigEndState sampled
  have regs : atWrite.regs = before.regs :=
    (frame_bigEndState sampled).1.trans
      ((pairStoreDataState_regs x.Rn x.Rt x.Rt2 rtU baseRead).trans
       ((pairTransfer_regs cut x.Rn).trans cutRegs))
  have gpr : (pairStoreAccess (tc x) cut).acctype = .AccessType_GPR := rfl
  have acc : StoreAcc (pairStoreAccess (tc x) cut) :=
    ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact configuration.write s regs ready off encoding matched (scope rtU ordinary spOK) acc gpr
      value
    (by unfold dsz; split <;> decide)

open Forms.LoadStore.LdpswOffset in
private theorem ldpswOffset_branch_noME {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking) (x : Fields)
        (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := ldpswEntryState x s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ base before, SimdMemoryAddress x.Rn (pairBaseState cut) base before →
        signedBacking (base + offset x) (pairLoadAccess (tc x) cut) before) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := ldpswEntryState x s
  have regs : cut.regs = (loadDecodeState form [] s).regs := by
    unfold cut ldpswEntryState
    split <;> rfl
  have cutState : cut = BtiStep.bumpsState (if ovLDP x then [1197] else [])
      {s with regs := Register.SEE.set form.seeIndex s.regs} := by
    unfold cut ldpswEntryState loadDecodeState
    split <;> rfl
  have bti : TakenBtiEdge cut := by
    rw [cutState]
    exact configuration.bti (if ovLDP x then [1197] else []) s ready off encoding matched
  refine ldpswOffset_noME x s ready off
      (configuration.stackEntry s cut x.Rn regs ready off encoding matched) ?_ bti
  dsimp only
  intro ordinary base before selected
  have regsBefore := (selected.regs.trans (pairBaseState_regs cut)).trans regs
  exact configuration.signedRead s regsBefore ready off encoding matched
    (backing ordinary base before selected) rfl ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl


theorem indexedPairForms_noModelError
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking) :
    ∀ row ∈ indexedPairBranchForms configuration, row.NoModelError := by
  unfold indexedPairBranchForms
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldpPost_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact stpPre_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldpPre_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact stpPost_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldpswOffset_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  intro row present
  exact (List.not_mem_nil present).elim

theorem offsetPairForms_noModelError
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking) :
    ∀ row ∈ offsetPairBranchForms configuration, row.NoModelError := by
  unfold offsetPairBranchForms
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldpOffset_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact stpOffset_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  intro row present
  exact (List.not_mem_nil present).elim

end IsaWitness.Std.UserView.Decode
end
