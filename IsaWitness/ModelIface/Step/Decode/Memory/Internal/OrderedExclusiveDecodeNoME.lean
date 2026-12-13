/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.OrderedExclusiveBttCatalogue
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Ordered
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Ordered.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AtomicReads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.EodProgramNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ExclusiveTransferNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.OrderedTransferNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Regime
open IsaWitness.Std.Forms.LoadStore.Ordered IsaWitness.Std.Forms.LoadStore.Exclusive
open IsaWitness.Std.LdstKit.ExclStoreCU

open IsaWitness.Std.MemStep

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false

/-- Model-error exclusion for the architectural exclusive monitor and transfer programs. -/
structure ExclusiveMemoryNoMEScope (context : State → Prop)
    (loadBacking : BitVec 5 → Nat → Bool → State → Prop)
    (storeBacking : BitVec 5 → Nat → Bool → Bool → State → Prop) : Prop where
  load : ∀ {form : Form} (s cut : State) (rn rt : BitVec 5) (acquire : Bool) (dsz : Nat)
    (_width : dbytes dsz = 4 ∨ dbytes dsz = 8)
    (_decoded : cut.regs = (loadDecodeState form [] s).regs)
    (_ready : UserReady form s) (_off : Debug.Off s)
    (_encoding : ThisInstrA64 s.regs) (_matched : context s)
    (_backing : loadBacking rn (dbytes dsz) acquire cut),
    NoME (exclLoadSingleProg acquire dsz dsz rn rt).run cut
  store : ∀ {form : Form} (s cut : State) (rn rs rt : BitVec 5)
    (release rnUnknown rtUnknown : Bool) (dsz : Nat) (_width : dbytes dsz = 4 ∨ dbytes dsz = 8)
    (_decoded : cut.regs = (loadDecodeState form [] s).regs)
    (_ready : UserReady form s) (_off : Debug.Off s)
    (_encoding : ThisInstrA64 s.regs) (_matched : context s)
    (_backing : storeBacking rn (dbytes dsz) release rnUnknown cut),
    NoME (exclStoreSingleProg release dsz rnUnknown rtUnknown rn rs rt).run cut

private theorem orderedLoadDecodeNoME {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {spec : BtiStep.ExecSpec F}
    (dispatch : BtiStep.DecodeEq encode body form.seeIndex [])
    (execute : MemStep.ExecEqM body spec) (x : F) (s : State)
    (rn rt : BitVec 5) (dsz regsize : Nat)
    (program : spec.prog x = orderedLoadProg dsz regsize false rn rt)
    (ready : UserReady form s) (off : Debug.Off s)
    (taken : TakenBtiEdge (loadDecodeState form [] s))
    (stack : LoadStackEntry rn (orderedBaseState (loadDecodeState form [] s)))
    (memory : let cut := loadDecodeState form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress rn (orderedBaseState cut) va before →
        let action := Mem_read va (dbytes dsz) (orderedAccess .MemOp_LOAD (rn.toNat != 31) cut)
        (∃ v t, action before = .ok v t) ∨
          ∃ t, action before = .error (.User (.Error_ExceptionTaken ())) t) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine noME_a64_bti_at_of_guard x s ready off
    (dispatch real x _ s (BtiStep.ready_see form s ready)) ?_ ((takenBtiEdge_iff _).1 taken)
  dsimp only
  intro ordinary
  let cut := loadDecodeState form [] s
  have result := execute x cut (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))
  rw [program] at result
  exact outcomes_of_eq result (orderedLoadProg_noME dsz regsize rn rt cut stack (memory ordinary))

private theorem orderedStoreDecodeNoME {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {spec : BtiStep.ExecSpec F}
    (dispatch : BtiStep.DecodeEq encode body form.seeIndex [])
    (execute : MemStep.ExecEqM body spec) (x : F) (s : State)
    (rn rt : BitVec 5) (dsz : Nat)
    (program : spec.prog x = orderedStoreProg dsz false rn rt 0)
    (ready : UserReady form s) (off : Debug.Off s)
    (taken : TakenBtiEdge (loadDecodeState form [] s))
    (stack : LoadStackEntry rn (orderedBaseState (loadDecodeState form [] s)))
    (memory : let cut := loadDecodeState form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress rn (orderedBaseState cut) va before →
        let action := Mem_set (BitVec.addInt va 0) (dbytes dsz)
          (orderedAccess .MemOp_STORE (rn.toNat != 31) cut)
          (Sail.BitVec.castWidth (storeData dsz rt before.regs))
        (∃ t, action before = .ok () t) ∨
          ∃ t, action before = .error (.User (.Error_ExceptionTaken ())) t) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine noME_a64_bti_at_of_guard x s ready off
    (dispatch real x _ s (BtiStep.ready_see form s ready)) ?_ ((takenBtiEdge_iff _).1 taken)
  dsimp only
  intro ordinary
  let cut := loadDecodeState form [] s
  have result := execute x cut (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))
  rw [program] at result
  exact outcomes_of_eq result (orderedStoreProg_noME dsz rn rt cut stack (memory ordinary))

private theorem ldar_noME {real : Type} [SailReal real] (x : LDAR.Fields) (s : State)
    (ready : UserReady LDAR.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge (loadDecodeState LDAR.form [] s))
    (stack : LoadStackEntry x.Rn (orderedBaseState (loadDecodeState LDAR.form [] s)))
    (memory : let cut := loadDecodeState LDAR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        let action := Mem_read va (dbytes (LDAR.dsz x))
            (orderedAccess .MemOp_LOAD (x.Rn.toNat != 31) cut)
        (∃ v t, action before = .ok v t) ∨
          ∃ t, action before = .error (.User (.Error_ExceptionTaken ())) t) :
    NoME (__DecodeExecute (real := real) .__A64 (LDAR.encode x)) s :=
  orderedLoadDecodeNoME LDAR.decode_eq
    LDAR.exec_eq x s x.Rn x.Rt (LDAR.dsz x) (LDAR.dsz x) rfl ready off taken stack memory

private theorem ldarb_noME {real : Type} [SailReal real] (x : LDARB.Fields) (s : State)
    (ready : UserReady LDARB.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge (loadDecodeState LDARB.form [] s))
    (stack : LoadStackEntry x.Rn (orderedBaseState (loadDecodeState LDARB.form [] s)))
    (memory : let cut := loadDecodeState LDARB.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        let action := Mem_read va (dbytes 8) (orderedAccess .MemOp_LOAD (x.Rn.toNat != 31) cut)
        (∃ v t, action before = .ok v t) ∨
          ∃ t, action before = .error (.User (.Error_ExceptionTaken ())) t) :
    NoME (__DecodeExecute (real := real) .__A64 (LDARB.encode x)) s :=
  orderedLoadDecodeNoME LDARB.decode_eq
    LDARB.exec_eq x s x.Rn x.Rt 8 32 rfl ready off taken stack memory

private theorem stlr_noME {real : Type} [SailReal real] (x : STLR.Fields) (s : State)
    (ready : UserReady STLR.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge (loadDecodeState STLR.form [] s))
    (stack : LoadStackEntry x.Rn (orderedBaseState (loadDecodeState STLR.form [] s)))
    (memory : let cut := loadDecodeState STLR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        let action := Mem_set (BitVec.addInt va 0) (dbytes (STLR.dsz x))
          (orderedAccess .MemOp_STORE (x.Rn.toNat != 31) cut)
          (Sail.BitVec.castWidth (storeData (STLR.dsz x) x.Rt before.regs))
        (∃ t, action before = .ok () t) ∨
          ∃ t, action before = .error (.User (.Error_ExceptionTaken ())) t) :
    NoME (__DecodeExecute (real := real) .__A64 (STLR.encode x)) s :=
  orderedStoreDecodeNoME STLR.decode_eq
    STLR.exec_eq x s x.Rn x.Rt (STLR.dsz x) rfl ready off taken stack memory

private theorem stlrb_noME {real : Type} [SailReal real] (x : STLRB.Fields) (s : State)
    (ready : UserReady STLRB.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge (loadDecodeState STLRB.form [] s))
    (stack : LoadStackEntry x.Rn (orderedBaseState (loadDecodeState STLRB.form [] s)))
    (memory : let cut := loadDecodeState STLRB.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        let action := Mem_set (BitVec.addInt va 0) (dbytes 8)
          (orderedAccess .MemOp_STORE (x.Rn.toNat != 31) cut)
          (Sail.BitVec.castWidth (storeData 8 x.Rt before.regs))
        (∃ t, action before = .ok () t) ∨
          ∃ t, action before = .error (.User (.Error_ExceptionTaken ())) t) :
    NoME (__DecodeExecute (real := real) .__A64 (STLRB.encode x)) s :=
  orderedStoreDecodeNoME STLRB.decode_eq
    STLRB.exec_eq x s x.Rn x.Rt 8 rfl ready off taken stack memory

private theorem exclusiveLoadDecodeNoME {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {spec : BtiStep.ExecSpec F}
    (dispatch : BtiStep.DecodeEq encode body form.seeIndex []) (execute : MemStep.ExecEqM body spec)
    (x : F) (s : State) (rn rt : BitVec 5) (acquire : Bool) (dsz : Nat)
    (program : spec.prog x = exclLoadSingleProg acquire dsz dsz rn rt)
    (ready : UserReady form s) (off : Debug.Off s)
    (taken : TakenBtiEdge (loadDecodeState form [] s))
    (ordinary : let cut := loadDecodeState form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      NoME (exclLoadSingleProg acquire dsz dsz rn rt).run cut ∧
      NoSee ((exclLoadSingleProg acquire dsz dsz rn rt).run cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine noME_a64_bti_at_of_guard x s ready off
    (dispatch real x _ s (BtiStep.ready_see form s ready)) ?_ ((takenBtiEdge_iff _).1 taken)
  dsimp only
  intro guard
  let cut := loadDecodeState form [] s
  have result := execute x cut (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))
  rw [program] at result
  exact outcomes_of_eq result (ordinary guard)

private theorem exclusiveStoreDecodeNoME {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {decode : Bool → F → Prog}
    (dispatch : EodCases.DecodeEq form encode decode [])
    (x : F) (s : State) (rn rs rt : BitVec 5) (release : Bool) (dsz : Nat)
    (program : ∀ b, decode b x = exclStoreCUProg b release dsz rn rs rt)
    (ready : UserReady form s) (off : Debug.Off s)
    (taken : ∀ t, t.regs = (loadDecodeState form [] s).regs → TakenBtiEdge t)
    (ordinary : let decoded := loadDecodeState form [] s
      let afterRt := if rs.toNat == rt.toNat then bumpState 1193 decoded else decoded
      let rnUnknown := (rs.toNat == rn.toNat) && (rn.toNat != 31)
      let cut := if rnUnknown then bumpState 1190 afterRt else afterRt
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      NoME (exclStoreSingleProg release dsz rnUnknown (rs.toNat == rt.toNat) rn rs rt).run cut ∧
      NoSee ((exclStoreSingleProg release dsz rnUnknown (rs.toNat == rt.toNat) rn rs rt).run cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let flag := featureAt s.regs .FEAT_BTI
  let decoded := loadDecodeState form [] s
  let afterRt := if rs.toNat == rt.toNat then bumpState 1193 decoded else decoded
  let cut := if (rs.toNat == rn.toNat) && (rn.toNat != 31) then bumpState 1190 afterRt else afterRt
  have result : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s = (decode flag x).run
      decoded := by
    simpa only [decoded, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps]
      using dispatch flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ decoded result ?_
  have decodedFeature : featureAt decoded.regs .FEAT_BTI = flag := by
    dsimp only [decoded, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have rtRegs : afterRt.regs = decoded.regs := by dsimp only [afterRt]; split <;> rfl
  have endRegs : cut.regs = afterRt.regs := by dsimp only [cut]; split <;> rfl
  rw [program]
  unfold exclStoreCUProg
  let rtUnknown := rs.toNat == rt.toNat
  let rnUnknown := (rs.toNat == rn.toNat) && (rn.toNat != 31)
  refine exclusiveCu_selected_noME _ rtUnknown flag _ decoded decodedFeature taken ?_
  dsimp only
  refine exclusiveCu_selected_noME _ rnUnknown flag _ afterRt (rtRegs ▸ decodedFeature)
    (fun t same => taken t (same.trans rtRegs)) ?_
  dsimp only
  have same := endRegs.trans rtRegs
  refine eodProgram_noME flag _ cut (same ▸ decodedFeature) (taken cut same) ?_
  intro guard
  have feature := same ▸ decodedFeature
  exact ordinary (guard.imp (fun no => feature.trans no) id)

private theorem ldxr_noME {real : Type} [SailReal real] (x : LDXR.Fields) (s : State)
    (ready : UserReady LDXR.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge (loadDecodeState LDXR.form [] s))
    (ordinary : let cut := loadDecodeState LDXR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      NoME (exclLoadSingleProg false (LDXR.dsz x) (LDXR.dsz x) x.Rn x.Rt).run cut ∧
      NoSee ((exclLoadSingleProg false (LDXR.dsz x) (LDXR.dsz x) x.Rn x.Rt).run cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (LDXR.encode x)) s :=
  exclusiveLoadDecodeNoME LDXR.decode_eq LDXR.exec_eq
    x s x.Rn x.Rt false (LDXR.dsz x) rfl ready off taken ordinary

private theorem ldaxr_noME {real : Type} [SailReal real] (x : LDAXR.Fields) (s : State)
    (ready : UserReady LDAXR.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge (loadDecodeState LDAXR.form [] s))
    (ordinary : let cut := loadDecodeState LDAXR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      NoME (exclLoadSingleProg true (LDAXR.dsz x) (LDAXR.dsz x) x.Rn x.Rt).run cut ∧
      NoSee ((exclLoadSingleProg true (LDAXR.dsz x) (LDAXR.dsz x) x.Rn x.Rt).run cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (LDAXR.encode x)) s :=
  exclusiveLoadDecodeNoME LDAXR.decode_eq LDAXR.exec_eq
    x s x.Rn x.Rt true (LDAXR.dsz x) rfl ready off taken ordinary

private theorem stxr_noME {real : Type} [SailReal real] (x : STXR.Fields) (s : State)
    (ready : UserReady STXR.form s) (off : Debug.Off s)
    (taken : ∀ t, t.regs = (loadDecodeState STXR.form [] s).regs → TakenBtiEdge t)
    (ordinary : let decoded := loadDecodeState STXR.form [] s
      let afterRt := if x.Rs.toNat == x.Rt.toNat then bumpState 1193 decoded else decoded
      let rnUnknown := (x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31)
      let cut := if rnUnknown then bumpState 1190 afterRt else afterRt
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      NoME (exclStoreSingleProg false (STXR.dsz x) rnUnknown (x.Rs.toNat == x.Rt.toNat) x.Rn x.Rs
            x.Rt).run cut ∧
      NoSee ((exclStoreSingleProg false (STXR.dsz x) rnUnknown (x.Rs.toNat == x.Rt.toNat) x.Rn x.Rs
              x.Rt).run cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (STXR.encode x)) s :=
  exclusiveStoreDecodeNoME STXR.decode_eq x s x.Rn x.Rs x.Rt false (STXR.dsz x)
    (fun _ => rfl) ready off taken ordinary

private theorem stlxr_noME {real : Type} [SailReal real] (x : STLXR.Fields) (s : State)
    (ready : UserReady STLXR.form s) (off : Debug.Off s)
    (taken : ∀ t, t.regs = (loadDecodeState STLXR.form [] s).regs → TakenBtiEdge t)
    (ordinary : let decoded := loadDecodeState STLXR.form [] s
      let afterRt := if x.Rs.toNat == x.Rt.toNat then bumpState 1193 decoded else decoded
      let rnUnknown := (x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31)
      let cut := if rnUnknown then bumpState 1190 afterRt else afterRt
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      NoME (exclStoreSingleProg true (STLXR.dsz x) rnUnknown (x.Rs.toNat == x.Rt.toNat) x.Rn x.Rs
            x.Rt).run cut ∧
      NoSee ((exclStoreSingleProg true (STLXR.dsz x) rnUnknown (x.Rs.toNat == x.Rt.toNat) x.Rn x.Rs
              x.Rt).run cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (STLXR.encode x)) s :=
  exclusiveStoreDecodeNoME STLXR.decode_eq x s x.Rn x.Rs x.Rt true (STLXR.dsz x)
    (fun _ => rfl) ready off taken ordinary

variable {context : State → Prop}
    {readBacking writeBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}
    {loadBacking : BitVec 5 → Nat → Bool → State → Prop}
    {storeBacking : BitVec 5 → Nat → Bool → Bool → State → Prop}

private theorem ldar_branch_noME {real : Type} [SailReal real]
    (configuration : OrderedMemoryBranchScope context readBacking writeBacking) (x : LDAR.Fields)
        (s : State)
    (ready : UserReady LDAR.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := loadDecodeState LDAR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        readBacking before va (dbytes (LDAR.dsz x))
          (orderedAccess .MemOp_LOAD (x.Rn.toNat != 31) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (LDAR.encode x)) s := by
  have width : dbytes (LDAR.dsz x) = 1 ∨ dbytes (LDAR.dsz x) = 2 ∨ dbytes (LDAR.dsz x) = 4 ∨
      dbytes (LDAR.dsz x) = 8 ∨ dbytes (LDAR.dsz x) = 16 := by
    unfold LDAR.dsz
    split <;> decide
  let cut := loadDecodeState LDAR.form [] s
  refine ldar_noME x s ready off
    (configuration.takenBti s ready off encoding matched)
    (configuration.stackEntry x.Rn s ready off encoding matched) ?_
  dsimp only
  intro guard va before selected
  exact configuration.read s x.Rn (LDAR.dsz x) va before ready off encoding matched
    width selected (backing guard va before selected)

private theorem ldarb_branch_noME {real : Type} [SailReal real]
    (configuration : OrderedMemoryBranchScope context readBacking writeBacking) (x : LDARB.Fields)
        (s : State)
    (ready : UserReady LDARB.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := loadDecodeState LDARB.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        readBacking before va (dbytes 8)
          (orderedAccess .MemOp_LOAD (x.Rn.toNat != 31) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (LDARB.encode x)) s := by
  have width : dbytes 8 = 1 ∨ dbytes 8 = 2 ∨ dbytes 8 = 4 ∨
      dbytes 8 = 8 ∨ dbytes 8 = 16 := by
    decide
  let cut := loadDecodeState LDARB.form [] s
  refine ldarb_noME x s ready off
    (configuration.takenBti s ready off encoding matched)
    (configuration.stackEntry x.Rn s ready off encoding matched) ?_
  dsimp only
  intro guard va before selected
  exact configuration.read s x.Rn 8 va before ready off encoding matched
    width selected (backing guard va before selected)

private theorem stlr_branch_noME {real : Type} [SailReal real]
    (configuration : OrderedMemoryBranchScope context readBacking writeBacking) (x : STLR.Fields)
        (s : State)
    (ready : UserReady STLR.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := loadDecodeState STLR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        writeBacking before (BitVec.addInt va 0) (dbytes (STLR.dsz x))
          (orderedAccess .MemOp_STORE (x.Rn.toNat != 31) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (STLR.encode x)) s := by
  have width : dbytes (STLR.dsz x) = 1 ∨ dbytes (STLR.dsz x) = 2 ∨ dbytes (STLR.dsz x) = 4 ∨
      dbytes (STLR.dsz x) = 8 ∨ dbytes (STLR.dsz x) = 16 := by
    unfold STLR.dsz
    split <;> decide
  let cut := loadDecodeState STLR.form [] s
  refine stlr_noME x s ready off
    (configuration.takenBti s ready off encoding matched)
    (configuration.stackEntry x.Rn s ready off encoding matched) ?_
  dsimp only
  intro guard va before selected
  exact configuration.write s x.Rn x.Rt (STLR.dsz x) va before ready off encoding matched
    width selected (backing guard va before selected)

private theorem stlrb_branch_noME {real : Type} [SailReal real]
    (configuration : OrderedMemoryBranchScope context readBacking writeBacking) (x : STLRB.Fields)
        (s : State)
    (ready : UserReady STLRB.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := loadDecodeState STLRB.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        writeBacking before (BitVec.addInt va 0) (dbytes 8)
          (orderedAccess .MemOp_STORE (x.Rn.toNat != 31) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (STLRB.encode x)) s := by
  have width : dbytes 8 = 1 ∨ dbytes 8 = 2 ∨ dbytes 8 = 4 ∨
      dbytes 8 = 8 ∨ dbytes 8 = 16 := by
    decide
  let cut := loadDecodeState STLRB.form [] s
  refine stlrb_noME x s ready off
    (configuration.takenBti s ready off encoding matched)
    (configuration.stackEntry x.Rn s ready off encoding matched) ?_
  dsimp only
  intro guard va before selected
  exact configuration.write s x.Rn x.Rt 8 va before ready off encoding matched
    width selected (backing guard va before selected)

private theorem ldxr_branch_noME {real : Type} [SailReal real]
    (configuration : ExclusiveMemoryBranchScope context loadBacking storeBacking)
    (clean : ExclusiveMemoryNoMEScope context loadBacking storeBacking) (x : LDXR.Fields)
        (s : State)
    (ready : UserReady LDXR.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := loadDecodeState LDXR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      loadBacking x.Rn (dbytes (LDXR.dsz x)) false cut) :
    NoME (__DecodeExecute (real := real) .__A64 (LDXR.encode x)) s := by
  have width : dbytes (LDXR.dsz x) = 4 ∨ dbytes (LDXR.dsz x) = 8 := by
    unfold LDXR.dsz
    split <;> decide
  refine ldxr_noME x s ready off
    (configuration.takenBti s (loadDecodeState LDXR.form [] s) rfl ready off encoding matched) ?_
  dsimp only
  intro guard
  exact ⟨clean.load s (loadDecodeState LDXR.form [] s) x.Rn x.Rt false (LDXR.dsz x)
    width rfl ready off encoding matched (backing guard),
    configuration.load s (loadDecodeState LDXR.form [] s) x.Rn x.Rt false (LDXR.dsz x)
    width rfl ready off encoding matched (backing guard)⟩

private theorem ldaxr_branch_noME {real : Type} [SailReal real]
    (configuration : ExclusiveMemoryBranchScope context loadBacking storeBacking)
    (clean : ExclusiveMemoryNoMEScope context loadBacking storeBacking) (x : LDAXR.Fields)
        (s : State)
    (ready : UserReady LDAXR.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := loadDecodeState LDAXR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      loadBacking x.Rn (dbytes (LDAXR.dsz x)) true cut) :
    NoME (__DecodeExecute (real := real) .__A64 (LDAXR.encode x)) s := by
  have width : dbytes (LDAXR.dsz x) = 4 ∨ dbytes (LDAXR.dsz x) = 8 := by
    unfold LDAXR.dsz
    split <;> decide
  refine ldaxr_noME x s ready off
    (configuration.takenBti s (loadDecodeState LDAXR.form [] s) rfl ready off encoding matched) ?_
  dsimp only
  intro guard
  exact ⟨clean.load s (loadDecodeState LDAXR.form [] s) x.Rn x.Rt true (LDAXR.dsz x)
    width rfl ready off encoding matched (backing guard),
    configuration.load s (loadDecodeState LDAXR.form [] s) x.Rn x.Rt true (LDAXR.dsz x)
    width rfl ready off encoding matched (backing guard)⟩

private theorem stxr_branch_noME {real : Type} [SailReal real]
    (configuration : ExclusiveMemoryBranchScope context loadBacking storeBacking)
    (clean : ExclusiveMemoryNoMEScope context loadBacking storeBacking) (x : STXR.Fields)
        (s : State)
    (ready : UserReady STXR.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let decoded := loadDecodeState STXR.form [] s
      let afterRt := if x.Rs.toNat == x.Rt.toNat then bumpState 1193 decoded else decoded
      let cut := if (x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31) then bumpState 1190 afterRt
          else afterRt
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      storeBacking x.Rn (dbytes (STXR.dsz x)) false
        ((x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31)) cut) :
    NoME (__DecodeExecute (real := real) .__A64 (STXR.encode x)) s := by
  have width : dbytes (STXR.dsz x) = 4 ∨ dbytes (STXR.dsz x) = 8 := by
    unfold STXR.dsz
    split <;> decide
  refine stxr_noME x s ready off
    (fun t regs => configuration.takenBti s t regs ready off encoding matched) ?_
  dsimp only
  intro guard
  let decoded := loadDecodeState STXR.form [] s
  let afterRt := if x.Rs.toNat == x.Rt.toNat then bumpState 1193 decoded else decoded
  let cut := if (x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31) then bumpState 1190 afterRt else
      afterRt
  have regs : cut.regs = (loadDecodeState STXR.form [] s).regs := by
    dsimp only [cut, afterRt]
    split <;> split <;> rfl
  exact ⟨clean.store s cut x.Rn x.Rs x.Rt false ((x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31))
    (x.Rs.toNat == x.Rt.toNat) (STXR.dsz x) width regs ready off encoding matched (backing guard),
    configuration.store s cut x.Rn x.Rs x.Rt false
        ((x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31))
    (x.Rs.toNat == x.Rt.toNat) (STXR.dsz x) width regs ready off encoding matched (backing guard)⟩

private theorem stlxr_branch_noME {real : Type} [SailReal real]
    (configuration : ExclusiveMemoryBranchScope context loadBacking storeBacking)
    (clean : ExclusiveMemoryNoMEScope context loadBacking storeBacking) (x : STLXR.Fields)
        (s : State)
    (ready : UserReady STLXR.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let decoded := loadDecodeState STLXR.form [] s
      let afterRt := if x.Rs.toNat == x.Rt.toNat then bumpState 1193 decoded else decoded
      let cut := if (x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31) then bumpState 1190 afterRt
          else afterRt
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      storeBacking x.Rn (dbytes (STLXR.dsz x)) true
        ((x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31)) cut) :
    NoME (__DecodeExecute (real := real) .__A64 (STLXR.encode x)) s := by
  have width : dbytes (STLXR.dsz x) = 4 ∨ dbytes (STLXR.dsz x) = 8 := by
    unfold STLXR.dsz
    split <;> decide
  refine stlxr_noME x s ready off
    (fun t regs => configuration.takenBti s t regs ready off encoding matched) ?_
  dsimp only
  intro guard
  let decoded := loadDecodeState STLXR.form [] s
  let afterRt := if x.Rs.toNat == x.Rt.toNat then bumpState 1193 decoded else decoded
  let cut := if (x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31) then bumpState 1190 afterRt else
      afterRt
  have regs : cut.regs = (loadDecodeState STLXR.form [] s).regs := by
    dsimp only [cut, afterRt]
    split <;> split <;> rfl
  exact ⟨clean.store s cut x.Rn x.Rs x.Rt true ((x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31))
    (x.Rs.toNat == x.Rt.toNat) (STLXR.dsz x) width regs ready off encoding matched (backing guard),
    configuration.store s cut x.Rn x.Rs x.Rt true ((x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31))
    (x.Rs.toNat == x.Rt.toNat) (STLXR.dsz x) width regs ready off encoding matched (backing guard)⟩

theorem orderedMemoryForms_noModelError
    (configuration : OrderedMemoryBranchScope context readBacking writeBacking) :
    ∀ row ∈ orderedMemoryBranchForms configuration, row.NoModelError := by
  unfold orderedMemoryBranchForms
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldar_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldarb_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact stlr_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact stlrb_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  intro row present
  exact (List.not_mem_nil present).elim

theorem exclusiveMemoryForms_noModelError
    (configuration : ExclusiveMemoryBranchScope context loadBacking storeBacking)
    (clean : ExclusiveMemoryNoMEScope context loadBacking storeBacking) :
    ∀ row ∈ exclusiveMemoryBranchForms configuration, row.NoModelError := by
  unfold exclusiveMemoryBranchForms
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldxr_branch_noME (real := real) configuration clean x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldaxr_branch_noME (real := real) configuration clean x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact stxr_branch_noME (real := real) configuration clean x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact stlxr_branch_noME (real := real) configuration clean x s ready off latch cfg backing) ?_
  intro row present
  exact (List.not_mem_nil present).elim

end IsaWitness.Std.UserView.Decode
end
