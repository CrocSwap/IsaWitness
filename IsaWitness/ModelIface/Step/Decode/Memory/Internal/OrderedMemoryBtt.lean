/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.OrderedTransferNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.OrderedMemory
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.EodProgramNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.OrderedTransferNoME
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0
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
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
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
import IsaWitness.ModelIface.Step.Kit.Memory.Internal.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AtomicReads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open IsaWitness.Std.UserView.Btt
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Mem
    IsaWitness.Std.LdstKit
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Exception
open IsaWitness.Std.Forms.LoadStore.Ordered

namespace IsaWitness.Std.UserView.Btt
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000
set_option Elab.async false

theorem BttAuto.ArmFull.Functions.SPESampleExtendedLoadStore
    (ar excl at' : BitVec 1) (isLoad : Bool) :
    BttKeep (_root_.ArmFull.Functions.SPESampleExtendedLoadStore ar excl at' isLoad) := by
  unfold _root_.ArmFull.Functions.SPESampleExtendedLoadStore
  btt_free

theorem BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_ordered
    (dsz : Nat) (limited : Bool) (op : MemOp) (n : Nat) (offset : Int) (regsize : Nat)
    (rtUnknown : Bool) (t : Nat) (tagchecked wback : Bool) :
    BttKeep (_root_.ArmFull.Functions.execute_aarch64_instrs_memory_ordered
      dsz limited op n offset regsize rtUnknown t tagchecked wback) := by
  unfold _root_.ArmFull.Functions.execute_aarch64_instrs_memory_ordered
  btt_free <;> exact BttAuto.ArmFull.Functions.SPESampleExtendedLoadStore _ _ _ _

end IsaWitness.Std.UserView.Btt

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

private theorem orderedLoadDecode {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {spec : BtiStep.ExecSpec F}
    (dispatch : BtiStep.DecodeEq encode body form.seeIndex []) (source : ∀ x, BttKeep (body x))
    (execute : MemStep.ExecEqM body spec) (x : F) (s : State)
    (rn rt : BitVec 5) (dsz regsize : Nat)
    (program : spec.prog x = orderedLoadProg dsz regsize false rn rt)
    (ready : UserReady form s) (step : StepReady s)
    (taken : TakenBtiEdge (loadDecodeState form [] s))
    (stack : LoadStackEntry rn (orderedBaseState (loadDecodeState form [] s)))
    (memory : let cut := loadDecodeState form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress rn (orderedBaseState cut) va before →
        let action := Mem_read va (dbytes dsz) (orderedAccess .MemOp_LOAD (rn.toNat != 31) cut)
        (∃ v t, action before = .ok v t) ∨
          ∃ t, action before = .error (.User (.Error_ExceptionTaken ())) t) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine btt_of_bti_source x s ready step (dispatch real x _ s (BtiStep.ready_see form s ready))
    ?_ (source x) taken
  dsimp only
  intro ordinary
  let cut := loadDecodeState form [] s
  have result := execute x cut (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))
  rw [program] at result
  exact (outcomes_of_eq result
         (orderedLoadProg_noME dsz regsize rn rt cut stack (memory ordinary))).2

private theorem orderedStoreDecode {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {spec : BtiStep.ExecSpec F}
    (dispatch : BtiStep.DecodeEq encode body form.seeIndex []) (source : ∀ x, BttKeep (body x))
    (execute : MemStep.ExecEqM body spec) (x : F) (s : State)
    (rn rt : BitVec 5) (dsz : Nat)
    (program : spec.prog x = orderedStoreProg dsz false rn rt 0)
    (ready : UserReady form s) (step : StepReady s)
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
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine btt_of_bti_source x s ready step (dispatch real x _ s (BtiStep.ready_see form s ready))
    ?_ (source x) taken
  dsimp only
  intro ordinary
  let cut := loadDecodeState form [] s
  have result := execute x cut (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))
  rw [program] at result
  exact (outcomes_of_eq result (orderedStoreProg_noME dsz rn rt cut stack (memory ordinary))).2

theorem ldar_btt {real : Type} [SailReal real] (x : LDAR.Fields) (s : State)
    (ready : UserReady LDAR.form s) (step : StepReady s)
    (taken : TakenBtiEdge (loadDecodeState LDAR.form [] s))
    (stack : LoadStackEntry x.Rn (orderedBaseState (loadDecodeState LDAR.form [] s)))
    (memory : let cut := loadDecodeState LDAR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        let action := Mem_read va (dbytes (LDAR.dsz x))
            (orderedAccess .MemOp_LOAD (x.Rn.toNat != 31) cut)
        (∃ v t, action before = .ok v t) ∨
          ∃ t, action before = .error (.User (.Error_ExceptionTaken ())) t) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDAR.encode x)) s :=
  orderedLoadDecode LDAR.decode_eq
    (fun x => by
      unfold LDAR.body
      exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_ordered _ _ _ _ _ _ _ _ _ _)
    LDAR.exec_eq x s x.Rn x.Rt (LDAR.dsz x) (LDAR.dsz x) rfl ready step taken stack memory

theorem ldarb_btt {real : Type} [SailReal real] (x : LDARB.Fields) (s : State)
    (ready : UserReady LDARB.form s) (step : StepReady s)
    (taken : TakenBtiEdge (loadDecodeState LDARB.form [] s))
    (stack : LoadStackEntry x.Rn (orderedBaseState (loadDecodeState LDARB.form [] s)))
    (memory : let cut := loadDecodeState LDARB.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        let action := Mem_read va (dbytes 8) (orderedAccess .MemOp_LOAD (x.Rn.toNat != 31) cut)
        (∃ v t, action before = .ok v t) ∨
          ∃ t, action before = .error (.User (.Error_ExceptionTaken ())) t) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDARB.encode x)) s :=
  orderedLoadDecode LDARB.decode_eq
    (fun x => by
      unfold LDARB.body
      exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_ordered _ _ _ _ _ _ _ _ _ _)
    LDARB.exec_eq x s x.Rn x.Rt 8 32 rfl ready step taken stack memory

theorem stlr_btt {real : Type} [SailReal real] (x : STLR.Fields) (s : State)
    (ready : UserReady STLR.form s) (step : StepReady s)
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
    KeepsBtt (__DecodeExecute (real := real) .__A64 (STLR.encode x)) s :=
  orderedStoreDecode STLR.decode_eq
    (fun x => by
      unfold STLR.body
      exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_ordered _ _ _ _ _ _ _ _ _ _)
    STLR.exec_eq x s x.Rn x.Rt (STLR.dsz x) rfl ready step taken stack memory

theorem stlrb_btt {real : Type} [SailReal real] (x : STLRB.Fields) (s : State)
    (ready : UserReady STLRB.form s) (step : StepReady s)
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
    KeepsBtt (__DecodeExecute (real := real) .__A64 (STLRB.encode x)) s :=
  orderedStoreDecode STLRB.decode_eq
    (fun x => by
      unfold STLRB.body
      exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_ordered _ _ _ _ _ _ _ _ _ _)
    STLRB.exec_eq x s x.Rn x.Rt 8 rfl ready step taken stack memory

end IsaWitness.Std.UserView.Decode
end
