/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Ordered
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Ordered.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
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
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpMemoryNoME

import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpMemoryNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Mem
    IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

def orderedDescriptorState (s : State) : State := bumpState 4432 (bumpState 4431 (bumpState 4430 s))

def orderedAccess (op : MemOp) (tag : Bool) (s : State) : AccessDescriptor :=
  let t := orderedDescriptorState s
  accAcqRel0 op tag (adDraw t) t.regs

def orderedBaseState (s : State) : State :=
  let t := orderedDescriptorState s
  skipState (accSites t.regs) (bumpState 769 t)

theorem orderedBaseState_regs (s : State) : (orderedBaseState s).regs = s.regs := by
  simp only [orderedBaseState, orderedDescriptorState, skipState_regs, bump_regs]

theorem speExtended_returns (ar excl atom : BitVec 1) (load : Bool) (s : State) :
    ∃ t, (speExtendedTail ar excl atom load).run s = .ok () t := by
  simp only [speExtendedTail, Prog.run_test]
  split
  · simp only [Prog.run_call, Call.run, ProfOp.run, Prog.run_done, SPESampleExtendedLoadStore,
      Bind.bind, EStateM.bind, PreSail.writeReg_apply]
    cases load <;> rcases Regime.bit1_cases atom with rfl | rfl <;> simp only [Bool.false_eq_true,
      ite_true, ite_false, beq_self_eq_true, PreSail.writeReg_apply] <;> exact ⟨_, rfl⟩
  · exact ⟨s, rfl⟩

theorem orderedLoadProg_noME (dsz regsize : Nat) (rn rt : BitVec 5) (s : State)
    (stack : LoadStackEntry rn (orderedBaseState s))
    (memory : ∀ va before, SimdMemoryAddress rn (orderedBaseState s) va before →
      let action := Mem_read va (dbytes dsz) (orderedAccess .MemOp_LOAD (rn.toNat != 31) s)
      (∃ v t, action before = .ok v t) ∨ ∃ t, action before = .error
          (.User (.Error_ExceptionTaken ())) t) :
    NoME (orderedLoadProg dsz regsize false rn rt).run s ∧
      NoSee ((orderedLoadProg dsz regsize false rn rt).run s) := by
  have payload (va : BitVec 64) (before : State)
      (selected : SimdMemoryAddress rn (orderedBaseState s) va before) :
      Checked ((.call (fun _ => .mem
                       (.read va (dbytes dsz) (orderedAccess .MemOp_LOAD (rn.toNat != 31) s)))
        (fun data => setX rt (loadVal dsz regsize false (Sail.BitVec.castWidth data))
          (speExtendedTail 1#1 0#1 0#1 true)) : Prog).run before) := by
    simp only [Prog.run_call, Call.run, Mem.Call.run]
    rcases memory va before selected with ⟨value, t, read⟩ | ⟨t, fault⟩
    · simp only [read, setX, Prog.run_setRegs]
      obtain ⟨final, completed⟩ := speExtended_returns 1#1 0#1 0#1 true _
      exact checkedOfOk completed
    · exact checkedOfTaken (state := t) (by simp only [fault])
  apply noME_noSee_of_checked
  simp only [orderedLoadProg, Prog.run_bump, Bool.false_eq_true, ite_false, accAcqRelProg,
             accDescProg_run]
  exact baseProg_checked rn _ (orderedBaseState s) stack
    (fun sp aligned => payload _ _ (.inl ⟨sp, aligned, rfl,
                                          rfl⟩)) (fun gpr => payload _ _ (.inr ⟨gpr, rfl, rfl⟩))

theorem orderedStoreProg_noME (dsz : Nat) (rn rt : BitVec 5) (s : State)
    (stack : LoadStackEntry rn (orderedBaseState s))
    (memory : ∀ va before, SimdMemoryAddress rn (orderedBaseState s) va before →
      let action := Mem_set (BitVec.addInt va 0) (dbytes dsz)
          (orderedAccess .MemOp_STORE (rn.toNat != 31) s)
        (Sail.BitVec.castWidth (storeData dsz rt before.regs))
      (∃ t, action before = .ok () t) ∨ ∃ t, action before = .error
          (.User (.Error_ExceptionTaken ())) t) :
    NoME (orderedStoreProg dsz false rn rt 0).run s ∧ NoSee
        ((orderedStoreProg dsz false rn rt 0).run s) :=
      by
  have payload (va : BitVec 64) (before : State)
      (selected : SimdMemoryAddress rn (orderedBaseState s) va before) :
      Checked ((.peek (storeData dsz rt) fun data =>
        .call (fun _ => .mem (.write (BitVec.addInt va 0) (dbytes dsz)
          (orderedAccess .MemOp_STORE (rn.toNat != 31) s) (Sail.BitVec.castWidth data)))
          fun _ => speExtendedTail 1#1 0#1 0#1 false : Prog).run before) := by
    simp only [Prog.run_peek, Prog.run_call, Call.run, Mem.Call.run]
    rcases memory va before selected with ⟨t, written⟩ | ⟨t, fault⟩
    · simp only [written]
      obtain ⟨final, completed⟩ := speExtended_returns 1#1 0#1 0#1 false t
      exact checkedOfOk completed
    · exact checkedOfTaken (state := t) (by simp only [fault])
  apply noME_noSee_of_checked
  simp only [orderedStoreProg, Prog.run_bump, Bool.false_eq_true, ite_false, accAcqRelProg,
             accDescProg_run]
  exact baseProg_checked rn _ (orderedBaseState s) stack
    (fun sp aligned => payload _ _ (.inl ⟨sp, aligned, rfl,
                                          rfl⟩)) (fun gpr => payload _ _ (.inr ⟨gpr, rfl, rfl⟩))

end IsaWitness.Std.UserView.Decode

end
