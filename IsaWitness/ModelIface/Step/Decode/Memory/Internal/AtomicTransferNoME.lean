/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Atomic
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Ordered
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Ordered.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Atomic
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
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.OrderedTransferNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.OrderedTransferNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpMemoryNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Mem
    IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

def atomicAccess (op : MemAtomicOp) (acquire release tag : Bool) (site : Nat) (s : State) :
    AccessDescriptor :=
  let t := bumpState site s
  accAtomicOp0 op acquire release tag (adDraw t) t.regs

def atomicBaseState (site : Nat) (s : State) : State :=
  let t := bumpState site s
  skipState (accSites t.regs) (bumpState 769 t)

theorem atomicBaseState_regs (site : Nat) (s : State) : (atomicBaseState site s).regs = s.regs := by
  simp only [atomicBaseState, skipState_regs, bump_regs]

/-- Memory outcome for the actual base case and atomic operands. -/
def AtomicPayloadReady (bits : Nat) (rn : BitVec 5) (s : State) (acc : AccessDescriptor) : Prop :=
  ∀ va before, SimdMemoryAddress rn s va before → ∀ (cmp operand : BitVec bits) cut,
    cut.regs = before.regs → cut.mem = before.mem →
    (∃ v t, MemAtomic va cmp operand acc cut = .ok v t) ∨
      ∃ t, MemAtomic va cmp operand acc cut = .error (.User (.Error_ExceptionTaken ())) t

private theorem atomicPayload_checked {bits : Nat} {va : BitVec 64} {s : State}
    (acc : AccessDescriptor) (cmp operand : BitVec bits) (tail : BitVec bits → Prog)
    (actual : (∃ v t, MemAtomic va cmp operand acc s = .ok v t) ∨
      ∃ t, MemAtomic va cmp operand acc s = .error (.User (.Error_ExceptionTaken ())) t)
    (rest : ∀ value state, Checked ((tail value).run state)) :
    Checked ((.call (fun _ => .mem (.atomic va cmp operand acc)) tail : Prog).run s) := by
  simp only [Prog.run_call, Call.run, Mem.Call.run]
  rcases actual with ⟨v, t, returned⟩ | ⟨t, taken⟩
  · simpa only [returned] using rest v t
  · exact checkedOfTaken (by simp only [taken]) (state := t)

private theorem atomicTail_checked (ar : BitVec 1) (isLoad : Bool) (s : State) :
    Checked ((speExtendedTail ar 0#1 1#1 isLoad).run s) := by
  obtain ⟨t, done⟩ := speExtended_returns ar 0#1 1#1 isLoad s
  exact checkedOfOk done

private theorem atomicBase_checked {rn : BitVec 5} {k : BitVec 64 → Prog} {s : State}
    (stack : LoadStackEntry rn s) (ordinary : ∀ va before, SimdMemoryAddress rn s va before →
      Checked ((k va).run before)) :
    Checked ((baseProg rn k).run s) :=
  baseProg_checked rn k s stack
    (fun sp aligned => ordinary _ _ (.inl ⟨sp, aligned, rfl, rfl⟩))
    (fun gpr => ordinary _ _ (.inr ⟨gpr, rfl, rfl⟩))

theorem casSingleProg_noME (acquire release : Bool) (dsz regsize : Nat) (rn rs rt : BitVec 5)
    (s : State)
    (stack : LoadStackEntry rn (atomicBaseState 4027 s))
    (payload : AtomicPayloadReady dsz rn (atomicBaseState 4027 s)
      (atomicAccess .MemAtomicOp_CAS acquire release (rn.toNat != 31) 4027 s)) :
    NoME (casSingleProg acquire release dsz regsize rn rs rt).run s ∧
      NoSee ((casSingleProg acquire release dsz regsize rn rs rt).run s) := by
  apply noME_noSee_of_checked
  simp only [casSingleProg, Prog.run_bump, accAtomicOpProg, accDescProg_run, Prog.run_peek]
  refine atomicBase_checked stack ?_
  intro va before picked
  refine atomicPayload_checked _ _ _ _ (payload va before picked _ _ before rfl rfl) ?_
  intro value t
  simp only [setX, Prog.run_setRegs]
  exact atomicTail_checked _ _ _

theorem atomicLdProg_noME (acquire release isLoad : Bool) (op : MemAtomicOp)
    (dsz regsize : Nat) (rn rs rt : BitVec 5) (s : State)
    (stack : LoadStackEntry rn (atomicBaseState 4367 s))
    (payload : AtomicPayloadReady dsz rn (atomicBaseState 4367 s)
      (atomicAccess op acquire release (rn.toNat != 31) 4367 s)) :
    NoME (atomicLdProg acquire release isLoad op dsz regsize rn rs rt).run s ∧
      NoSee ((atomicLdProg acquire release isLoad op dsz regsize rn rs rt).run s) := by
  apply noME_noSee_of_checked
  simp only [atomicLdProg, Prog.run_bump, accAtomicOpProg, accDescProg_run, Prog.run_peek]
  refine atomicBase_checked stack ?_
  intro va before picked
  simp only [Prog.run_choose]
  refine atomicPayload_checked _ _ _ _ (payload va before picked _ _ _ (bump_regs _ _) rfl) ?_
  intro value t
  split
  · simp only [setX, Prog.run_setRegs]
    exact atomicTail_checked _ _ _
  · exact atomicTail_checked _ _ _

theorem swpSingleProg_noME (acquire release : Bool) (dsz regsize : Nat) (rn rs rt : BitVec 5)
    (s : State)
    (stack : LoadStackEntry rn (atomicBaseState 5017 s))
    (payload : AtomicPayloadReady dsz rn (atomicBaseState 5017 s)
      (atomicAccess .MemAtomicOp_SWP acquire release (rn.toNat != 31) 5017 s)) :
    NoME (swpSingleProg acquire release dsz regsize rn rs rt).run s ∧
      NoSee ((swpSingleProg acquire release dsz regsize rn rs rt).run s) := by
  apply noME_noSee_of_checked
  simp only [swpSingleProg, Prog.run_bump, accAtomicOpProg, accDescProg_run]
  refine atomicBase_checked stack ?_
  intro va before picked
  simp only [Prog.run_peek, Prog.run_choose]
  refine atomicPayload_checked _ _ _ _ (payload va before picked _ _ _ (bump_regs _ _) rfl) ?_
  intro value t
  simp only [setX, Prog.run_setRegs]
  exact atomicTail_checked _ _ _

end IsaWitness.Std.UserView.Decode
end
