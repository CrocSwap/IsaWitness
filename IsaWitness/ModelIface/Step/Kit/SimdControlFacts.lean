/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.SimdControlFacts.Defs
import IsaWitness.ModelIface.Step.Kit.SimdControlFacts.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLengthQuery.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLength
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! Compositional program facts for SIMD control wrappers, quantified over their continuations. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess
set_option autoImplicit false

namespace IsaWitness.Std.SimdControlFacts

theorem ControlClosed.bumps {P : Prog → Prop} (closed : ControlClosed P) (sites : List Nat)
    {p : Prog} (h : P p) : P (BtiStep.bumps sites p) := by
  induction sites with
  | nil => exact h
  | cons site sites ih => exact closed.bump ih

variable {P : Prog → Prop}

theorem askEL2 (closed : ControlClosed P) {k : Bool → Prog} (h : ∀ b, P (k b)) : P
    (SimdAccess.askEL2 k) := by
  unfold SimdAccess.askEL2 testRegs
  exact closed.test (closed.test
    (closed.bump (closed.test (h true)
      (closed.test (closed.bumps _ (closed.test (h true) (h false))) (h false))))
    (h true)) (h false)

theorem askHost (closed : ControlClosed P) {k : Bool → Prog} (h : ∀ b, P (k b)) : P
    (SimdAccess.askHost k) := by
  have mode : P (SimdAccess.askEL2 fun enabled => if enabled then testRegs hostBits (k true)
                 (k false) else k false) :=
    by
    apply askEL2 closed
    intro enabled
    cases enabled
    · exact h false
    · exact closed.test (h true) (h false)
  unfold SimdAccess.askHost testRegs
  exact closed.test (closed.test (closed.bump (closed.bumps _ mode)) (closed.bumps _ mode))
      (h false)

theorem askFullA64 (closed : ControlClosed P) {k : Bool → Prog} (h : ∀ b, P (k b)) :
    P (SimdAccess.askFullA64 k) := by
  let check3 := testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)
  have el3 : P check3 := closed.test (h true) (h false)
  let check2 := SimdAccess.askEL2 fun enabled => if enabled then testRegs fullA64El2 check3
      (k false) else check3
  have el2 : P check2 := by
    apply askEL2 closed
    intro enabled
    cases enabled
    · exact el3
    · exact closed.test el3 (h false)
  unfold SimdAccess.askFullA64 testRegs
  refine closed.test (askHost closed fun host => ?_) (h false)
  cases host
  · exact closed.test el2 (h false)
  · exact el2

theorem checkEL3 (closed : ControlClosed P) {p : Prog} (h : P p) (trap : ∀ el, P (fpTrap el))
    (undefined : P (.raise (fun _ => .Error_Undefined ()))) : P (SimdAccess.checkEL3 p) :=
  closed.test (closed.test undefined (trap EL3)) h

theorem checkCptr (closed : ControlClosed P) {p : Prog} (h : P p) (trap : ∀ el, P (fpTrap el))
    (undefined : P (.raise (fun _ => .Error_Undefined ()))) : P (SimdAccess.checkCptr p) := by
  have el3 := checkEL3 closed h trap undefined
  unfold SimdAccess.checkCptr
  apply askEL2 closed
  intro enabled
  cases enabled
  · exact el3
  · exact closed.test (closed.bump (closed.test (trap EL2) el3)) (closed.test (trap EL2) el3)

theorem checkFpen (closed : ControlClosed P) {p : Prog} (h : P p) (trap : ∀ el, P (fpTrap el))
    (undefined : P (.raise (fun _ => .Error_Undefined ()))) : P (SimdAccess.checkFpen p) := by
  have cptr := checkCptr closed h trap undefined
  unfold SimdAccess.checkFpen
  apply askHost closed
  intro host
  cases host
  · exact closed.bump (closed.test (trap EL1) cptr)
  · exact cptr

theorem streamingTrap (closed : ControlClosed P) (trap : ∀ el, P (enterStreamingTrap el)) :
    P SimdAccess.streamingTrap := by
  unfold SimdAccess.streamingTrap
  apply askEL2 closed
  intro enabled
  cases enabled
  · exact trap EL1
  · exact closed.test (trap EL2) (trap EL1)

theorem checkStreaming (closed : ControlClosed P) {p : Prog} (h : P p)
    (trap : P SimdAccess.streamingTrap) : P (SimdAccess.checkStreaming p) := by
  unfold SimdAccess.checkStreaming testRegs
  refine closed.test (askFullA64 closed fun enabled => ?_) h
  cases enabled
  · exact trap
  · exact h

theorem askEL0Mode (closed : ControlClosed P) {k : Bool → Prog} (h : ∀ b, P (k b)) :
    P (VectorEnable.askEL0Mode k) := by
  have next : P (testRegs (fun r => featureAt r .FEAT_AA32EL0)
      (.bump 8 (testRegs VectorEnable.el0A32 (k true) (k false))) (k false)) :=
    closed.test (closed.bump (closed.test (h true) (h false))) (h false)
  exact closed.test (closed.bump (closed.bumps _ next)) (closed.bumps _ next)

theorem queryMode (closed : ControlClosed P) (stream : Bool) {k : Bool → Prog} (h : ∀ b, P (k b)) :
    P (VectorEnable.queryMode stream k) := by
  let check3 := testRegs (fun r => hasEL3 r && VectorEnable.el3Blocked stream r) (k false) (k true)
  have el3 : P check3 := closed.test (h false) (h true)
  let check2 := SimdAccess.askEL2 fun active =>
    if active then testRegs (VectorEnable.el2Blocked stream) (k false) check3 else check3
  have el2 : P check2 := by
    apply askEL2 closed
    intro enabled
    cases enabled
    · exact el3
    · exact closed.test (h false) el3
  let check1 := SimdAccess.askHost fun host =>
    if host then check2 else testRegs (VectorEnable.el1Blocked stream) (k false) check2
  have el1 : P check1 := by
    apply askHost closed
    intro enabled
    cases enabled
    · exact closed.test (h false) el2
    · exact el2
  unfold VectorEnable.queryMode
  refine closed.bump (askEL0Mode closed fun a32 => ?_)
  cases a32
  · exact el1
  · exact h false

theorem askEnabled (closed : ControlClosed P) {k : Bool → Prog} (h : ∀ b, P (k b)) :
    P (VectorEnable.askEnabled k) :=
  closed.test (queryMode closed true h) (closed.test (queryMode closed false h) (h false))

theorem lengthSetup (closed : ControlClosed P) (stream : Bool) {p : Prog} (h : P p) :
    P (SimdLength.lengthSetup stream p) := by
  unfold SimdLength.lengthSetup
  refine closed.bump (askHost closed fun _ => askHost closed fun host => ?_)
  cases host
  · exact askEL2 closed (fun _ => h)
  · exact h

end IsaWitness.Std.SimdControlFacts
