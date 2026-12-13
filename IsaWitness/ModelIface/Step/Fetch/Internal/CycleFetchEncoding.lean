/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Head5
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.UserView

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

private theorem scoped_fetch_prefix (s : State) (sc : FetchScope s) :
    ∃ acc created u, CreateAccDescIFetch () s = .ok acc created ∧
      CheckSoftwareStep () {created with regs :=
        Register.BTypeCompatible.set false created.regs} = .ok () u ∧
      u.regs.PSTATE.nRW = 0#1 := by
  obtain ⟨acc, c, descriptor, scope⟩ := sc.scope
  obtain ⟨actualAcc, created, create, _, descFrame, _⟩ := ifetchAcc_run descriptor
  obtain ⟨valid, nonsecure⟩ := scope_security scope
  let afterBit : State := {created with regs := Register.BTypeCompatible.set false created.regs}
  have regsBit : afterBit.regs = Register.BTypeCompatible.set false s.regs := by
    dsimp only [afterBit]
    rw [descFrame.1]
  have step := checkSoftwareStep_off afterBit
    (by rw [regsBit]; exact sc.ready.el0)
    (by rw [regsBit]; exact scope.noA32)
    (by rw [regsBit]; exact valid)
    (by rw [regsBit]; exact nonsecure)
    (by rw [regsBit]; exact sc.softwareStepOff)
  obtain ⟨value, u, advance, stepFrame⟩ := step
  have a64 : u.regs.PSTATE.nRW = 0#1 := by
    rw [stepFrame.1]
    change afterBit.regs.PSTATE.nRW = _
    rw [regsBit]
    exact sc.ready.aarch64
  cases value
  exact ⟨actualAcc, created, u, create, advance, a64⟩

/-- Every successful fetch in the A64 scope returns the A64 encoding, even when the word view has no
    answer. -/
theorem scoped_fetch_encoding {s t : State} {pc : BitVec 64} {enc : __InstrEnc} {w : BitVec 32}
    (sc : FetchScope s)
        (result : (__FetchInstr pc : SailM (__InstrEnc × BitVec 32)) s = .ok (enc, w) t) :
    enc = .__A64 := by
  obtain ⟨_, created, u, create, advance, a64⟩ := scoped_fetch_prefix s sc
  have bit : SetBTypeCompatible false created =
      .ok () {created with regs := Register.BTypeCompatible.set false created.regs} := rfl
  have read : (readReg Register.PSTATE : SailM ProcState) u = .ok u.regs.PSTATE u := rfl
  unfold __FetchInstr at result
  simp only [bind, EStateM.bind, undefined_bitvector_at, PreSail.undefined_bitvector_at,
    undefined_bool_at, PreSail.undefined_bool_at, undefined___InstrEnc, internal_pick_at,
    PreSail.internal_pick_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
    pure, EStateM.pure, create, bit, advance, read, a64, beq_self_eq_true, ite_true] at result
  -- The remaining branch can fail or return the A64 encoding.
  repeat' (first | obtain ⟨_, _, _, result⟩ := IsaWitness.Std.Exception.bind_ok result)
  simp only [EStateM.Result.ok.injEq, Prod.mk.injEq] at result
  exact result.1.1.symm

/-- An in-scope A64 fetch reads its address from the model PC register. -/
theorem scoped_fetch_pc (s : State) (sc : FetchScope s) (pc : BitVec 64) :
    (__FetchInstr pc : SailM (__InstrEnc × BitVec 32)) s =
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s := by
  obtain ⟨_, created, u, create, advance, a64⟩ := scoped_fetch_prefix s sc
  have bit : SetBTypeCompatible false created =
      .ok () {created with regs := Register.BTypeCompatible.set false created.regs} := rfl
  have read : (readReg Register.PSTATE : SailM ProcState) u = .ok u.regs.PSTATE u := rfl
  unfold __FetchInstr
  simp only [bind, EStateM.bind, undefined_bitvector_at, PreSail.undefined_bitvector_at,
    undefined_bool_at, PreSail.undefined_bool_at, undefined___InstrEnc, internal_pick_at,
    PreSail.internal_pick_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
    pure, EStateM.pure, create, bit, advance, read, a64, beq_self_eq_true, ite_true]


end IsaWitness.Std.UserView
end
