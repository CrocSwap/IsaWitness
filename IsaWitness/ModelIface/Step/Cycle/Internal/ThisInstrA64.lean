/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Ec
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Ec.Defs
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Svc
public import IsaWitness.ModelIface.Step.Fetch.Internal.Fetch
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-! The A64-encoding atom (boss decision on census row 632, Doug option (a)). Not a `CensusReady`
    field:
`IsaWitness.Std.Base.Readiness` is Core. `StepInt.ThisInstrA64 r` says the current
instruction's encoding is
    A64. It is
established by every user step: under the fetch scope (AArch64, `nRW = 0`) `__FetchInstr` returns
    `__A64`, and
`__InstructionExecute` passes that encoding to `__SetThisInstrDetails`, which writes
    `__ThisInstrEnc`. It discharges
the `≠ __T16` hypotheses of E5 (`exceptionClassLowerV2`), `thisInstrLength_keeps` and E5'
    (`svcSyndromeV2`). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.UserView
open IsaWitness.Std.UserView.StepInt
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive

/-- The current instruction's encoding is A64. -/
def StepInt.ThisInstrA64 (r : Regs) : Prop := r.«__ThisInstrEnc» = .__A64

theorem StepInt.thisInstrA64_iff {r : Regs} :
    StepInt.ThisInstrA64 r ↔ r.«__ThisInstrEnc» = .__A64 := Iff.rfl

theorem StepInt.ThisInstrA64.not_t16 {r : Regs} (h : StepInt.ThisInstrA64 r) :
    r.«__ThisInstrEnc» ≠ .__T16 := by
  rw [h]; intro e; cases e

/-- `__SetThisInstrDetails __A64` establishes the atom. -/
theorem setThisInstrDetails_a64 (opcode : BitVec 32) (cond : BitVec 4) {s t : State} {u : Unit}
    (h : (__SetThisInstrDetails .__A64 opcode cond : SailM Unit) s = .ok u t) :
    StepInt.ThisInstrA64 t.regs
        :=
      by
  simp only [__SetThisInstrDetails, bind, EStateM.bind, writeReg] at h
  cases h
  rfl

/-- In the fetch scope (AArch64: `nRW = 0`, translation in scope), a successful `__FetchInstr`
    returns the A64
encoding. -/
theorem fetchInstr_a64 [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    {s t : State} {enc : __InstrEnc} {w word : BitVec 32} (scope : FetchScope s)
    (view : fetchWord? s s.regs._PC = some word)
    (h : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (enc, w) t) : enc =
        .__A64 :=
      by
  obtain ⟨t', h', _⟩ := fetch_word_and_guarded Translate.Proof.translateEquiv scope view
  rw [h'] at h
  cases h
  rfl

/-- The invariant of every user step: the encoding fetched in the fetch scope, written by
`__SetThisInstrDetails` as `__InstructionExecute` does, gives `StepInt.ThisInstrA64`. -/
theorem userStep_thisInstrA64 [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    {s t u v : State} {enc : __InstrEnc} {w word : BitVec 32}
    (cond : BitVec 4)
    (scope : FetchScope s) (view : fetchWord? s s.regs._PC = some word)
    (hf : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (enc, w) t)
    (hs : (__SetThisInstrDetails enc w cond : SailM Unit) u = .ok () v) :
    StepInt.ThisInstrA64 v.regs := by
  rw [fetchInstr_a64 scope view hf] at hs
  exact setThisInstrDetails_a64 w cond hs

/-- **E5 with the atom.** -/
theorem exceptionClassLowerA64 :
    ∀ (e : Exception) (ec : Nat) (el : BitVec 2) (s : State), ecLower e = some ec →
      s.regs.PSTATE.EL.toNat < el.toNat → Query (UsingAArch32 ()) s false →
      StepInt.ThisInstrA64 s.regs →
      QueryD (AArch64_ExceptionClass e el) s ((ec : Int), 1#1) :=
  fun e ec el s hec hlt hU hA => exceptionClassLowerV2 e ec el s hec hlt hU hA.not_t16

/-- `thisInstrLength_keeps` with the atom. -/
theorem thisInstrLength_keeps_a64 (t : State) (h : StepInt.ThisInstrA64 t.regs) :
    Keeps (ThisInstrLength ())
    t 32 :=
  thisInstrLength_keeps t h.not_t16

/-- `nextInstrAddr_keeps` with the atom. -/
theorem nextInstrAddr_keeps_a64 (t : State) (h : StepInt.ThisInstrA64 t.regs) :
    Keeps (NextInstrAddr 64) t (t.regs._PC + 4) :=
  nextInstrAddr_keeps t h.not_t16

end IsaWitness.Std.UserView
