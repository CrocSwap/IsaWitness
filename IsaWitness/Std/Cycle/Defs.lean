/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Defs.Defs
import all IsaWitness.Std.Cycle.Defs.Defs
public import IsaWitness.Std.Base.Schema
public import IsaWitness.Std.Base.Readiness.Cycle
public import IsaWitness.Std.Arch.Debug.Internal.OffStmt
public import IsaWitness.Std.Arch.Exception.Internal.EntryIesb
public import IsaWitness.Std.Kit.Translate.Internal.Equiv
public import IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.Std.Cycle.AllForms

/-!
# L1 Cycle Layer: Sorry-Free Definitions (Mirror of Frozen `Statements.lean`)

Provides the exact types and predicates of `IsaWitness.Std.Cycle.Statements` without the Phase-0
`sorry` theorem placeholders, so Phase-1 proof modules compile under `-EhasSorry`.
-/
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

namespace IsaWitness.Std.Cycle
set_option autoImplicit false

theorem excludedForms_eq :
    excludedForms = [.«fsqrt_float_aarch64_instrs_float_arithmetic_unary»] := rfl

/-- **S7a (`classify_sound`)** — proved directly from `FormSpec.encode_onto`. -/
theorem s7_classify_sound (inv : InventoryWitnesses) (w : BitVec 32)
    (d : DecodedForm inv) (h : classify inv w = some d) :
    d.witness.spec.encode d.fields = w := by
  unfold classify at h
  split at h
  · contradiction
  · rename_i f _
    split at h
    · contradiction
    · rename_i W _
      split at h
      · rename_i hm
        injection h with hd
        subst hd
        exact Classical.choose_spec (W.spec.encode_onto w hm.1 hm.2)
      · contradiction


end IsaWitness.Std.Cycle
end

public section
namespace IsaWitness.Std.Cycle
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

theorem exceptionOutcome_iff (cls : ExceptionClass) (s t : State) :
    ExceptionOutcome cls s t ↔
      ∃ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int),
        (el = 1#2 ∨ el = 2#2) ∧
        cls = ExceptionClass.ofException rec.exceptype ∧
        t.regs.PSTATE.EL = el ∧
        Exception.Iesb.Receipt Exception.Iesb.entrySub el rec ret off s t ∧
        (cls.writesFar = true → t.regs.bank_BitVec_64 (farOf el) = rec.vaddress) :=
  Iff.rfl

end IsaWitness.Std.Cycle
end
