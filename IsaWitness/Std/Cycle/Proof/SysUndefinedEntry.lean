/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.EntryExecCases

/-! # D391 SysUndefinedEntry: the UNDEFINED branch of `FormEntry` from the handler lemma

`undefined_projection` (handler-level, independent of dispatch) supplies the undefined handler's taken state with
the projection at the raise. So any form whose program raises an UNDEFINED/UNPREDICTABLE error at an execution-ready
state lands in `FormEntry`'s UNDEFINED branch (`formEntry_of_undefined`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **FormEntry, UNDEFINED branch.** -/
theorem formEntry_of_undefined (real : Type) [SailReal real] {inv : InventoryWitnesses}
    {s sF sX sExec u : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields} {e : exception}
    (reach : ReachExec s sF sX drawn w) (exec : ExecForm real inv w sX sExec d cs)
    (hrun : (cs.prog real d.fields).run sExec = .error (.User e) u)
    (undef : (IsUNDEFINED e || IsUNPREDICTABLE e) = true) (ready : ExecW sX u) :
    ∃ t, execHandler drawn.1 drawn.2 e u = .error (.User (.Error_ExceptionTaken ())) t ∧
      projRegs t = projRegs u ∧ FormEntry real inv s t :=
  let ⟨t, taken, _, proj⟩ := undefined_projection ready drawn.1 drawn.2 e undef
  ⟨t, taken, proj, sF, sX, drawn, w, sExec, u, d, cs, reach, exec, Or.inl ⟨e, hrun, undef, ready, taken, proj⟩⟩

end
end IsaWitness.Std.Cycle.Proof
