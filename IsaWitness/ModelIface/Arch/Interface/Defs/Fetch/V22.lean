/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Fetch.V22` that ArchFacts
statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.UserView
open ArmFull
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
set_option autoImplicit false
/-- The access an EL0 instruction fetch makes. -/
def fetchAccess : Access := { fetch := true, read := false, write := false, aligned := true }

/-- The guarded-page bit of the single allowed successful result, if there is exactly one and it
  succeeds. -/
def okGuarded (r : Result) : Option Bool :=
  match r.alts with
  | [{ outcome := .ok _ _ _ gp, update := _ }] => some gp
  | _ => none

/-- Architectural readiness for an EL0 AArch64 fetch: EL0, AArch64, legal state, aligned PC,
software step not
active. -/
structure FetchReady (s : State) : Prop where
  el0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  legal : s.regs.PSTATE.IL = 0#1
  aligned : s.regs._PC.toNat % 4 = 0
  noStep : s.regs.PSTATE.SS = 0#1

/-- The byte an EL0 instruction fetch of `va` returns, `none` meaning no claim (fetch permission;
the leaf update precedes the read, as for
`el0ReadByte?`). -/
noncomputable def el0FetchByte? (s : State) (va : BitVec 64) : Option (BitVec 8) := do
  let c ← cfgAt s va
  let (pa, u) ← okResult (translate c (memOf s) fetchAccess va)
  need (!isMMIO pa)
  (applyUpdate c.ee s.mem u).get? pa

/-- The little-endian instruction word an EL0 fetch at `va` returns (AArch64 instruction fetches are
little-endian). `none`: no claim. -/
noncomputable def fetchWord? (s : State) (va : BitVec 64) : Option (BitVec 32) := do
  let b0 ← el0FetchByte? s va
  let b1 ← el0FetchByte? s (va + 1)
  let b2 ← el0FetchByte? s (va + 2)
  let b3 ← el0FetchByte? s (va + 3)
  let v := BitVec.append (BitVec.append (BitVec.append b3 b2) b1) b0
  pure (v.cast (of_decide_eq_true rfl))

/-- The guarded-page bit (GP) of the leaf an EL0 instruction fetch of `va` reaches; `none`: no
  claim. -/
noncomputable def el0FetchGuarded? (s : State) (va : BitVec 64) : Option Bool := do
  let c ← cfgAt s va
  okGuarded (translate c (memOf s) fetchAccess va)

/-- The guarded bit of the fetched leaf (`false` where the view makes no claim). -/
noncomputable def fetchGuarded (s : State) (va : BitVec 64) : Bool := (el0FetchGuarded? s va).getD
    false


end IsaWitness.Std.UserView
