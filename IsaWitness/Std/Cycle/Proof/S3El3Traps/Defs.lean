/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsSveSme
public import IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Std.Kit.VectorEnable
public import IsaWitness.Std.Kit.LoadStore.LS64V0

/-! Definitions of `IsaWitness.Std.Cycle.Proof.S3El3Traps` (H6 split). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception
namespace IsaWitness.Std.Cycle.Proof
public section
/-- The EL3 SVE/SME enable trap: EL3 implemented and `CPTR_EL3` blocks SVE or SME. -/
def EL3VecTrap (r : Regs) : Prop :=
  (SimdAccess.hasEL3 r && (VectorEnable.el3Blocked false r || VectorEnable.el3Blocked true r)) = true

/-- The EL3 ST64BV0 trap: EL3 implemented and `SCR_EL3.EnAS0 = 0`. -/
def EL3As0Trap (r : Regs) : Prop := (Regime.haveEL r EL3 && LdstKit.scrAS0 r) = true

/-- The exception calls that target EL3 under EL3 state L1 leaves open. -/
def EL3TrapCall (u : State) : Exc → Prop
  | .fpAccessTrap el => el = 3#2 ∧ (SimdAccess.hasEL3 u.regs && SimdAccess.el3TrapEnabled u.regs) = true
  | .takeException el rec _ _ =>
      el = 3#2 ∧ (EL3VecTrap u.regs ∨ EL3As0Trap u.regs) ∧
      EntryLivenessKindExt rec.exceptype ∧
      rec.pavalid = false ∧
      Exception.reportsFar rec.exceptype = false ∧
      (ExceptionClass.ofException rec.exceptype).writesFar = false
  | _ => False

end
end IsaWitness.Std.Cycle.Proof
