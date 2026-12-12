/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall
public import IsaWitness.Std.Cycle.Proof.S3PartTakenFinal

/-! # D369/A34: the DC ZVA system-op key dispatches to DC ZVA

At the DC ZVA encoding (`op0 = 1`, `op1 = 3`, `CRn = 7`, `op2 = 1`, `CRm = 4`), the generated system-op write
dispatcher `AArch64_AutoGen_SysOpsWrite` is exactly `DC_ZVA_SysOpsWrite` at that key, for every exception level
and every register `Rt` (`zva_dispatch`). The DC ZVA guard holds exactly at that key (`zva_guard_iff`). -/

open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **DC ZVA dispatch**: for any `el` and any `Rt`. -/
theorem zva_dispatch (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysOpsWrite el 1#2 3#3 7#4 1#3 4#4 t =
      DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el 1#2 3#3 7#4 1#3 4#4 t := by
  unfold AArch64_AutoGen_SysOpsWrite
  simp (config := { decide := true }) only [↓reduceIte]

/-- The DC ZVA guard of the dispatcher holds exactly at the DC ZVA key. -/
theorem zva_guard_iff (op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) :
    (((((crm == 0b0100#4) && (crn == 0b0111#4)) && (op0 == 0b01#2)) && (op1 == 0b011#3)) && (op2 == 0b001#3)) = true ↔
      op0 = 1#2 ∧ op1 = 3#3 ∧ crn = 7#4 ∧ op2 = 1#3 ∧ crm = 4#4 := by
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨h3, h4, h2, h5, h1⟩
  · rintro ⟨h3, h4, h2, h5, h1⟩
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩

end
end IsaWitness.Std.Cycle.Proof
