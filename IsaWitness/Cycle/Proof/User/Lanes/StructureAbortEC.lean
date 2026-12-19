/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.StructureOrderECDefs

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `StructureAbortEC` — EC=0x24 extraction from actual read errors -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

/-- Every actual `Mem_read` error under a read-EC premise (either succeeds or aborts with
`Error_ExceptionTaken` and `ESR.EC = 0x24`) is an EL0 data abort (`EC = 0x24`). -/
theorem structureAbortEC_of_read {s t : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {e : Sail.Error exception}
    (hPrem : (∃ v u, Mem_read va n acc s = .ok v u) ∨
      (∃ u, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) u ∧
        ((Boundary.entryEsr u).toNat >>> 26) % 64 = 0x24))
    (err : Mem_read va n acc s = .error e t) :
    e = .User (.Error_ExceptionTaken ()) ∧
    ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 := by
  rcases hPrem with ⟨_, _, ok⟩ | ⟨_, bad, ec⟩
  · cases err.symm.trans ok
  · cases err.symm.trans bad
    exact ⟨rfl, ec⟩

/-- Combine a `LaneFault` witness with `structureAbortEC_of_read` to obtain `ESR.EC = 0x24`. -/
theorem laneFault_ec24_of_read {ts : List (Fin 32)} {a : UserRegs} {u : State}
    (hf : LaneFault ts a u)
    (hPrem : ∀ r va n acc,
      Mem_read va n acc r = .error (.User (.Error_ExceptionTaken ())) u →
      ((Boundary.entryEsr u).toNat >>> 26) % 64 = 0x24) :
    ((Boundary.entryEsr u).toNat >>> 26) % 64 = 0x24 := by
  obtain ⟨_, _, _, _, _, _, r, va, n, acc, hread, _⟩ := hf
  exact hPrem r va n acc hread

end IsaWitness.Cycle.Proof.User.Lanes
