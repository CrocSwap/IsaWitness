/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2

/-!
# S3 (c): entry-read quietness from the write census

A program whose register writes miss `Iesb.entryReadLocs` is `ViewQuiet entryReadLocs`: no update before a raising
call or raise touches a register the exception entry reads.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- A program whose footprint misses `R` is view-quiet for `R`. -/
theorem viewQuiet_of_writes {R ws : List Loc} (hd : ∀ r ∈ R, ∀ l ∈ ws, LocAlg.overlap r l = false) {p : Prog}
    (h : p.Writes ws) : p.ViewQuiet R := by
  induction h with
  | done => exact .done
  | setRegs hfp _ ih => exact .setRegs (fun r hr l hl => hd r hr l (hfp l hl)) ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise => exact .raise

/-- Negative control: a write to NZCV followed by a raise is not covered by the footprint route (NZCV is an entry
read). -/
theorem nzcv_mem_entryReadLocs : Loc.nzcv ∈ Exception.Iesb.entryReadLocs := by
  rw [Exception.Iesb.entryReadLocs_eq]; decide

end

#print axioms viewQuiet_of_writes

end IsaWitness.Std.Cycle.Proof
