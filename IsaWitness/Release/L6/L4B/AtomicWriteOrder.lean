/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.L6.L4B.OrderedCutOrder

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.L6.L3A IsaWitness.Release.L6.L3A
namespace IsaWitness.Std.Leak
set_option autoImplicit false

theorem atomicWritesR_order {α : Type} (c : Call α) (r : Regs) (v : α) :
    (atomicWritesR r c v).map (fun w => some w.1.toNat) =
      writeVAs (accBytes (plainAccsR r c v)) := by
  cases c with
  | mem m =>
    cases m <;> first | rfl | simp [atomicWritesR, plainWritesR,
       plainAccsR, memAccsR, memAccs, writeVAs, accBytes,
      byteWrites, Function.comp_def, List.filterMap_map]
    case atomic k va cmp op acc =>
      cases h : atomicCmpFail acc.modop cmp v <;>
        simp [h, byteWrites, Function.comp_def, List.filterMap_map]
  | _ => rfl

theorem atomicWriteLog_order (p : Prog) (H : Handler) (f : State) :
    (writeLogR H atomicWritesR p f).map (fun w => some w.1.toNat) =
      writeVAs (accBytes (accLogR H plainAccsR p f)) := by
  induction p generalizing f with
  | done | raise => simp [writeLogR, accLogR, accBytes, writeVAs]
  | setRegs _ _ k ih | bump _ k ih | skip _ k ih =>
    rw [writeLogR, accLogR]
    exact ih _
  | peek g k ih =>
    rw [writeLogR, accLogR]
    exact ih _ _
  | test c t e it ie =>
    rw [writeLogR, accLogR]
    split
    · exact it _
    · exact ie _
  | choose site u k ih =>
    rw [writeLogR, accLogR]
    cases hr : u.run (nextLabel site f) (bumpState site f) with
    | ok => exact ih _ _
    | error => rfl
  | call c k ih =>
    rw [writeLogR, accLogR]
    cases hr : H (c f) f with
    | ok v g =>
      simp only
      rw [List.map_append, accBytes_split, writeVAs_split, ih v g, atomicWritesR_order]
    | error => rfl


end IsaWitness.Std.Leak
