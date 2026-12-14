/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.L6.L4B.OrderedCutWrites
public import IsaWitness.ModelIface.Step.Export.L6AtomicCuts
public import IsaWitness.Base.Interface.FormValid

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.L6.L3A IsaWitness.Release.L6.L3A
namespace IsaWitness.Std.Leak
set_option autoImplicit false

theorem plainWritesR_order {α : Type} (c : Call α) (r : Regs) (v : α)
    (na : c.kind ≠ .atomic) :
    (plainWritesR r c v).map (fun w => some w.1.toNat) =
      writeVAs (accBytes (plainAccsR r c v)) := by
  cases c with
  | mem m =>
    cases m <;> first | rfl | exact (na rfl).elim |
      simp [plainWritesR, plainAccsR, memAccsR, memAccs, writeVAs, accBytes,
        byteWrites, Function.comp_def, List.filterMap_map]
  | _ => rfl

theorem writeLogR_order {cs : List CallKind} {p : Prog} (hc : p.Calls cs)
    (na : .atomic ∉ cs) (H : Handler) (f : State) :
    (writeLogR H plainWritesR p f).map (fun w => some w.1.toNat) =
      writeVAs (accBytes (accLogR H plainAccsR p f)) := by
  induction p generalizing f with
  | done | raise => simp [writeLogR, accLogR, accBytes, writeVAs]
  | setRegs _ _ k ih | bump _ k ih | skip _ k ih =>
    cases hc
    rw [writeLogR, accLogR]
    exact ih (by assumption) _
  | peek g k ih =>
    cases hc with
    | peek hk =>
      rw [writeLogR, accLogR]
      exact ih _ (hk _) _
  | test c t e it ie =>
    cases hc with
    | test ht he =>
      rw [writeLogR, accLogR]
      split
      · exact it ht _
      · exact ie he _
  | choose site u k ih =>
    cases hc with
    | choose hk =>
      rw [writeLogR, accLogR]
      cases hr : u.run (nextLabel site f) (bumpState site f) with
      | ok => exact ih _ (hk _) _
      | error => rfl
  | call c k ih =>
    cases hc with
    | call hn hk =>
      rw [writeLogR, accLogR]
      cases hr : H (c f) f with
      | ok v g =>
        simp only
        rw [List.map_append, accBytes_split, writeVAs_split, ih v (hk v) g,
          plainWritesR_order _ _ _ (fun eq => na (eq ▸ hn f))]
      | error => rfl

end IsaWitness.Std.Leak
