/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.Cycle.Interface.L6SimdStruct
public import IsaWitness.Cycle.Proof.S3V2.Defs

@[expose] public noncomputable section

/-! # L6 Lane L5A (`M3`): `LaneAgree` and `LaneFault` definitions and algebra (D1048) -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.L6.L5A
set_option autoImplicit false

/-- Agreement of the user register projections outside the listed SIMD destinations. -/
def LaneAgree (visited : List (Fin 32)) (a b : UserRegs) : Prop :=
  { a with vlow := b.vlow } = b ∧ ∀ j, j ∉ visited → a.vlow j = b.vlow j

theorem LaneAgree.refl (visited : List (Fin 32)) (a : UserRegs) :
    LaneAgree visited a a :=
  ⟨rfl, fun _ _ => rfl⟩

theorem LaneAgree.of_eq {visited : List (Fin 32)} {a b : UserRegs} (h : b = a) :
    LaneAgree visited a b :=
  h ▸ LaneAgree.refl visited a

theorem LaneAgree.mono {u v : List (Fin 32)} {a b : UserRegs}
    (sub : ∀ j ∈ u, j ∈ v) (h : LaneAgree u a b) : LaneAgree v a b :=
  ⟨h.1, fun j hj => h.2 j (fun hm => hj (sub j hm))⟩

theorem LaneAgree.trans {u v : List (Fin 32)} {a b c : UserRegs}
    (hab : LaneAgree u a b) (hbc : LaneAgree v b c) : LaneAgree (u ++ v) a c := by
  refine ⟨?_, fun j hj => ?_⟩
  · have h1 := hab.1
    have h2 := hbc.1
    rw [← h2, ← h1]
  · simp only [List.mem_append, not_or] at hj
    exact (hab.2 j hj.1).trans (hbc.2 j hj.2)

theorem LaneAgree.nil_eq {a b : UserRegs} (h : LaneAgree [] a b) : b = a := by
  have hv : a.vlow = b.vlow := funext fun j => h.2 j (by simp)
  have e := h.1; rw [← hv] at e; exact e.symm

theorem LaneAgree.changed_mem {visited : List (Fin 32)} {a b : UserRegs}
    (h : LaneAgree visited a b) {j : Fin 32} (hne : b.vlow j ≠ a.vlow j) : j ∈ visited :=
  Classical.byContradiction fun hnot => hne (h.2 j hnot).symm

theorem LaneAgree.scalarRegs {visited : List (Fin 32)} {a b : UserRegs}
    (h : LaneAgree visited a b) :
    b.pc = a.pc ∧ b.sp = a.sp ∧ b.gpr = a.gpr ∧
      b.n = a.n ∧ b.z = a.z ∧ b.c = a.c ∧ b.v = a.v ∧
      b.fpControl = a.fpControl ∧ b.fpStatus = a.fpStatus ∧
      b.tlsRW = a.tlsRW ∧ b.tlsRO = a.tlsRO := by
  have e := h.1
  exact ⟨(congrArg UserRegs.pc e).symm, (congrArg UserRegs.sp e).symm,
    (congrArg UserRegs.gpr e).symm, (congrArg UserRegs.n e).symm,
    (congrArg UserRegs.z e).symm, (congrArg UserRegs.c e).symm,
    (congrArg UserRegs.v e).symm, (congrArg UserRegs.fpControl e).symm,
    (congrArg UserRegs.fpStatus e).symm, (congrArg UserRegs.tlsRW e).symm,
    (congrArg UserRegs.tlsRO e).symm⟩

/-- A fault arose at an actual memory read, before the corresponding register write.
The destinations in the successful prefix may repeat. -/
def LaneFault (targets : List (Fin 32)) (a : UserRegs) (u : State) : Prop :=
  ∃ prior i rest, targets = prior ++ i :: rest ∧ LaneAgree prior a (projRegs u) ∧
    CycleEpilogueReady u ∧
    ∃ (r : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor),
      Mem_read va n acc r = .error (.User (.Error_ExceptionTaken ())) u ∧
      projRegs u = projRegs r

theorem LaneFault.restrict {targets : List (Fin 32)} {a : UserRegs} {u : State}
    (h : LaneFault targets a u) {allowed : List (Fin 32)}
    (bound : ∀ pre i rest, targets = pre ++ i :: rest → ∀ j ∈ pre, j ∈ allowed) :
    LaneAgree allowed a (projRegs u) := by
  obtain ⟨pre, i, rest, eq, agree, _⟩ := h
  exact agree.mono (bound pre i rest eq)

end IsaWitness.Cycle.Proof.L6.L5A
