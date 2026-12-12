/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryCertF
public import IsaWitness.Std.Cycle.Proof.S3SeeRaiseShape
public import IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetryProofs
import all IsaWitness.Std.Forms.System.ImmediateComplete

/-!
# SEE retry of `MSR (immediate)` (decisions 234, 236)

`MSR (immediate)` raises `Error_See` when `op1 = 0` and `op2 ∈ {0, 1, 2}` (`routingError`). The form's fields already
exclude the `CFINV` and `AXFLAG` words. Of the rest:
- `CRm = 0, op2 = 1` (`0xD500403F`) re-decodes to `XAFLAG` (SEE 1030): arm (a);
- the 45 words with `CRm ≠ 0` have no decode clause above SEE 703, and the retried decode is the group's final clause
  (`SeeRetryProofs.retry_msr_unalloc`): arm (b).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof.SeeRetryArms IsaWitness.Std.Cycle.Proof.SeeAboveCert
open IsaWitness.Std.Cycle.Proof.SeeRetryCertF

namespace IsaWitness.Std.Cycle.Proof.SeeRetryMsrF
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

public section

theorem bv4_cases (x : BitVec 4) :
    x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨ x = 7#4 ∨
    x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨ x = 12#4 ∨ x = 13#4 ∨ x = 14#4 ∨ x = 15#4 := by
  rcases x with ⟨⟨v, hv⟩⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 7, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  | 8, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  | 9, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  | 10, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
  | 11, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl rfl)))))))))))
  | 12, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl rfl))))))))))))
  | 13, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl rfl)))))))))))))
  | 14, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
  | 15, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))))))
  | _ + 16, h => exfalso; omega

/-- A routing error means `op1 = 0` and `op2 ∈ {0, 1, 2}`. -/
theorem routing {x : Forms.System.MsrImmediate.Fields} {next : String}
    (h : Forms.System.MsrImmediate.routingError x = some next) :
    x.val.op1 = 0#3 ∧ (x.val.op2 = 0#3 ∨ x.val.op2 = 1#3 ∨ x.val.op2 = 2#3) := by
  unfold Forms.System.MsrImmediate.routingError at h
  split at h
  · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact ⟨hc.1, Or.inl hc.2⟩
  · split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact ⟨hc.1, Or.inr (Or.inl hc.2)⟩
    · split at h
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact ⟨hc.1, Or.inr (Or.inr hc.2)⟩
      · cases h

theorem above_none_of_word {k : Int} {w : BitVec 32} (h : certNone k 0xFFFFFFFF#32 w = true) :
    classifyFormAbove k w = none := by
  have hall : (0xFFFFFFFF#32 : BitVec 32) = BitVec.allOnes 32 := by decide
  exact classifyFormAbove_none_of_cert (by rw [hall, BitVec.and_allOnes]) h

end

end IsaWitness.Std.Cycle.Proof.SeeRetryMsrF
