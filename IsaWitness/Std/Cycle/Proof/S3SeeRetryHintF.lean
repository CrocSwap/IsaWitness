/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryCertF
public import IsaWitness.Std.Cycle.Proof.S3SeeRaiseShape
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Forms.System.Hint.Defs
import all IsaWitness.Std.Forms.System.PaciaHint.Defs
import all IsaWitness.Std.Forms.System.PacibHint.Defs

/-!
# SEE retry of `HINT` (decisions 234, 236)

`HINT` (SEE 104) raises `Error_See` at the seven `(CRm, op2)` pairs whose `kind` is `.see`:
- `XPACLRI` (`0xD50320FF`) re-decodes to `XPAC` (SEE 1033), which raises no `Error_See`: arm (a) from a certificate;
- `PACIA1716`, `PACIAZ`, `PACIASP` re-decode to `PACIA (hint)`, and `PACIB1716`, `PACIBZ`, `PACIBSP` to `PACIB (hint)`:
  arm (a). These targets are SEE raisers, but only at their `select = none` word (`link = 0`, `second = 1`), which
  is none of the six.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof.SeeRetryArms IsaWitness.Std.Cycle.Proof.SeeAboveCert
open IsaWitness.Std.Cycle.Proof.SeeRetryCertF

namespace IsaWitness.Std.Cycle.Proof.SeeRetryHintF
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

private theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := BitVec.eq_zero_or_eq_one x

private theorem bv4_cases (x : BitVec 4) :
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
  | 11, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
  | 12, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
  | 13, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
  | 14, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
  | 15, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))
  | _ + 16, h => exfalso; omega

private theorem bv3_cases (x : BitVec 3) :
    x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨ x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by
  rcases x with ⟨⟨v, hv⟩⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 7, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  | _ + 8, h => exfalso; omega

/-- The seven `(CRm, op2)` pairs with `kind = .see`. -/
private theorem see_pairs {crm : BitVec 4} {op2 : BitVec 3} {n : String}
    (h : Forms.System.Hint.kind crm op2 = .see n) :
    (crm = 0#4 ∧ op2 = 7#3) ∨ (crm = 1#4 ∧ op2 = 0#3) ∨ (crm = 1#4 ∧ op2 = 2#3) ∨
      (crm = 3#4 ∧ op2 = 0#3) ∨ (crm = 3#4 ∧ op2 = 1#3) ∨ (crm = 3#4 ∧ op2 = 2#3) ∨ (crm = 3#4 ∧ op2 = 3#3) := by
  rcases bv4_cases crm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases bv3_cases op2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | decide | (unfold Forms.System.Hint.kind at h; cases h) | (exfalso; simp [Forms.System.Hint.kind] at h)

private theorem cube_self (w : BitVec 32) : w &&& 0xFFFFFFFF#32 = w := by
  have hall : (0xFFFFFFFF#32 : BitVec 32) = BitVec.allOnes 32 := by decide
  rw [hall, BitVec.and_allOnes]

private theorem floorA : ∀ fl, Forms.System.PaciaHint.form.seeFloor = some fl → fl ≤ 104 := by
  intro fl h
  have h0 : Forms.System.PaciaHint.form.seeFloor = some 104 := rfl
  rw [h0] at h; cases h; decide

private theorem floorB : ∀ fl, Forms.System.PacibHint.form.seeFloor = some fl → fl ≤ 104 := by
  intro fl h
  have h0 : Forms.System.PacibHint.form.seeFloor = some 104 := rfl
  rw [h0] at h; cases h; decide

/-- `PACIA (hint)` raises no `Error_See` at a word other than its `select = none` word `0xD503213F`. -/
private theorem pacia_noSee (real : Type) [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {sX : State} {k : Int} {w : BitVec 32} {f0 : Form} (C : RetryCtx real inv sX k w f0)
    (hne : w ≠ 0xD503213F#32) (s1 : State) :
    ∀ W : FormWitness Forms.System.PaciaHint.form, inv Forms.System.PaciaHint.form = some W →
      ∀ cs ∈ W.spec.cases, ∀ x, W.spec.encode x = w → ∀ e t,
        (cs.prog real x).run s1 = .error (.User e) t → IsSEE e = false := by
  intro W hW cs hcs x hx e t h
  have hF := C.canon _ W hW
  have hT : fullInventory Forms.System.PaciaHint.form = some Forms.System.PaciaHint.witness := rfl
  rw [hT] at hF
  cases hF
  cases hse : IsSEE e
  · rfl
  · exfalso
    have hDS := S3PartTakenCensusV2.drawsSafe_fullInventory_free _ _ hT real cs hcs x
    obtain ⟨hsel, -⟩ := S3SeeRaiseShape.raise_PaciaHint C.prim cs hcs real x s1 t e hDS h hse
    apply hne
    rw [← hx]
    obtain ⟨link, second⟩ := x
    simp only at hsel
    rcases bv1_cases link with rfl | rfl <;> rcases bv1_cases second with rfl | rfl <;>
      first | exact absurd hsel (by decide) | decide

/-- `PACIB (hint)` raises no `Error_See` at a word other than its `select = none` word. -/
private theorem pacib_noSee (real : Type) [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {sX : State} {k : Int} {w : BitVec 32} {f0 : Form} (C : RetryCtx real inv sX k w f0)
    (hne : w ≠ Forms.System.PacibHint.encode ⟨0#1, 1#1⟩) (s1 : State) :
    ∀ W : FormWitness Forms.System.PacibHint.form, inv Forms.System.PacibHint.form = some W →
      ∀ cs ∈ W.spec.cases, ∀ x, W.spec.encode x = w → ∀ e t,
        (cs.prog real x).run s1 = .error (.User e) t → IsSEE e = false := by
  intro W hW cs hcs x hx e t h
  have hF := C.canon _ W hW
  have hT : fullInventory Forms.System.PacibHint.form = some Forms.System.PacibHint.witness := rfl
  rw [hT] at hF
  cases hF
  cases hse : IsSEE e
  · rfl
  · exfalso
    have hDS := S3PartTakenCensusV2.drawsSafe_fullInventory_free _ _ hT real cs hcs x
    obtain ⟨hsel, -⟩ := S3SeeRaiseShape.raise_PacibHint C.prim cs hcs real x s1 t e hDS h hse
    apply hne
    rw [← hx]
    obtain ⟨link, second⟩ := x
    simp only at hsel
    rcases bv1_cases link with rfl | rfl <;> rcases bv1_cases second with rfl | rfl <;>
      first | exact absurd hsel (by decide) | rfl

public section

/-- `HINT`: arm (a) for all seven SEE-raising selectors. -/
theorem case_Hint (real : Type) [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {sX : State} {w : BitVec 32} (C : RetryCtx real inv sX 104 w Forms.System.Hint.form)
    {c0 : Case (Forms.System.Hint.witness).spec.Fields}
    (hc0 : c0 ∈ (Forms.System.Hint.witness).spec.cases)
    (x : (Forms.System.Hint.witness).spec.Fields)
    (hw : (Forms.System.Hint.witness).spec.encode x = w) {e : exception} {s1 : State}
    (hDS : (c0.prog real x).DrawsSafe) (hrun : (c0.prog real x).run sX = .error (.User e) s1)
    (hsee : IsSEE e = true) : RetryOutcome real inv w s1 := by
  obtain ⟨⟨n, hk⟩, ks, rfl⟩ := S3SeeRaiseShape.raise_Hint C.prim c0 hc0 real x sX s1 e hDS hrun hsee
  obtain ⟨hS, hHalt, hE, hM, hReady⟩ := retry_state 104 ks C.ready C.exec C.mem
  obtain ⟨crm, op2, hok⟩ := x
  have hw' : Forms.System.Hint.raw crm op2 = w := hw
  subst hw'
  simp only at hk
  rcases see_pairs hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact armA_cert real C ks 1033 (cube_self _) (by decide +kernel) (by decide)
  · exact Or.inl (armA real (g := Forms.System.PaciaHint.form) rfl floorA (C.retry _ rfl) hS hHalt hE hM hReady
      (fun W hW cs hcs x hx e t h => pacia_noSee real C (by decide) _ W hW cs hcs x hx e t h))
  · exact Or.inl (armA real (g := Forms.System.PacibHint.form) rfl floorB (C.retry _ rfl) hS hHalt hE hM hReady
      (fun W hW cs hcs x hx e t h => pacib_noSee real C (by decide) _ W hW cs hcs x hx e t h))
  · exact Or.inl (armA real (g := Forms.System.PaciaHint.form) rfl floorA (C.retry _ rfl) hS hHalt hE hM hReady
      (fun W hW cs hcs x hx e t h => pacia_noSee real C (by decide) _ W hW cs hcs x hx e t h))
  · exact Or.inl (armA real (g := Forms.System.PaciaHint.form) rfl floorA (C.retry _ rfl) hS hHalt hE hM hReady
      (fun W hW cs hcs x hx e t h => pacia_noSee real C (by decide) _ W hW cs hcs x hx e t h))
  · exact Or.inl (armA real (g := Forms.System.PacibHint.form) rfl floorB (C.retry _ rfl) hS hHalt hE hM hReady
      (fun W hW cs hcs x hx e t h => pacib_noSee real C (by decide) _ W hW cs hcs x hx e t h))
  · exact Or.inl (armA real (g := Forms.System.PacibHint.form) rfl floorB (C.retry _ rfl) hS hHalt hE hM hReady
      (fun W hW cs hcs x hx e t h => pacib_noSee real C (by decide) _ W hW cs hcs x hx e t h))

end

end IsaWitness.Std.Cycle.Proof.SeeRetryHintF
