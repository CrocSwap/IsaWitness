/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SvcClassify
public import IsaWitness.Std.Cycle.Proof.S7Inventory
public import IsaWitness.Std.Release.Premises.CycleSvcAbsent
public import IsaWitness.Std.Forms.System.Svc
import all IsaWitness.Std.Cycle.Defs.Defs
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Release.Boundary.Defs
import all IsaWitness.Std.Cycle.Proof.S7Inventory

/-!
# The decoded form of an SVC cycle (pipeline A40 SvcCycleLift, burn-5)

* `svcWord_of_reachExec`: when the cycle observer sees an SVC word, the word that the actual run fetched is an SVC word.
* `decoded_svc` / `decodedAbove_svc`: under a canonical inventory, the form decoded from an SVC word (directly or
  after a SEE retry) is the SVC form with the table's SVC witness.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Release
set_option autoImplicit false

public section

theorem svcWord_of_reachExec {s sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (a64 : s.regs.PSTATE.nRW = 0#1) (btt : BttNotReset s.regs) (hw : Boundary.cycleSvcWord s ≠ none)
    (hReach : ReachExec s sF sX drawn w) : Exception.SvcDecode.IsSvcWord w = true := by
  obtain ⟨s4, h4, hf, -⟩ := hReach
  unfold Boundary.cycleSvcWord at hw
  cases e : Exception.SvcDecode.cycleA64Word s with
  | none => rw [e] at hw; exact absurd rfl hw
  | some w' =>
    rw [e] at hw
    obtain ⟨t, ht⟩ := cycleA64Word_fetch a64 btt h4 e
    have hww : w = w' := by
      have := hf.symm.trans ht
      simp only [EStateM.Result.ok.injEq, Prod.mk.injEq] at this
      exact this.1.2
    subst hww
    by_cases hs : Exception.SvcDecode.IsSvcWord w = true
    · exact hs
    · simp only [hs] at hw; exact absurd rfl hw

theorem fullInventory_svc : fullInventory Forms.System.Svc.form = some Forms.System.Svc.witness := by
  unfold fullInventory; rfl

private theorem decoded_of_form {inv : InventoryWitnesses}
    (canon : ∀ (f : Form) (W : FormWitness f), inv f = some W → fullInventory f = some W)
    {f : Form} (hf : f = Forms.System.Svc.form) (W : FormWitness f) (hinv : inv f = some W) :
    HEq W Forms.System.Svc.witness := by
  subst hf
  have h := (canon _ W hinv).symm.trans fullInventory_svc
  exact heq_of_eq (Option.some.inj h)

theorem classify_form {inv : InventoryWitnesses} {w : BitVec 32} {d : DecodedForm inv}
    (hd : classify inv w = some d) : classifyForm w = some d.form := by
  unfold classify at hd
  split at hd
  · simp at hd
  · rename_i f hf
    split at hd
    · simp at hd
    · by_cases hm : (w &&& f.mask = f.value ∧ ∀ c ∈ f.reserved, w &&& c.1 ≠ c.2)
      · rw [dif_pos hm] at hd; cases hd; exact hf
      · rw [dif_neg hm] at hd; simp at hd

theorem classifyAbove_form {inv : InventoryWitnesses} {w : BitVec 32} {see : Int} {d : DecodedForm inv}
    (hd : classifyAbove inv see w = some d) : classifyFormAbove see w = some d.form := by
  unfold classifyAbove at hd
  split at hd
  · simp at hd
  · rename_i f hf
    split at hd
    · simp at hd
    · by_cases hm : (w &&& f.mask = f.value ∧ ∀ c ∈ f.reserved, w &&& c.1 ≠ c.2)
      · rw [dif_pos hm] at hd; cases hd; exact hf
      · rw [dif_neg hm] at hd; simp at hd

theorem decoded_svc {inv : InventoryWitnesses} {w : BitVec 32}
    (canon : ∀ (f : Form) (W : FormWitness f), inv f = some W → fullInventory f = some W)
    (hsvc : Exception.SvcDecode.IsSvcWord w = true) {d : DecodedForm inv} (hd : classify inv w = some d) :
    d.form = Forms.System.Svc.form ∧ HEq d.witness Forms.System.Svc.witness := by
  have hf : d.form = Forms.System.Svc.form :=
    Option.some.inj ((classify_form hd).symm.trans (classifyForm_svc hsvc))
  exact ⟨hf, decoded_of_form canon hf d.witness d.inInv⟩

theorem classifyFormAbove_svc {see : Int} {w : BitVec 32} (hsvc : Exception.SvcDecode.IsSvcWord w = true)
    {f : Form} (hf : classifyFormAbove see w = some f) : f = Forms.System.Svc.form := by
  unfold classifyFormAbove at hf
  have hp := List.find?_some hf
  have hm := List.mem_of_find?_eq_some hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  have hd := List.all_eq_true.mp svc_disjoint_all f hm
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
  rcases hd with e | hd
  · exact e
  · exact absurd ⟨matchesForm_svc_of_word hsvc, hp.2⟩ (formsDisjoint_sound hd w)

theorem decodedAbove_svc {inv : InventoryWitnesses} {w : BitVec 32} {see : Int}
    (canon : ∀ (f : Form) (W : FormWitness f), inv f = some W → fullInventory f = some W)
    (hsvc : Exception.SvcDecode.IsSvcWord w = true) {d : DecodedForm inv} (hd : classifyAbove inv see w = some d) :
    d.form = Forms.System.Svc.form ∧ HEq d.witness Forms.System.Svc.witness := by
  have hf : d.form = Forms.System.Svc.form := classifyFormAbove_svc hsvc (classifyAbove_form hd)
  exact ⟨hf, decoded_of_form canon hf d.witness d.inInv⟩

end

end IsaWitness.Std.Release
