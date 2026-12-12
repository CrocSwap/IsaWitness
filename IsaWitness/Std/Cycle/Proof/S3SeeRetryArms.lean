/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3PartSeeRetryV2
public import IsaWitness.Std.Cycle.Proof.S3SeeRetry
public import IsaWitness.Std.Cycle.Proof.S3ReadyExec
public import IsaWitness.Std.Cycle.Proof.S3SeeAboveCert
public import IsaWitness.Std.UserView.Frame.Internal.SeeScope
public import IsaWitness.Std.UserView.Agreement.Internal.CycleReads
import all IsaWitness.Std.Cycle.OutcomeDefs

/-!
# The two shapes of a SEE retry (decisions 234, 236)

A SEE raiser ends at `s1 = bumpsState ks {sX with SEE := k}` (`S3SeeRaiseShape`). This module proves the generic part of
`PartSeeRetryV2`:
- `retry_state`: `s1` keeps the readiness facts of `sX`, has `SEE = k`, and is `UserReady` for every form `f1` with
  `k < f1.seeIndex` whose retry floor is at most `k`;
- `classifyAbove_of_form` and `classifyAbove_none`: `classifyAbove` follows `classifyFormAbove`;
- `armA`: when the first form above `k` is witnessed and its programs raise no `Error_See` from `s1`, arm (a) holds.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SeeRetryArms
set_option autoImplicit false

/-- With the debug state off, the model is not halted (as `S3Slice.halted_of_off`, which that module keeps private). -/
private theorem halted_of_off' {s : State} (hoff : Debug.Off s) : Halted () s = .ok false s := by
  obtain ⟨w, hw, _, _, hst⟩ := hoff.noHalt.edscr
  have hrun := Exception.halted_run s
  obtain ⟨u, hred, _⟩ := hw s ⟨rfl, rfl, rfl, rfl⟩
  have hweq : w = Exception.edscrB s.regs :=
    (EStateM.Result.ok.inj (hred.symm.trans (Exception.edscr_read_run s))).1
  subst hweq
  have hhb : Exception.haltedB s.regs = false := by
    unfold Exception.haltedB
    rcases hst with h1 | h1 <;> simp [h1]
  rwa [hhb] at hrun

public section

/-- `UserReady` reads only the register file. -/
theorem userReady_sameRegs {f : Form} {s t : State} (h : t.regs = s.regs) (u : UserReady f s) : UserReady f t := by
  rcases u with ⟨a, b, c, d, e, g, i, j, k⟩
  exact ⟨h ▸ a, h ▸ b, h ▸ c, h ▸ d, h ▸ e, h ▸ g, h ▸ i, h ▸ j, h ▸ k⟩

/-- The state after a SEE raise keeps the readiness facts of the pre-decode state. -/
theorem retry_state {f0 : Form} {sX : State} (k : Int) (ks : List Nat)
    (hU : UserReady f0 sX) (hE : CycleExecReady sX) (hM : Mem.Store.MemPremises sX) :
    Register.SEE.get (BtiStep.bumpsState ks {sX with regs := Register.SEE.set k sX.regs}).regs = k ∧
    Halted () (BtiStep.bumpsState ks {sX with regs := Register.SEE.set k sX.regs}) =
      .ok false (BtiStep.bumpsState ks {sX with regs := Register.SEE.set k sX.regs}) ∧
    CycleExecReady (BtiStep.bumpsState ks {sX with regs := Register.SEE.set k sX.regs}) ∧
    Mem.Store.MemPremises (BtiStep.bumpsState ks {sX with regs := Register.SEE.set k sX.regs}) ∧
    ∀ f1 : Form, k < f1.seeIndex → (∀ fl, f1.seeFloor = some fl → fl ≤ k) →
      UserReady f1 (BtiStep.bumpsState ks {sX with regs := Register.SEE.set k sX.regs}) := by
  have hr := BtiStep.bumpsState_regs ks {sX with regs := Register.SEE.set k sX.regs}
  obtain ⟨hE1, -⟩ := seeSet_preserves_execReady sX k hE
  have hEb : CycleExecReady (BtiStep.bumpsState ks {sX with regs := Register.SEE.set k sX.regs}) :=
    Decode.cycleExecReady_sameRegs hr hE1
  refine ⟨?_, halted_of_off' ((cycleExecReady_iff _).1 hEb).1.off, hEb,
    SeeScope.memPremises_decodePrefix k ks hU.el0 hM, fun f1 hLt hGe => ?_⟩
  · rw [hr]; simp [Register.SEE, Regs.ref_Int, RegMap.set]
  · exact userReady_sameRegs hr (seeSet_userReady k hU hLt hGe)

/-- `classifyAbove` finds the witnessed form that `classifyFormAbove` picks. -/
theorem classifyAbove_of_form {inv : InventoryWitnesses} {k : Int} {w : BitVec 32} {g : Form}
    (hg : classifyFormAbove k w = some g) (hW : (inv g).isSome) :
    ∃ d : DecodedForm inv, classifyAbove inv k w = some d ∧ d.form = g := by
  have hp := List.find?_some hg
  simp only [Bool.and_eq_true, decide_eq_true_eq, matchesForm, beq_iff_eq, List.all_eq_true, bne_iff_ne,
    ne_eq] at hp
  obtain ⟨-, hmask, hres⟩ := hp
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 hW
  unfold classifyAbove
  split
  · rename_i h; rw [hg] at h; cases h
  · rename_i f hf
    rw [hg] at hf
    cases hf
    split
    · rename_i h; rw [hW] at h; cases h
    · split
      · exact ⟨_, rfl, rfl⟩
      · rename_i hn; exact absurd ⟨hmask, hres⟩ hn

/-- No form above `k`: `classifyAbove` is `none`. -/
theorem classifyAbove_none {inv : InventoryWitnesses} {k : Int} {w : BitVec 32}
    (h : classifyFormAbove k w = none) : classifyAbove inv k w = none := by
  unfold classifyAbove
  rw [h]

/-- The step theorem with a lawful carrier, whatever the specification's `lawful` flag. -/
theorem step_lawful {form : Form} (W : FormWitness form) : StepTheoremLawful W.spec := by
  have h := W.step
  unfold FormSpec.Step at h
  split at h
  · exact h
  · intro c hc real _ _ x pc s hU hctx
    exact h c hc real x pc s hU hctx

/-- **Arm (a), generic.** The first form `g` above `k` on `w` is witnessed, its retry floor is at most `k`, and its
programs raise no `Error_See` from `s1` on the fields that encode `w`. Then `PartSeeRetryV2`'s arm (a) holds at `s1`. -/
theorem armA (real : Type) [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses} {k : Int}
    {w : BitVec 32} {g : Form} {s1 : State}
    (hg : classifyFormAbove k w = some g) (hfloor : ∀ fl, g.seeFloor = some fl → fl ≤ k) (hW : (inv g).isSome)
    (hSee : Register.SEE.get s1.regs = k) (hHalt : Halted () s1 = .ok false s1) (hE : CycleExecReady s1)
    (hM : Mem.Store.MemPremises s1)
    (hReady : ∀ f1 : Form, k < f1.seeIndex → (∀ fl, f1.seeFloor = some fl → fl ≤ k) → UserReady f1 s1)
    (hNS : ∀ W : FormWitness g, inv g = some W → ∀ cs ∈ W.spec.cases, ∀ x, W.spec.encode x = w → ∀ e t,
      (cs.prog real x).run s1 = .error (.User e) t → IsSEE e = false) :
    ∃ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      classifyAbove inv (Register.SEE.get s1.regs) w = some d ∧
      cs ∈ d.witness.spec.cases ∧ cs.ctx.Holds s1.regs ∧
      UserReady d.form s1 ∧ Halted () s1 = .ok false s1 ∧
      CycleExecReady s1 ∧ Mem.Store.MemPremises s1 ∧
      (__DecodeA64 (real := real) (BitVec.toNat s1.regs._PC) w : SailM Unit) s1 =
        (cs.prog real d.fields).run s1 ∧
      (∀ e' t', (cs.prog real d.fields).run s1 = .error (.User e') t' → IsSEE e' = false) := by
  obtain ⟨d, hd, hdf⟩ := classifyAbove_of_form (inv := inv) hg hW
  have hLt : k < g.seeIndex := by
    have hp := List.find?_some hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.1
  have hU : UserReady d.form s1 := hdf ▸ hReady g hLt hfloor
  obtain ⟨cs, hcs, hctx⟩ := d.witness.spec.covers s1 hU
  have henc := classifyAbove_sound inv k w d hd
  refine ⟨d, cs, hSee ▸ hd, hcs, hctx, hU, hHalt, hE, hM, ?_, ?_⟩
  · rw [← henc]
    exact step_lawful d.witness cs hcs real d.fields _ s1 hU hctx
  · obtain ⟨f, W, hinv, x⟩ := d
    simp only at hdf
    subst hdf
    exact hNS W hinv cs hcs x henc

/-- **Arm (b), generic.** No form above `k` on `w`, and the retried decode is the group's final clause. -/
theorem armB (real : Type) [SailReal real] {inv : InventoryWitnesses} {k : Int} {w : BitVec 32} {s1 : State}
    (hnone : classifyFormAbove k w = none) (hSee : Register.SEE.get s1.regs = k)
    (hHalt : Halted () s1 = .ok false s1) (hE : CycleExecReady s1) (hM : Mem.Store.MemPremises s1)
    (hdec : (__DecodeA64 (real := real) (BitVec.toNat s1.regs._PC) w : SailM Unit) s1 =
      ((do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())) : SailM Unit) s1) :
    classifyAbove inv (Register.SEE.get s1.regs) w = none ∧
      Halted () s1 = .ok false s1 ∧ CycleExecReady s1 ∧ Mem.Store.MemPremises s1 ∧
      (__DecodeA64 (real := real) (BitVec.toNat s1.regs._PC) w : SailM Unit) s1 =
        ((do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())) : SailM Unit) s1 :=
  ⟨hSee ▸ classifyAbove_none hnone, hHalt, hE, hM, hdec⟩

end

end IsaWitness.Std.Cycle.Proof.SeeRetryArms
