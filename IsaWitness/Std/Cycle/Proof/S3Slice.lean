/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S7Classify
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import Sail.AbstractRealRat

/-!
# S3 slice: decode and execute of a classified word

For every witnessed form (not only one family): a word classified by S7 decodes and executes, under
`__DecodeExecute`, exactly as the case program of a covering case (`s3_decodeExecute_of_classify`). It is a
corollary of the S7 decoder agreement (`s7_classify_decode_agrees`), the case coverage of the form's
specification, and the not-halted check of `__DecodeExecute`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Forms.AddSubImm

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- With the debug state off, the model is not halted. -/
theorem halted_of_off {s : State} (hoff : Debug.Off s) : Halted () s = .ok false s := by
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

/-- `__DecodeExecute` on an A64 word, when not halted and when decoding raises no SEE exception, is `__DecodeA64`
at the current PC. (An SEE exception makes `__DecodeExecute` decode again; every other error is rethrown.) -/
private theorem decodeExecute_eq {real : Type} [SailReal real] (w : BitVec 32) (s : State)
    (hnoHalt : Halted () s = .ok false s)
    (hnoSEE : ∀ e t, (__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) w : SailM Unit) s =
      .error (.User e) t → IsSEE e = false) :
    (__DecodeExecute (real := real) .__A64 w : SailM Unit) s =
      (__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) w : SailM Unit) s := by
  unfold __DecodeExecute
  simp only [bind, EStateM.bind, hnoHalt, Bool.false_eq_true, ↓reduceIte,
    __TryDecodeExecute, ExecuteA64, PreSail.sailTryCatch, sailTryCatch,
    EStateM.tryCatch, PreSail.readReg_apply, Register._PC]
  cases h : (__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) w : SailM Unit) s with
  | ok v t => rfl
  | error err t =>
    cases err with
    | User e =>
      have he := hnoSEE e t h
      simp only [he, Bool.false_eq_true, ↓reduceIte]
      rfl
    | _ => rfl

public section

/-- **S3 slice, decode and execute (every witnessed form).** A word classified by S7 decodes and executes, in any
state user-ready for its form and not halted, exactly as the case program of a case covering that state, provided
that program raises no SEE exception (on which `__DecodeExecute` decodes again). -/
theorem s3_decodeExecute_of_classify (real : Type) [SailReal real] [SailReal.Laws real]
    (inv : InventoryWitnesses) (w : BitVec 32) (d : DecodedForm inv)
    (hclass : classify inv w = some d) (s : State)
    (hready : UserReady d.form s) (hnoHalt : Halted () s = .ok false s) :
    ∃ c ∈ d.witness.spec.cases, c.ctx.Holds s.regs ∧
      ((∀ e t, (c.prog real d.fields).run s = .error (.User e) t → IsSEE e = false) →
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = (c.prog real d.fields).run s) := by
  obtain ⟨c, hc, hctx⟩ := d.witness.spec.covers s hready
  refine ⟨c, hc, hctx, fun hnoSEE => ?_⟩
  have hagree := s7_classify_decode_agrees inv w d hclass c hc real (BitVec.toNat s.regs._PC) s hready hctx
  rw [decodeExecute_eq w s hnoHalt (fun e t h => hnoSEE e t (hagree ▸ h)), hagree]

/-- Satisfiability of the full hypothesis set of `s3_decodeExecute_of_classify`: the ADD (immediate) pilot word,
classified under an inventory holding the ADD witness, on the pilot reference state, which is user-ready for ADD
and not halted. -/
theorem s3_decodeExecute_of_classify_sat :
    ∃ (inv : InventoryWitnesses) (w : BitVec 32) (d : DecodedForm inv) (_ : classify inv w = some d) (s : State),
      UserReady d.form s ∧ Halted () s = .ok false s := by
  classical
  let inv : InventoryWitnesses := fun f =>
    if hf : f = addImmForm then some (hf ▸ Add.witness) else none
  have hinv : inv addImmForm = some Add.witness := by
    first | (simp [inv]; done) | (simp [inv]; exact rfl)
  obtain ⟨s, x, hyp⟩ := pilot_addImm_hyp_sat
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, d, _, _, _, _, _, _, _, hClass, hForm, _⟩ :=
    pilot_addImm_topLevel_clean (real := Rat) inv hinv x s hyp
  have hReady := hyp.ready
  have hUR : UserReady addImmForm s := {
    el0 := hReady.el0
    aarch64 := hReady.aarch64
    aa64el0 := hReady.aa64el0
    seeLt := by
      have hsee : Register.SEE.get s.regs < 0 := hReady.seeClean
      have hidx : (addImmForm.seeIndex : Int) = 18 := rfl
      omega
    seeGe := fun _ hf => by cases hf
    noAArch32Above := hReady.noAArch32Above
    implementationParameters := hReady.implementationParameters
    securityEncoding := hReady.securityEncoding
    census := hReady.census
  }
  exact ⟨inv, Forms.AddSubImm.Add.encode x, d, hClass, s, hForm ▸ hUR, halted_of_off hReady.cfg.debugOff⟩

end

end IsaWitness.Std.Cycle.Proof
