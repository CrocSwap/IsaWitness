/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.EodCases.Defs
import all IsaWitness.Std.Kit.EodCases.Defs
public import IsaWitness.Std.Model.BtiStep

public section

/-!
# Forms whose decode reaches the end-of-decode check on several paths

Some decodes (loads and stores with CONSTRAINED UNPREDICTABLE cases) draw before the end-of-decode check and reach
it on several paths. A family supplies the decode as a program `D bti x` that marks each end-of-decode point with
`eodW bti`, and proves `DecodeEq` (the model's decode equals the program); this module turns that into the two BTI
cases, `sat`, `covers` and `reads_ok`, as `BtiStep` does for single-path decodes. `eod_bind` relates one model
end-of-decode point to `eodW`.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.BtiStep
set_option autoImplicit false

namespace IsaWitness.Std.EodCases

theorem eod_bind (b : Bool) (m : SailM Unit) (k : Prog) (s : State) (hb : featureAt s.regs .FEAT_BTI = b)
    (nrw : s.regs.PSTATE.nRW = 0#1) (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) (hm : m s = k.run s) :
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => m) s = (eodW b k).run s := by
  cases b
  · simp only [EStateM.bind, eod_off s hb, eodW, Bool.false_eq_true, ↓reduceIte, hm]
  · simp only [EStateM.bind, eod_on_btc s hb nrw aa64, btc_run s hb nrw aa64, eodW, ↓reduceIte, Prog.run_test]
    cases hf : btiFault s
    · simp only [Bool.false_eq_true, ↓reduceIte, hm]
    · simp only [↓reduceIte, bteCall, Prog.run_call, Call.run, Exc.run, bteAt_run]
      obtain ⟨e, s', he⟩ := (ae_bte (pcBits s)).err s
      rw [he]

variable {F : Type}

theorem step {f : Form} {enc : F → BitVec 32} {D : Bool → F → Prog} {ks : List Nat} (h : DecodeEq f enc D ks) :
    ∀ c ∈ cases D f.seeIndex ks, ∀ (real : Type) [SailReal real] (x : F) (pc : Int) (s : State),
      UserReady f s → c.ctx.Holds s.regs → __DecodeA64 (real := real) pc (enc x) s = (c.prog real x).run s := by
  intro c hc real _ x pc s ready hctx
  have hb : ∀ b, c = caseB D f.seeIndex ks b → featureAt s.regs .FEAT_BTI = b := by
    intro b hcb; subst hcb
    have := hctx _ (List.Mem.head _); simpa [Atom.holds] using this
  rcases List.mem_cons.1 hc with rfl | hc
  · exact h false real x pc s ready (hb false rfl)
  rcases List.mem_cons.1 hc with rfl | hc
  · exact h true real x pc s ready (hb true rfl)
  cases hc

theorem sat (f : Form) (hidx : -1 < f.seeIndex) (hfl : f.seeFloor = none) (D : Bool → F → Prog) (see : Int)
    (ks : List Nat) : ∀ c ∈ cases D see ks, ∃ s : State, UserReady f s ∧ c.ctx.Holds s.regs := by
  intro c hc
  have one (b : Bool) : ∃ s : State, UserReady f s ∧ (caseB D see ks b).ctx.Holds s.regs := by
    refine ⟨readyState b, readyState_ready f hidx hfl b, ?_⟩
    intro a ha; simp only [caseB, List.mem_singleton] at ha; subst ha
    simp [Atom.holds, readyState_bti]
  rcases List.mem_cons.1 hc with rfl | hc
  · exact one false
  rcases List.mem_cons.1 hc with rfl | hc
  · exact one true
  cases hc

theorem covers (f : Form) (D : Bool → F → Prog) (see : Int) (ks : List Nat) (s : State) (_ : UserReady f s) :
    ∃ c ∈ cases D see ks, c.ctx.Holds s.regs := by
  refine ⟨caseB D see ks (featureAt s.regs .FEAT_BTI), by cases featureAt s.regs .FEAT_BTI <;> simp [cases], ?_⟩
  intro a ha; simp only [caseB, List.mem_singleton] at ha; subst ha; simp [Atom.holds]

theorem eodW_reads {ls : List Loc} (hl : ∀ l ∈ btiReads, l ∈ ls) (b : Bool) {k : Prog} (hk : k.Reads ls) :
    (eodW b k).Reads ls := by
  cases b
  · exact hk
  · exact .test (fun s s' h => btiFault_agree hl s s' h)
      (.call (fun s s' h => by simp only [pcBits_agree hl s s' h]) (fun _ => hk)) hk

theorem reads_ok (D : Bool → F → Prog) (see : Int) (ks : List Nat) (ls : List Loc)
    (hD : ∀ b x, (D b x).Reads ls) :
    ∀ c ∈ cases D see ks, ∀ (real : Type) [SailReal real] (x : F), (c.prog real x).Reads ls := by
  intro c hc real _ x
  rcases List.mem_cons.1 hc with rfl | hc
  · exact prefix_reads _ _ _ (hD false x)
  rcases List.mem_cons.1 hc with rfl | hc
  · exact prefix_reads _ _ _ (hD true x)
  cases hc

/-- The FormSpec of a form in this shape. -/
@[expose]
noncomputable def spec {f : Form} (D : Bool → F → Prog) (ks : List Nat) (ls : List Loc)
    (hD : ∀ b x, (D b x).Reads ls) (enc : F → BitVec 32)
    (encode_mask : ∀ x, enc x &&& f.mask = f.value) (encode_inj : Function.Injective enc)
    (encode_onto : ∀ w, w &&& f.mask = f.value → (∀ c ∈ f.reserved, w &&& c.1 ≠ c.2) → ∃ x, enc x = w)
    (hidx : -1 < f.seeIndex) (hfl : f.seeFloor = none) : FormSpec f where
  Fields := F
  encode := enc
  encode_mask := encode_mask
  encode_inj := encode_inj
  encode_onto := encode_onto
  cases := cases D f.seeIndex ks
  sat := sat f hidx hfl D f.seeIndex ks
  covers := covers f D f.seeIndex ks
  reads := ls
  reads_ok := reads_ok D f.seeIndex ks ls hD

theorem spec_step {f : Form} {D : Bool → F → Prog} {ks : List Nat} {ls : List Loc} {hD : ∀ b x, (D b x).Reads ls}
    {enc : F → BitVec 32} {em ei eo hidx hfl} (h : DecodeEq f enc D ks) :
    StepTheorem (spec (f := f) D ks ls hD enc em ei eo hidx hfl) :=
  step h


end IsaWitness.Std.EodCases
