/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.SVectorEor
public import IsaWitness.Release.TwoRun.DecodeNoErr
public section
namespace IsaWitness.Release.TwoRun.Simd
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std (State Prog Form FormData UserReady)
open IsaWitness.Forms.Impl IsaWitness.Forms.TwoRun.Simd
set_option autoImplicit false

private theorem successPath (v : View) :
    PathClosed v (fun p => ∀ s, view s.regs = v → ∃ t, p.run s = .ok () t) where
  test f a b ha hb s hs := by
    change ∃ t, (if f (view s.regs) then a.run else b.run) s = .ok () t
    rw [hs]
    cases h : f v
    · exact hb h s hs
    · exact ha h s hs
  bump {site p} hp s hs := by
    obtain ⟨u, hr, he⟩ := bumps_run p [site] s
    obtain ⟨t, ht⟩ := hp u (by rw [hr, hs])
    exact ⟨t, he.trans ht⟩

private theorem writeOk {n : Nat} (i : Fin 32) (val : Regs → BitVec n) :
    NoFailProg (SimdReg.writeV i val) := by
  have closed : SimdControlFacts.ControlClosed NoFailProg :=
    ⟨fun a b => .test a b, fun h => .bump h⟩
  let finish := VectorEnable.askEnabled fun enabled => SimdReg.storeWith i (fun s => val s.regs)
    (fun r => if enabled then SimdLength.lengthAt r else 128)
  have h : NoFailProg finish := by
    unfold finish
    apply SimdControlFacts.askEnabled closed
    intro b
    unfold SimdReg.storeWith
    exact .choose (fun _ _ => ⟨_,rfl⟩) (fun _ => .setRegs .done)
  exact .test (SimdControlFacts.lengthSetup closed true h)
    (SimdControlFacts.lengthSetup closed false h)

theorem vectorOk {v : View} (hg : Granted v) {n : Nat} (sites : List Nat) (i : Fin 32)
    (val : Regs → BitVec n) :
    ∀ s : State, view s.regs = v → ∃ t, (VectorResult.prog sites i val).run s = .ok () t := by
  refine accessPath (successPath v) ?_ ?_ ?_ ?_ ?_
    (fun s _ => (NoFailProg.bumps (writeOk i val) sites).run_ok s)
  · intro a b; rw [hg.1 a] at b; contradiction
  · intro a b; rw [hg.2.1 a] at b; contradiction
  · intro a; rw [hg.2.2.1] at a; contradiction
  · intro a; rw [hg.2.2.1] at a; contradiction
  · intro a b; rw [hg.2.2.2 a] at b; contradiction

/-- Access controls are evaluated after the SEE update and draw-site bookkeeping. -/
theorem decodeOk {form : Form} {d : FormData form} (hl : d.lawful = false) (hstep : d.Step)
    (E : BtiStep.ExecSpec d.Fields) (ks : List Nat)
    (hc : d.cases = BtiStep.cases E form.seeIndex ks)
    {real : Type} [SailReal real] (x : d.Fields) (pc : Int) {s : State}
    (hu : UserReady form s) (hb : s.regs.PSTATE.BTYPE = 0#2)
    (hp : ∀ u : State, view u.regs = view s.regs → ∃ t, (E.prog x).run u = .ok () t) :
    ∃ t, (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t := by
  obtain ⟨c, hm, hh⟩ := BtiStep.covers form E form.seeIndex ks s hu
  simp only [FormData.Step, hl, Bool.false_eq_true, ↓reduceIte] at hstep
  rw [hstep c (hc.symm ▸ hm) real x pc s hu hh]
  simp only [BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · simp only [BtiStep.caseOff]
    obtain ⟨u, hr, he⟩ := decodePrefix_run form.seeIndex ks (E.prog x) s
    rw [he]
    exact hp u (by rw [hr]; rfl)
  · simp only [BtiStep.caseOn]
    obtain ⟨u, hr, he⟩ := decodePrefix_run form.seeIndex ks _ s
    rw [he]
    have hf := btiFault_of_btype hb u hr
    obtain ⟨t, ht⟩ := hp u (by rw [hr]; rfl)
    exact ⟨t, by simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, hf, Bool.false_eq_true, ↓reduceIte, ht]⟩
end IsaWitness.Release.TwoRun.Simd
