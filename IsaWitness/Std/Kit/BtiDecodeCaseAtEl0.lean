/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Model.BtiStep

public section
namespace IsaWitness.Std.BtiStep

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

variable {F : Type}

private theorem stepOffAtEl0 {f : Form} {enc : F → BitVec 32} {body : F → SailM Unit} {E : ExecSpec F} {ks : List Nat}
    (hdec : DecodeEq enc body f.seeIndex ks) (hexec : ExecEq body E) (real : Type) [SailReal real] (x : F) (pc : Int) (s : State)
    (atEl0 : s.regs.PSTATE.EL = 0#2) (see : Register.SEE.get s.regs < f.seeIndex)
    (h : (caseOff E f.seeIndex ks).ctx.Holds s.regs) :
    __DecodeA64 (real := real) pc (enc x) s = ((caseOff E f.seeIndex ks).prog real x).run s := by
  have hbti : featureAt s.regs .FEAT_BTI = false := by
    have := h _ (List.Mem.head _); simpa [Atom.holds] using this
  rw [hdec real x pc s (decide_eq_true see)]
  simp only [caseOff, decodePrefix, Prog.run_setRegs, run_bumps]
  generalize hs2 : bumpsState ks { s with regs := Register.SEE.set f.seeIndex s.regs } = s2
  have el0 : s2.regs.PSTATE.EL = 0#2 := by rw [← hs2, bumpsState_regs]; exact atEl0
  have hb2 : featureAt s2.regs .FEAT_BTI = false := by rw [← hs2, bumpsState_regs]; exact hbti
  simp only [EStateM.bind, eod_off s2 hb2]
  exact hexec x _ el0

private theorem stepOnAtEl0 {f : Form} {enc : F → BitVec 32} {body : F → SailM Unit} {E : ExecSpec F} {ks : List Nat}
    (hdec : DecodeEq enc body f.seeIndex ks) (hexec : ExecEq body E) (real : Type) [SailReal real] (x : F) (pc : Int) (s : State)
    (atEl0 : s.regs.PSTATE.EL = 0#2) (a64 : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) (see : Register.SEE.get s.regs < f.seeIndex)
    (h : (caseOn E f.seeIndex ks).ctx.Holds s.regs) :
    __DecodeA64 (real := real) pc (enc x) s = ((caseOn E f.seeIndex ks).prog real x).run s := by
  have hbti : featureAt s.regs .FEAT_BTI = true := by
    have := h _ (List.Mem.head _); simpa [Atom.holds] using this
  rw [hdec real x pc s (decide_eq_true see)]
  simp only [caseOn, decodePrefix, Prog.run_setRegs, run_bumps, Prog.run_test]
  generalize hs2 : bumpsState ks { s with regs := Register.SEE.set f.seeIndex s.regs } = s2
  have el0 : s2.regs.PSTATE.EL = 0#2 := by rw [← hs2, bumpsState_regs]; exact atEl0
  have hb2 : featureAt s2.regs .FEAT_BTI = true := by rw [← hs2, bumpsState_regs]; exact hbti
  have nrw : s2.regs.PSTATE.nRW = 0#1 := by rw [← hs2, bumpsState_regs]; exact a64
  have aa : featureAt s2.regs .FEAT_AA64EL0 = true := by rw [← hs2, bumpsState_regs]; exact aa64
  simp only [EStateM.bind, eod_on_btc s2 hb2 nrw aa, btc_run s2 hb2 nrw aa]
  cases hb : btiFault s2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hexec x _ el0
  · simp only [↓reduceIte, Prog.run_call, Call.run, Exc.run, bteAt_run]
    obtain ⟨e, s', he⟩ := (ae_bte (pcBits s2)).err s2
    rw [he]

theorem decodeCaseAtEl0 {f : Form} {enc : F → BitVec 32} {body : F → SailM Unit} {E : ExecSpec F} {ks : List Nat}
    (hdec : DecodeEq enc body f.seeIndex ks) (hexec : ExecEq body E) :
    ∀ c ∈ cases E f.seeIndex ks, ∀ (real : Type) [SailReal real] (x : F) (pc : Int) (s : State),
      s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 →
      featureAt s.regs .FEAT_AA64EL0 = true → Register.SEE.get s.regs < f.seeIndex →
      c.ctx.Holds s.regs → __DecodeA64 (real := real) pc (enc x) s = (c.prog real x).run s := by
  intro c hc real _ x pc s atEl0 a64 aa64 see hctx
  rcases List.mem_cons.1 hc with rfl | hc
  · exact stepOffAtEl0 hdec hexec real x pc s atEl0 see hctx
  rcases List.mem_cons.1 hc with rfl | hc
  · exact stepOnAtEl0 hdec hexec real x pc s atEl0 a64 aa64 see hctx
  cases hc

end IsaWitness.Std.BtiStep
end
