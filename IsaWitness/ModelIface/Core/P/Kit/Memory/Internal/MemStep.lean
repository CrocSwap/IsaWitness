/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Defs.MemStep
import IsaWitness.ModelIface.Core.P.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.P.Model.BtiStep
public import IsaWitness.ModelIface.Core.P.Model.Regime

@[expose] public noncomputable section

/-! # Step theorems for memory forms

`BtiStep.ExecEq` hands the family's execute only `EL = EL0`. A memory form's execute also builds an
access
descriptor (`Memory.AccDescEL0`), whose run needs AArch64 state, no AArch32 above EL0, AArch64 EL0
and a valid
security encoding: all in `UserReady`, and all kept by the decode (which sets `SEE` and advances
draw sites only).
`ExecEqM` is `ExecEq` with those facts (`MemReady`); `spec_step` gives the same `BtiStep.spec` its
step theorem. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.BtiStep IsaWitness.Std.Regime
set_option autoImplicit false

namespace IsaWitness.Std.MemStep

variable {F : Type}

theorem memReady_of {f : Form} {s : State} (ready : UserReady f s) : MemReady s :=
  ⟨ready.el0, ready.aarch64, ready.noAArch32Above, ready.aa64el0, ready.securityEncoding,
      ready.implementationParameters⟩

/-- The decode keeps `MemReady`: it sets `SEE` and advances draw sites only. -/
theorem memReady_decode (see : Int) (ks : List Nat) {s : State} (h : MemReady s) :
    MemReady (bumpsState ks { s with regs := Register.SEE.set see s.regs }) := by
  have hr := bumpsState_regs ks { s with regs := Register.SEE.set see s.regs }
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hr]
  · exact h.el0
  · exact h.nRW
  · exact h.noAArch32Above
  · exact h.aa64el0
  · exact h.securityEncoding
  · exact h.implementationParameters

theorem step_off {f : Form} {enc : F → BitVec 32} {body : F → SailM Unit} {E : ExecSpec F} {ks :
    List Nat}
    (hdec : DecodeEq enc body f.seeIndex ks) (hexec : ExecEqM body E) (real : Type) [SailReal real]
        (x : F) (pc : Int)
    (s : State) (ready : UserReady f s) (h : (caseOff E f.seeIndex ks).ctx.Holds s.regs) :
    __DecodeA64 (real := real) pc (enc x) s = ((caseOff E f.seeIndex ks).prog real x).run s := by
  have hbti : featureAt s.regs .FEAT_BTI = false := by
    have := h _ (List.Mem.head _); simpa [Atom.holds] using this
  rw [hdec real x pc s (ready_see f s ready)]
  simp only [caseOff, decodePrefix, Prog.run_setRegs, run_bumps]
  have hm := memReady_decode f.seeIndex ks (memReady_of ready)
  generalize hs2 : bumpsState ks { s with regs := Register.SEE.set f.seeIndex s.regs } = s2 at hm
  have hb2 : featureAt s2.regs .FEAT_BTI = false := by rw [← hs2, bumpsState_regs]; exact hbti
  simp only [EStateM.bind, eod_off s2 hb2]
  exact hexec x _ hm

theorem step_on {f : Form} {enc : F → BitVec 32} {body : F → SailM Unit} {E : ExecSpec F} {ks : List
    Nat}
    (hdec : DecodeEq enc body f.seeIndex ks) (hexec : ExecEqM body E) (real : Type) [SailReal real]
        (x : F) (pc : Int)
    (s : State) (ready : UserReady f s) (h : (caseOn E f.seeIndex ks).ctx.Holds s.regs) :
    __DecodeA64 (real := real) pc (enc x) s = ((caseOn E f.seeIndex ks).prog real x).run s := by
  have hbti : featureAt s.regs .FEAT_BTI = true := by
    have := h _ (List.Mem.head _); simpa [Atom.holds] using this
  rw [hdec real x pc s (ready_see f s ready)]
  simp only [caseOn, decodePrefix, Prog.run_setRegs, run_bumps, Prog.run_test]
  have hm := memReady_decode f.seeIndex ks (memReady_of ready)
  generalize hs2 : bumpsState ks { s with regs := Register.SEE.set f.seeIndex s.regs } = s2 at hm
  have hb2 : featureAt s2.regs .FEAT_BTI = true := by rw [← hs2, bumpsState_regs]; exact hbti
  simp only [EStateM.bind, eod_on_btc s2 hb2 hm.nRW hm.aa64el0, btc_run s2 hb2 hm.nRW hm.aa64el0]
  cases hb : btiFault s2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hexec x _ hm
  · simp only [↓reduceIte, Prog.run_call, Call.run, Exc.run, bteAt_run]
    obtain ⟨e, s', he⟩ := (ae_bte (pcBits s2)).err s2
    rw [he]

theorem step {f : Form} {enc : F → BitVec 32} {body : F → SailM Unit} {E : ExecSpec F} {ks : List
    Nat}
    (hdec : DecodeEq enc body f.seeIndex ks) (hexec : ExecEqM body E) :
    ∀ c ∈ cases E f.seeIndex ks, ∀ (real : Type) [SailReal real] (x : F) (pc : Int) (s : State),
      UserReady f s → c.ctx.Holds s.regs → __DecodeA64 (real := real) pc (enc x) s = (c.prog real
          x).run s := by
  intro c hc real _ x pc s ready hctx
  rcases List.mem_cons.1 hc with rfl | hc
  · exact step_off hdec hexec real x pc s ready hctx
  rcases List.mem_cons.1 hc with rfl | hc
  · exact step_on hdec hexec real x pc s ready hctx
  cases hc

/-- The step theorem of `BtiStep.spec` from a memory-form execute equation. -/
theorem spec_step {f : Form} {E : ExecSpec F} {ks : List Nat} {enc : F → BitVec 32} {em ei eo hidx
    hfl}
    {body : F → SailM Unit} (hdec : DecodeEq enc body f.seeIndex ks) (hexec : ExecEqM body E) :
    StepTheorem (BtiStep.spec (f := f) E ks enc em ei eo hidx hfl) :=
  step hdec hexec

end IsaWitness.Std.MemStep

