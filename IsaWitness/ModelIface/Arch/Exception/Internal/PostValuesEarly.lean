/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.PostValuesEarly
import IsaWitness.ModelIface.Arch.Exception.Defs.PostValuesEarly
public import IsaWitness.ModelIface.Arch.Exception.Internal.Post5Reads
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryValueFrames
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

-- CORE: compose the exact PSTATE writes with their source NMI, SCTLR and PAN reads.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Exception
set_option autoImplicit false


open IsaWitness.Std.Mem

theorem sctlr_entry_run (el : BitVec 2) (s : State) (above : el ≠ EL0) :
    SCTLR_read el s = .ok (entrySctlr el s.regs) (bumpState 667 s) := by
  rcases el_cases el above with rfl | rfl | rfl
  · exact IsaWitness.Std.LdstKit.sctlrRead_run s EL1 (Or.inl rfl)
  · exact IsaWitness.Std.LdstKit.sctlrRead_run s EL2 (Or.inr rfl)
  · simp (config := { decide := true }) only [SCTLR_read, bind, EStateM.bind, ArmFull.occLabel,
      occLabel_run,
      ArmFull.undefined_bitvector_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, readReg,
          PreSail.readReg,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, entrySctlr, bumpState,
      ite_true, ite_false] <;> rfl

/-- After entry has written the target EL, a current-regime SCTLR read is the target-bank read. -/
theorem sctlr_current_entry_eq (el : BitVec 2) (s : State)
    (current : s.regs.PSTATE.EL = el) (above : el ≠ EL0) :
    SCTLR_read__1 () s = SCTLR_read el s := by
  unfold SCTLR_read__1 S1TranslationRegime__1
  simp only [Bind.bind, EStateM.bind, show ArmFull.readReg Register.PSTATE s = .ok s.regs.PSTATE s
      from rfl,
    current, S1TranslationRegime, bne_iff_ne.mpr above, ite_true, Pure.pure, EStateM.pure]

private theorem p5A_value {s t : State} (h : p5A s = .ok () t) :
    t.regs.PSTATE = { s.regs.PSTATE with SS := 0#1 } := by
  change (.ok () { s with regs := Register.PSTATE.set { s.regs.PSTATE with SS := 0#1 } s.regs }
    : EStateM.Result (Sail.Error exception) State Unit) = .ok () t at h
  cases h
  rfl

private theorem p5M_a64_value {s t : State} (h : p5M false s = .ok () t) :
    t.regs.PSTATE = { s.regs.PSTATE with D := 1#1, A := 1#1, I := 1#1, F := 1#1, IL := 0#1 } := by
  have read (x : State) : ArmFull.readReg Register.PSTATE x = .ok x.regs.PSTATE x := rfl
  have writePstate (p : ProcState) (x : State) :
      ArmFull.writeReg Register.PSTATE p x =
        .ok .unit { x with regs := Register.PSTATE.set p x.regs } := rfl
  simp only [p5M, Bind.bind, EStateM.bind, read, writePstate, Bool.false_eq_true, ite_false,
      Pure.pure,
    EStateM.pure] at h
  cases h
  rfl

private theorem p5P_value (pan : Bool) {s t : State} (h : p5P pan s = .ok () t) :
    t.regs.PSTATE = if pan then { s.regs.PSTATE with PAN := 1#1 } else s.regs.PSTATE := by
  cases pan
  · change (.ok () s : EStateM.Result (Sail.Error exception) State Unit) = .ok () t at h
    cases h
    rfl
  · change (.ok () { s with regs := Register.PSTATE.set { s.regs.PSTATE with PAN := 1#1 } s.regs }
      : EStateM.Result (Sail.Error exception) State Unit) = .ok () t at h
    cases h
    rfl

private theorem p5N_value (nmi : Bool) {s t : State} (h : p5N nmi s = .ok () t) :
    ∃ ctrl : Option (BitVec 64),
      ctrl.isSome = nmi ∧
      (∀ w, ctrl = some w → ∃ u, SCTLR_read__1 () s = .ok w u) ∧
      t.regs.PSTATE = ctrl.elim s.regs.PSTATE
        (fun w => { s.regs.PSTATE with ALLINT := ~~~(_get_SCTLRType_SPINTMASK w) }) := by
  cases nmi
  · change (.ok () s : EStateM.Result (Sail.Error exception) State Unit) = .ok () t at h
    cases h
    exact ⟨none, rfl, (fun _ he => by cases he), rfl⟩
  · change ((SCTLR_read__1 () >>= fun w => do
      let _ ← ArmFull.writeReg Register.PSTATE
        { s.regs.PSTATE with ALLINT := ~~~(_get_SCTLRType_SPINTMASK w) }
      pure ()) s) = .ok () t at h
    obtain ⟨v, u, read, hr⟩ := bind_ok h
    let p := { s.regs.PSTATE with ALLINT := ~~~(_get_SCTLRType_SPINTMASK v) }
    change (.ok () { u with regs := Register.PSTATE.set p u.regs }
      : EStateM.Result (Sail.Error exception) State Unit) = .ok () t at hr
    cases hr
    exact ⟨some v, rfl, (fun _ he => by cases he; exact ⟨u, read⟩), rfl⟩


source_success_projection_frame p5A_sctlr3 : (fun (_ : Unit) => p5A) using entrySctlr3
source_success_projection_frame p5N_sctlr3 : (fun (b : Bool) => p5N b) using entrySctlr3
source_success_projection_frame p5M_sctlr3 : (fun (b : Bool) => p5M b) using entrySctlr3
source_success_projection_frame p5P_sctlr3 : (fun (b : Bool) => p5P b) using entrySctlr3
source_success_projection_frame p5P_cfg_ok : (fun (b : Bool) => p5P b) using cfg

/-- The source run produces the NMI/PAN guards, SCTLR observation, and exact PSTATE
at the start of `p5R`. The remainder still runs from that same cut state. -/
theorem post5_early_values (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off vo : Int) (spsr : BitVec 64) (s t : State)
    (h : post5 el rec ret off false false vo spsr s = .ok () t) :
    ∃ (cut nmiCut : State) (nmi pan : Bool) (ctrl : Option (BitVec 64)),
      cfg nmiCut = cfg s ∧ entrySctlr3 nmiCut = entrySctlr3 s ∧
      cfg cut = cfg s ∧ entrySctlr3 cut = entrySctlr3 s ∧
      QueryD (nmiCond el) s nmi ∧ QueryD panCond s pan ∧
      ctrl.isSome = nmi ∧ (∀ w, ctrl = some w → ∃ u, SCTLR_read__1 () nmiCut = .ok w u) ∧
      cut.regs.PSTATE = post5EarlyPstate s.regs.PSTATE ctrl pan ∧
      p5R el rec ret off false false vo spsr cut = .ok () t := by
  rw [post5_split] at h
  obtain ⟨_, a, ha, h⟩ := bind_ok h
  obtain ⟨nmi, b, hnmi, h⟩ := bind_ok h
  obtain ⟨_, c, hn, h⟩ := bind_ok h
  obtain ⟨_, d, hm, h⟩ := bind_ok h
  obtain ⟨pan, e, hpan, h⟩ := bind_ok h
  obtain ⟨_, f, hp, tail⟩ := bind_ok h
  obtain ⟨ctrl, active, ctlRead, nWrite⟩ := p5N_value nmi hn
  have ca := p5A_cfg s
  rw [ha] at ca
  have sameN := nmi_rmte el a
  rw [hnmi] at sameN
  have cb := (cfg_of_rmte b a sameN).trans ca
  have cc := p5N_cfg nmi b
  rw [hn] at cc
  have cd := p5M_cfg false c
  rw [hm] at cd
  have sameP := pan_rmte d
  rw [hpan] at sameP
  have hnmi' := nmi_queryD el a s ca nmi b hnmi
  have hpan' := pan_queryD d s (cd.trans (cc.trans cb)) pan e hpan
  have rPan : e.regs = d.regs := congrArg Prod.fst sameP
  have rNmi : b.regs = a.regs := congrArg Prod.fst sameN
  have cPan : cfg e = cfg d := cfg_of_rmte e d sameP
  have cOut := (p5P_cfg_ok pan e () f hp).trans (cPan.trans (cd.trans (cc.trans cb)))
  have sNmi : entrySctlr3 b = entrySctlr3 s := by
    unfold entrySctlr3
    rw [rNmi]
    exact p5A_sctlr3 () s () a ha
  have sPan : entrySctlr3 e = entrySctlr3 d := by unfold entrySctlr3; rw [rPan]
  have sOut := (p5P_sctlr3 pan e () f hp).trans
    (sPan.trans ((p5M_sctlr3 false c () d hm).trans ((p5N_sctlr3 nmi b () c hn).trans sNmi)))
  refine ⟨f, b, nmi, pan, ctrl, cb, sNmi, cOut, sOut, hnmi', hpan', active, ctlRead, ?_, tail⟩
  rw [p5P_value pan hp, rPan, p5M_a64_value hm, nWrite, rNmi, p5A_value ha] <;> rfl

end IsaWitness.Std.Exception
