/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import all IsaWitness.Std.Cycle.Stmt.S3ScopedV1
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryV2Sat
public import IsaWitness.Std.Cycle.Proof.S3ReadyExec
public import IsaWitness.Std.Cycle.Stmt.S3ScopedV1
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Forms.System.PacHint
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Forms.System

namespace IsaWitness.Chip.GB10.AutiaV2
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
public section

theorem first (real : Type) [SailReal real] (s : State) (d : DecodedForm fullInventory)
    (cl : classify fullInventory 0xD50321BF#32 = some d)
    (c : Case d.witness.spec.Fields) (hc : c ∈ d.witness.spec.cases)
    (S : ∀ {α : Type}, State → Call α → Prop) :
    (c.prog real d.fields).run s = .error (.User (.Error_See "HINT")) {s with regs := Register.SEE.set 63 s.regs} ∧
    (c.prog real d.fields).CallArgs S (fun _ => True) := by
  have hf := Option.some.inj ((classifyForm_of_classify cl).symm.trans SeeRetryV2Sat.armC_autia_sat.1)
  rcases d with ⟨f,W,hinv,x⟩
  simp only at hf
  subst f
  have hw : W = Autia.witness := Option.some.inj (hinv.symm.trans (rfl : fullInventory Autia.form = some Autia.witness))
  subst W
  have hx : x = (⟨0#1,1#1⟩ : Autia.Fields) := Autia.witness.spec.encode_inj (s7_classify_sound _ _ _ cl)
  subst x
  have hm : c ∈ [EodCases.caseB Autia.body 63 [] false, EodCases.caseB Autia.body 63 [] true] := hc
  rcases List.mem_cons.mp hm with h | h
  · subst c
    exact ⟨rfl, by change True; trivial⟩
  · have hh := List.mem_singleton.mp h
    subst c
    exact ⟨rfl, by change True; trivial⟩
theorem executed (real : Type) [SailReal real] (s u : State) (d : DecodedForm fullInventory)
    (c : Case d.witness.spec.Fields) (he : ExecForm real fullInventory 0xD50321BF#32 s u d c)
    (S : ∀ {α : Type}, State → Call α → Prop) :
    (c.prog real d.fields).run u = .error (.User (.Error_See "HINT")) {u with regs := Register.SEE.set 63 u.regs} ∧
    (c.prog real d.fields).CallArgs S (fun _ => True) := by
  rcases he with ⟨hc,_,⟨cl,_⟩ | ⟨d0,c0,e,cl,hc0,_,hr,_,hAbove,_⟩⟩
  · exact first real u d cl c hc S
  · rw [(first real s d0 cl c0 hc0 S).1] at hr
    cases hr
    have h : classifyAbove fullInventory 63 0xD50321BF#32 = none :=
      SeeRetryArms.classifyAbove_none SeeRetryAut.autia_above_none
    change classifyAbove fullInventory 63 0xD50321BF#32 = some d at hAbove
    rw [h] at hAbove
    cases hAbove

theorem fetch_same {s a b : State} {x y : __InstrEnc × BitVec 32}
    (h : ReachFetch s a x) (h' : ReachFetch s b y) : a = b := by
  obtain ⟨_,_,_,_,_,h0,h1,h2,h3,h4⟩ := h
  obtain ⟨_,_,_,_,_,g0,g1,g2,g3,g4⟩ := h'
  rw [h0] at g0; cases g0
  rw [h1] at g1; cases g1
  rw [h2] at g2; cases g2
  rw [h3] at g3; cases g3
  rw [h4] at g4; cases g4
  rfl

theorem word {s a b : State} {x : __InstrEnc × BitVec 32}
    (h : ReachExec s a b x 0xD50321BF#32) :
    ∀ {a' b' x' w}, ReachExec s a' b' x' w → w = 0xD50321BF#32 := by
  rintro _ _ _ _ ⟨s4,g,f,_⟩
  obtain ⟨_,g',f',_⟩ := h
  rw [fetch_same g g', f'] at f
  cases f
  rfl
theorem scope (real : Type) [SailReal real] (S : ∀ {α : Type}, State → Call α → Prop)
    {s a b : State} {x : __InstrEnc × BitVec 32} (h : ReachExec s a b x 0xD50321BF#32) :
    S3RunScope real S fullInventory s := by
  intro sF sX sExec drawn w d c hr he
  obtain rfl := word h hr
  exact (executed real sX sExec d c he S).2

theorem impossible (real : Type) [SailReal real]
    {s a b t : State} {x : __InstrEnc × BitVec 32} (h : ReachExec s a b x 0xD50321BF#32)
    (hel : t.regs.PSTATE.EL = 0#2) : ¬ CycleOutcome real fullInventory s t := by
  intro ho
  cases ho with
  | instr w sf sx u mid d c he _ hr hm =>
    obtain ⟨_,_,hr⟩ := hr
    obtain rfl := word h hr
    rw [(executed real sx u d c he (fun _ _ => True)).1] at hm
    rcases hm with hm | ⟨hm,_⟩ <;> cases hm
  | exc cls hx =>
    rcases hx with ⟨_,el,_,_,_,he,_,hel',_⟩ | hs
    · rw [hel] at hel'
      subst el
      rcases he with e | e | e <;> cases e
    cases hs with
    | fetch _ _ _ _ hf herr =>
      obtain ⟨_,g,f,_⟩ := h
      rw [fetch_same hf g,f] at herr
      cases herr
    | taken _ _ sx u _ _ w d c hr he herr =>
      obtain rfl := word h hr
      rw [(executed real sx u d c he (fun _ _ => True)).1] at herr
      cases herr
    | undefined _ sx u _ _ w d c e hr he herr hk =>
      obtain rfl := word h hr
      rw [(executed real sx u d c he (fun _ _ => True)).1] at herr
      cases herr
      exact Bool.noConfusion hk
end
end IsaWitness.Chip.GB10.AutiaV2
