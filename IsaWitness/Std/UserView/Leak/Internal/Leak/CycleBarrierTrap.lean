/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleRemaining
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBtiPure
public import IsaWitness.Std.Forms.System.Dmb
public import IsaWitness.Std.Forms.System.Brk
public import IsaWitness.Std.Forms.System.Svc

public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBarrierTrap`: Unconditional `FormStepSound` for `.barrier` (1/1) and `.trapOnly` (2/2)

Closes 100% of the `.barrier` bucket (`dmb`) and 100% of the `.trapOnly` bucket (`brk`, `svc`)
unconditionally with zero extra hypotheses:
- `dmb_formStepSound`: `Dmb.witness` (`SEE := see`, `bumps [4096, 4097]`, `btiFault` test,
  `branchTargetException` guard, `sail_barrier`);
- `brk_formStepSound`: `Brk.witness` (`AArch64_SoftwareBreakpoint` is `AlwaysErr`);
- `svc_formStepSound`: `Svc.witness` (`AArch64_CallSupervisor` is `AlwaysErr`).
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

set_option autoImplicit false

/-! ## 1. `AlwaysErr` for `AArch64_SoftwareBreakpoint` and `AArch64_CallSupervisor` -/

theorem ae_softwareBreakpoint (imm : BitVec 16) :
    AlwaysErr (AArch64_SoftwareBreakpoint imm) := by
  unfold AArch64_SoftwareBreakpoint
  repeat' first
    | exact ae_take _ _ _ _
    | (apply ae_bind; intro _)
    | apply ae_ite
    | apply ae_let
    | apply ae_have
    | (apply ae_jp; · intro _)
    | assumption

theorem ae_callSupervisor (imm : BitVec 16) :
    AlwaysErr (AArch64_CallSupervisor imm) := by
  unfold AArch64_CallSupervisor
  repeat' first
    | exact ae_take _ _ _ _
    | (apply ae_bind; intro _)
    | apply ae_ite
    | apply ae_let
    | apply ae_have
    | (apply ae_jp; · intro _)
    | (intro _ hJ; exact hJ _)
    | assumption

theorem softwareBreakpoint_noOk (imm : BitVec 16) (s : State) (a : Unit) (t : State) :
    AArch64_SoftwareBreakpoint imm s ≠ .ok a t := by
  obtain ⟨e, s', he⟩ := (ae_softwareBreakpoint imm).err s
  rw [he]; intro h; cases h

theorem callSupervisor_noOk (imm : BitVec 16) (s : State) (a : Unit) (t : State) :
    AArch64_CallSupervisor imm s ≠ .ok a t := by
  obtain ⟨e, s', he⟩ := (ae_callSupervisor imm).err s
  rw [he]; intro h; cases h

/-! ## 2. `bumps`, `decodePrefix`, and `BtiStep.cases` preserve `ActionLeakPreserved` -/

theorem bumps_actionLeakPreserved (ks : List Nat) (p : Prog)
    (hp : ActionLeakPreserved p.run) :
    ActionLeakPreserved (BtiStep.bumps ks p).run := by
  induction ks with
  | nil => exact hp
  | cons k ks ih =>
    apply ActionLeakPreserved.intro
    intro D s1 s2 t1 t2 hlow h1 h2 hpub hva hmaint hpc
    change (PreSail.occLabel k >>= fun _ => (BtiStep.bumps ks p).run) s1 = .ok () t1 at h1
    change (PreSail.occLabel k >>= fun _ => (BtiStep.bumps ks p).run) s2 = .ok () t2 at h2
    obtain ⟨l, u1, u2, ho1, ho2, hr', hrest'⟩ :=
      occLabel_preserves_public k s1 s2 hlow.regs hlow.rest
    have hm1 : u1.mem = s1.mem := by cases s1; cases ho1; rfl
    have hm2 : u2.mem = s2.mem := by cases s2; cases ho2; rfl
    have he1 : u1.events = s1.events := by cases s1; cases ho1; rfl
    have he2 : u2.events = s2.events := by cases s2; cases ho2; rfl
    have hlowU : LowEq D u1 u2 := ⟨hr', fun pa hpa => by rw [hm1, hm2]; exact hlow.mem pa hpa, hrest'⟩
    simp only [bind, EStateM.bind, ho1] at h1
    simp only [bind, EStateM.bind, ho2] at h2
    have hd1 : eventDelta u1 t1 = eventDelta s1 t1 := by unfold eventDelta; rw [he1]
    have hd2 : eventDelta u2 t2 = eventDelta s2 t2 := by unfold eventDelta; rw [he2]
    have hpub' : ∀ pa ∈ nonDataReadBytes (eventDelta u1 t1), ¬ D pa := by rw [hd1]; exact hpub
    have hva' : dataVATrace (eventDelta u1 t1) = dataVATrace (eventDelta u2 t2) := by
      rw [hd1, hd2]; exact hva
    have hmaint' : maintTrace (eventDelta u1 t1) = maintTrace (eventDelta u2 t2) := by
      rw [hd1, hd2]; exact hmaint
    obtain ⟨hev, hlowT⟩ := ih.elim hlowU h1 h2 hpub' hva' hmaint' hpc
    exact ⟨by rw [← hd1, ← hd2]; exact hev, by rw [← hd1]; exact hlowT⟩

theorem decodePrefix_actionLeakPreserved (see : Int) (ks : List Nat) (p : Prog)
    (hp : ActionLeakPreserved p.run) :
    ActionLeakPreserved (BtiStep.decodePrefix see ks p).run := by
  apply ActionLeakPreserved.intro
  intro D s1 s2 t1 t2 hlow h1 h2 hpub hva hmaint hpc
  simp only [BtiStep.decodePrefix, Prog.run_setRegs] at h1 h2
  let u1 : State := { s1 with regs := Register.SEE.set see s1.regs }
  let u2 : State := { s2 with regs := Register.SEE.set see s2.regs }
  have hlowU : LowEq D u1 u2 :=
    ⟨userContentRegsEq_SEE_set see hlow.regs, hlow.mem, by
      cases s1; cases s2; cases hlow.rest; rfl⟩
  exact (bumps_actionLeakPreserved ks p hp).elim (s1 := u1) (s2 := u2) hlowU h1 h2 hpub hva hmaint hpc

theorem btiStep_actionLeakPreserved {F : Type} (E : BtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    (hexec : ∀ x, ActionLeakPreserved (E.prog x).run) :
    ∀ c ∈ BtiStep.cases E see ks, ∀ (real : Type) [SailReal real] (x : F),
      ActionLeakPreserved (c.prog real x).run := by
  intro c hc real _ x
  rcases List.mem_cons.mp hc with rfl | hc
  · exact decodePrefix_actionLeakPreserved see ks (E.prog x) (hexec x)
  rcases List.mem_cons.mp hc with rfl | hc
  · apply decodePrefix_actionLeakPreserved
    apply ActionLeakPreserved.intro
    intro D s1 s2 t1 t2 hlow h1 h2 hpub hva hmaint hpc
    simp only [Prog.run_test] at h1 h2
    rw [← btiFault_eq_of_userContentRegsEq s1 s2 hlow.regs] at h2
    cases hb : btiFault s1 with
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1 h2
      exact (hexec x).elim hlow h1 h2 hpub hva hmaint hpc
    | true =>
      simp only [hb, ↓reduceIte, Prog.run_call, Call.run, Exc.run] at h1
      cases o : AArch64_BranchTargetException (pcBits s1) s1 with
      | error e u => rw [o] at h1; cases h1
      | ok a u => exact False.elim (branchTargetException_noOk (pcBits s1) s1 a u o)
  cases hc

/-! ## 3. Unconditional `FormStepSound` for `dmb` (`.barrier`, 1/1) -/

/-- Unconditional `FormStepSound` for `dmb` (1/1 form in the `.barrier` bucket). -/
theorem dmb_formStepSound :
    FormStepSound (classifyForm Forms.System.Dmb.witness) Forms.System.Dmb.witness := by
  refine FormStepSound.of_action rfl ?_
  intro c hc real _ x
  have hc' : c ∈ BtiStep.cases (Forms.System.callBody Forms.System.Dmb.operation)
      Forms.System.Dmb.form.seeIndex [4096, 4097] := hc
  refine btiStep_actionLeakPreserved _ _ _ (fun y => ?_) c hc' real x
  apply ActionLeakPreserved.intro
  intro D s1 s2 t1 t2 hlow h1 h2 _ _ _ _
  simp only [Forms.System.callBody, Forms.System.Dmb.operation, Forms.System.dmbCall,
    Prog.run_call, Call.run] at h1 h2
  cases o1 : PreSail.sail_barrier _ s1 with
  | error e u => rw [o1] at h1; cases h1
  | ok a1 u1 =>
    cases o2 : PreSail.sail_barrier _ s2 with
    | error e u => rw [o2] at h2; cases h2
    | ok a2 u2 =>
      rw [o1] at h1; rw [o2] at h2
      simp only [Prog.run_done] at h1 h2
      cases h1; cases h2
      obtain ⟨_, _, _, _, hev, hlowT⟩ := sail_barrier_pair _ D s1 s2 t1 t2 hlow o1 o2
      exact ⟨hev, hlowT.mono fun _ h => .inl h⟩

/-! ## 4. Unconditional `FormStepSound` for `brk` and `svc` (`.trapOnly`, 2/2) -/

/-- Unconditional `FormStepSound` for `brk` (1 of 2 forms in the `.trapOnly` bucket). -/
theorem brk_formStepSound :
    FormStepSound (classifyForm Forms.System.Brk.witness) Forms.System.Brk.witness := by
  refine FormStepSound.of_action rfl ?_
  intro c hc real _ x
  apply ActionLeakPreserved.intro
  intro D s1 s2 t1 t2 _ h1 _ _ _ _ _
  have hc' : c ∈ EodCases.cases Forms.System.Brk.body Forms.System.Brk.form.seeIndex [] := hc
  rcases List.mem_cons.mp hc' with rfl | hc'
  · simp only [EodCases.caseB, BtiStep.decodePrefix, BtiStep.bumps, List.foldr,
      Forms.System.Brk.body, Forms.System.markCompatible, Forms.System.callBody,
      Forms.System.Brk.operation, Bool.false_eq_true, ↓reduceIte, Prog.run_setRegs,
      Prog.run_call, Call.run, Exc.run] at h1
    cases o : AArch64_SoftwareBreakpoint x.imm16 _ with
    | error e u => rw [o] at h1; cases h1
    | ok a u => exact False.elim (softwareBreakpoint_noOk x.imm16 _ a u o)
  rcases List.mem_cons.mp hc' with rfl | hc'
  · simp only [EodCases.caseB, BtiStep.decodePrefix, BtiStep.bumps, List.foldr,
      Forms.System.Brk.body, Forms.System.markCompatible, Forms.System.callBody,
      Forms.System.Brk.operation, ↓reduceIte] at h1
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      set, MonadStateOf.set, EStateM.set, Call.run, Exc.run] at h1
    cases o : AArch64_SoftwareBreakpoint x.imm16 _ with
    | error e u => rw [o] at h1; cases h1
    | ok a u => exact False.elim (softwareBreakpoint_noOk x.imm16 _ a u o)
  cases hc'

/-- Unconditional `FormStepSound` for `svc` (2 of 2 forms in the `.trapOnly` bucket). -/
theorem svc_formStepSound :
    FormStepSound (classifyForm Forms.System.Svc.witness) Forms.System.Svc.witness := by
  refine FormStepSound.of_action rfl ?_
  intro c hc real _ x
  have hc' : c ∈ BtiStep.cases Forms.System.Svc.program Forms.System.Svc.form.seeIndex [] := hc
  refine btiStep_actionLeakPreserved _ _ _ (fun y => ?_) c hc' real x
  apply ActionLeakPreserved.intro
  intro D s1 s2 t1 t2 _ h1 _ _ _ _ _
  simp only [Forms.System.Svc.program, Forms.System.beforeCall, Forms.System.callBody,
    Forms.System.Svc.operation, Prog.run_call, Call.run, Exc.run] at h1
  cases o1 : AArch64_CheckForSVCTrap y.imm16 s1 with
  | error e u => rw [o1] at h1; cases h1
  | ok a1 u1 =>
    rw [o1] at h1; dsimp only at h1
    cases o2 : AArch64_CallSupervisor y.imm16 u1 with
    | error e u => rw [o2] at h1; cases h1
    | ok a2 u2 => exact False.elim (callSupervisor_noOk y.imm16 u1 a2 u2 o2)


end IsaWitness.Std.Leak
end
