/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Mapped
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.Fetch
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.FetchPrelude
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.TagsChoice.FetchTC

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView.S4Proofs
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

/-- D819/D879: a successful EL0 fetch leaves `tags` and `choiceState` unchanged. -/
theorem fetch_tagsChoice (s : State) (w : BitVec 32) (t : State) (sc : FetchScopeNS s)
    (h : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) t) :
    t.tags = s.tags ∧ t.choiceState = s.choiceState := by
  obtain ⟨acc, c, descriptor, scope⟩ := sc.scope
  obtain ⟨actualAcc, created, create, hacc, descFrame, -, -, -⟩ := ifetchAcc_run descriptor
  subst actualAcc
  obtain ⟨valid, nonsecure⟩ := scope_security scope
  let afterBit : State := { created with regs := Register.BTypeCompatible.set false created.regs }
  have regsBit : afterBit.regs = Register.BTypeCompatible.set false s.regs := by
    dsimp only [afterBit]; rw [descFrame.1]
  have step := checkSoftwareStep_off afterBit
    (by rw [regsBit]; exact sc.el0)
    (by rw [regsBit]; exact scope.noA32)
    (by rw [regsBit]; exact valid)
    (by rw [regsBit]; exact nonsecure)
    (by rw [regsBit]; exact sc.softwareStepOff)
  have hP : ∀ r : EStateM.Result (Sail.Error ArmFull.exception) State (__InstrEnc × BitVec 32),
      r = (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s →
      r = .ok (.__A64, w) t → t.tags = s.tags ∧ t.choiceState = s.choiceState := by
    intro r hr hok
    rw [hr] at hok; clear r hr
    revert hok
    let P (res : EStateM.Result (Sail.Error ArmFull.exception) State (__InstrEnc × BitVec 32)) :
        Prop := res = .ok (.__A64, w) t → t.tags = s.tags ∧ t.choiceState = s.choiceState
    change P ((__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s)
    unfold __FetchInstr
    refine afterQuiet (P := P) (Quiet.bv _ _) fun _ => ?_
    refine afterQuiet (P := P) (Quiet.bv _ _) fun _ => ?_
    refine afterQuiet (P := P) (Quiet.boolAt _) fun _ => ?_
    refine afterQuiet (P := P) (by unfold undefined___InstrEnc; quiet_tac) fun _ => ?_
    refine afterQuiet (P := P) (Quiet.bv _ _) fun _ => ?_
    rw [IsaWitness.Std.Regime.bind_okS create]
    rw [IsaWitness.Std.Regime.bind_okS
      (show SetBTypeCompatible false created = .ok () afterBit from rfl)]
    refine result_after_ok (P := P) step fun _ afterStep frame => ?_
    have regsCut : afterStep.regs = cutRegs s := by
      rw [frame.1, cutRegs]; exact congrArg (Register.__InstructionStep.set false) regsBit
    have a64 : afterStep.regs.PSTATE.nRW = 0#1 := by rw [regsCut]; exact sc.aarch64
    have pcEq : afterStep.regs._PC = s.regs._PC := by rw [regsCut]; rfl
    rw [IsaWitness.Std.Regime.bind_okS
      (show readReg Register.PSTATE afterStep = .ok afterStep.regs.PSTATE afterStep from rfl)]
    simp only [a64, beq_self_eq_true, ite_true]
    rw [IsaWitness.Std.Regime.bind_okS (alignedPC afterStep (by rw [pcEq]; exact sc.aligned))]
    rw [IsaWitness.Std.Regime.bind_okS
      (show PC_read () afterStep = .ok afterStep.regs._PC afterStep from rfl)]
    rw [pcEq]
    intro hrun
    dsimp only [Bind.bind, EStateM.bind] at hrun
    cases hm : AArch64_MemSingle_read s.regs._PC 4 acc true afterStep with
    | error e st => rw [hm] at hrun; cases hrun
    | ok word afterMem =>
      rw [hm] at hrun
      dsimp only at hrun
      cases hi : AArch64_CheckIllegalState () afterMem with
      | error e st => rw [hi] at hrun; cases hrun
      | ok u afterIl =>
        rw [hi] at hrun
        simp only [Pure.pure, EStateM.pure] at hrun
        obtain ⟨_, rfl⟩ := EStateM.Result.ok.inj hrun
        have h1 := memSingleRead_tc_sf s.regs._PC 4 acc true afterStep word afterMem hm
        have h2 := checkIllegalState_tc_sf () afterMem u afterIl hi
        have h3 : (afterIl.tags, afterIl.choiceState) =
            (afterStep.tags, afterStep.choiceState) := h2.trans h1
        have h4 : afterStep.tags = s.tags := frame.2.2.2.2.2.2.trans descFrame.2.2.2.2.2.2
        have h5 : afterStep.choiceState = s.choiceState := frame.2.2.2.1.trans descFrame.2.2.2.1
        exact ⟨(congrArg Prod.fst h3).trans h4, (congrArg Prod.snd h3).trans h5⟩
  exact hP _ rfl h

end IsaWitness.Std.UserView.S4Proofs
