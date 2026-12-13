/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.SveAccess.Trap.Defs
import IsaWitness.ModelIface.Core.P.Kit.SveAccess.Trap.Defs
public import IsaWitness.ModelIface.Core.P.Model.SimdAccess
public import IsaWitness.ModelIface.Core.P.Kit.ReadyBtiStep
import IsaWitness.ModelIface.Core.P.Model.SimdAccess
import IsaWitness.ModelIface.Core.P.Model.Regime
import IsaWitness.ModelIface.Core.P.Model.BtiStep
import IsaWitness.ModelIface.Core.P.Kit.ReadyBtiStep
import IsaWitness.ModelIface.Core.P.Model.ModelGenRun

@[expose] public noncomputable section
namespace IsaWitness.Std.SveAccess
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess Regime
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

theorem enterTrap_run (kind : Exception) (code : BitVec 25) (target : BitVec 2) (s : State) :
    (enterTrap kind code target).run s =
      (do
        let record ← ExceptionSyndrome kind
        let pc ← ThisInstrAddr 64
        AArch64_TakeException target { record with syndrome := code } pc 0 : SailM Unit) s := by
  let s1 := bumpState 721 s
  let s2 := bumpState 137 s1
  let s3 := bumpState 6 s2
  have h1 := undef_pure (.model .«ExceptionRecord») (by intro _ _; exact ⟨_, rfl⟩) (nextLabel 721 s)
      s1
  have h2 := undef_pure (.model .«PASpace») (by intro _ _; exact ⟨_, rfl⟩) (nextLabel 137 s1) s2
  have h3 := undef_pure (.bits 56) (by trivial) (nextLabel 6 s2) s3
  obtain ⟨rec, hrec⟩ := h1
  obtain ⟨space, hspace⟩ := h2
  obtain ⟨address, haddress⟩ := h3
  simp only [Undef.run, ModelGen.run_ExceptionRecord, ModelGen.run_PASpace, s1, s2, s3]
      at hrec hspace haddress
  have addr := thisInstrAddr_run s3
  have terminal := exceptionSyndrome_run kind s
  simp only [enterTrap, Prog.run_choose, Prog.run_call, Exc.run, Call.run, Prog.run_done,
    Undef.run, ModelGen.run_ExceptionRecord, ModelGen.run_PASpace, hrec, hspace, haddress, syndrome,
        smTrapRecord, terminal, bind,
    EStateM.bind, s1, s2, s3, addr]
  generalize AArch64_TakeException target
    { exceptype := kind, syndrome := code, syndrome2 := 0#24,
      paddress := { paspace := space, address := address }, vaddress := 0#64,
      ipavalid := false, pavalid := false, NS := 0#1, ipaddress := 0#56,
      trappedsyscallinst := false }
    (bumpState 6 (bumpState 137 (bumpState 721 s))).regs._PC 0
    (bumpState 6 (bumpState 137 (bumpState 721 s))) = result
  cases result with
  | ok value _ => cases value; rfl
  | error _ _ => rfl

theorem sveTrap_run (target : BitVec 2) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (available : haveEL s.regs target = true) (nonzero : target ≠ EL0) :
    SVEAccessTrap target s = (sveTrap target).run s := by
  have query := el2Query_run s cfg.noAArch32Above cfg.aa64el0
  have query' : EL2Enabled () s = .ok (el2At s.regs) (BtiStep.bumpsState (el2Sites s.regs) s) :=
      query
  have initial := haveEL_run target s
  rw [available] at initial
  unfold SVEAccessTrap sveTrap routeTrap
  by_cases target1 : target = EL1
  · subst target
    cases active : el2At s.regs <;> cases tge : hcrTge s.regs <;>
      simp [cfg.el0, EL0, EL1, EL2, ArmFull.assert, PreSail.assert, bind, EStateM.bind,
        Sail.ConcurrencyInterfaceV1.PreSail.readReg_apply, pure_apply, sail_ite_apply, initial,
            haveEL_run, haveEL, query',
        askEL2_run, active, testRegs, hcrTge, tge, enterTrap_run, exceptionSyndrome_run,
        thisInstrAddr_run, syndrome_regs, BtiStep.bumpsState_regs] <;>
      simp_all [EL0, EL1, EL2, haveEL_run, haveEL, query', pure_apply, bind, EStateM.bind]
  · have nonzeroNat : BitVec.toNat target ≠ 0 := fun h =>
      nonzero (BitVec.eq_of_toNat_eq (by simpa [EL0] using h))
    have not0 : target ≠ 0#2 := nonzero
    have not1 : target ≠ 1#2 := target1
    have neq0 : (target == 0#2) = false := beq_eq_false_iff_ne.mpr nonzero
    have neq1 : (target == 1#2) = false := beq_eq_false_iff_ne.mpr target1
    simp [cfg.el0, EL0, EL1, target1, nonzero, nonzeroNat, not0, not1, neq0, neq1, ArmFull.assert,
        PreSail.assert, bind, EStateM.bind,
      Sail.ConcurrencyInterfaceV1.PreSail.readReg_apply, pure_apply, sail_ite_apply, initial,
      enterTrap_run, exceptionSyndrome_run, thisInstrAddr_run, syndrome_regs]

theorem smeTrap_run (code : SMEExceptionType) (target : BitVec 2) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    SMEAccessTrap code target s = (smeTrap
      (match code with
        | .SMEExceptionType_AccessTrap => 0#25
        | .SMEExceptionType_Streaming => 1#25
        | .SMEExceptionType_NotStreaming => 2#25
        | .SMEExceptionType_InactiveZA => 3#25
        | .SMEExceptionType_InaccessibleZT0 => 4#25)
      target).run s := by
  have query := el2Query_run s cfg.noAArch32Above cfg.aa64el0
  have query' : EL2Enabled () s = .ok (el2At s.regs) (BtiStep.bumpsState (el2Sites s.regs) s) :=
      query
  by_cases t0 : target = EL0
  · subst target
    cases active : el2At s.regs <;> cases tge : hcrTge s.regs <;> cases code <;>
      simp [SMEAccessTrap, smeTrap, routeTrap, cfg.el0, EL0, EL1, EL2,
        ArmFull.assert, PreSail.assert, bind, EStateM.bind, PreSail.readReg_apply, pure_apply,
            sail_ite_apply,
        query', askEL2_run, active, testRegs, hcrTge, tge, enterTrap_run, exceptionSyndrome_run,
        thisInstrAddr_run, syndrome_regs, BtiStep.bumpsState_regs, Sail.BitVec.updateSubrange] <;>
            rfl
  · have not0 : target ≠ 0#2 := t0
    by_cases t1 : target = EL1
    · subst target
      cases active : el2At s.regs <;> cases tge : hcrTge s.regs <;> cases code <;>
        simp [SMEAccessTrap, smeTrap, routeTrap, cfg.el0, EL0, EL1, EL2,
          ArmFull.assert, PreSail.assert, bind, EStateM.bind, PreSail.readReg_apply, pure_apply,
              sail_ite_apply,
          query', askEL2_run, active, testRegs, hcrTge, tge, enterTrap_run, exceptionSyndrome_run,
          thisInstrAddr_run, syndrome_regs, BtiStep.bumpsState_regs, Sail.BitVec.updateSubrange] <;>
              rfl
    · have not1 : target ≠ 1#2 := t1
      cases code <;>
        simp [SMEAccessTrap, smeTrap, routeTrap, cfg.el0, EL0, EL1, t0, t1, not0, not1,
          ArmFull.assert, PreSail.assert, bind, EStateM.bind, PreSail.readReg_apply, pure_apply,
              sail_ite_apply,
          enterTrap_run, exceptionSyndrome_run, thisInstrAddr_run, syndrome_regs,
              Sail.BitVec.updateSubrange] <;> rfl

end IsaWitness.Std.SveAccess
end
