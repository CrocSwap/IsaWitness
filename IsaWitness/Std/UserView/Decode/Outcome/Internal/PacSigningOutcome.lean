/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.ReadyBtiStep
import IsaWitness.Std.Kit.LoadStore.Align
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemControlNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome

public import IsaWitness.Std.UserView.Decode.Forms.Internal.PacSigningControl
public import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryBodyOutcome
import all IsaWitness.Std.UserView.Decode.Forms.Internal.PacSigningControl
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryBodyOutcome
public section

/-! Live key selection and trap controls for the PACIA and PACIB Sail signing actions. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false


private theorem pacKeyTail_ready (keyA : Bool) (x y : BitVec 64) (s : State) (key : BitVec 128)
    (enable : BitVec 1) (trap3 : Bool) (phase : CycleExecReady s)
    (sign : ∃ out t, AddPAC x y key false s = .ok out t ∧ CycleExecReady t)
    (trap : trap3 = true → ∃ t, TrapPACUse EL3 s = .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t) :
    MemoryBodyOutcome CycleExecReady ((if keyA then pacTailA x y else pacTailB x y) (key, enable, false, trap3) s) := by
  have disabled : enable = 0#1 ∨ enable = 1#1 := by
    have h := enable.isLt
    have l : enable.toNat = 0 ∨ enable.toNat = 1 := by omega
    exact l.imp (fun e => BitVec.eq_of_toNat_eq e) (fun e => BitVec.eq_of_toNat_eq e)
  rcases disabled with rfl | rfl
  · cases keyA <;> exact .inl ⟨x, s, rfl, phase⟩
  · cases trap3
    · obtain ⟨out, t, returned, ready⟩ := sign
      cases keyA <;> exact .inl ⟨out, t, returned, ready⟩
    · obtain ⟨t, taken, ready⟩ := trap rfl
      have live := haltedAt_of_off ((cycleExecReady_iff s).1 phase).1.off
      refine .inr ⟨t, ?_, ready⟩
      cases keyA <;> simp only [pacTailA, pacTailB, Bind.bind, EStateM.bind, BitVec.reduceBEq, Bool.false_eq_true,
        ↓reduceIte, undefPriority_notHalted s live, undef_notHalted s live, taken]

theorem pacEL0Key_ready (keyA : Bool) (x y : BitVec 64) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (host : hostAt s.regs = true)
    (phase : CycleExecReady s)
    (ordinary : ∀ key t, t.regs = s.regs → ∃ out final, AddPAC x y key false t = .ok out final ∧ CycleExecReady final)
    (trap : ∀ t, t.regs = s.regs → haveEL t.regs EL3 = true →
      ∃ final, TrapPACUse EL3 t = .error (.User (.Error_ExceptionTaken ())) final ∧ CycleEpilogueReady final) :
    MemoryBodyOutcome CycleExecReady (pacEL0Key keyA x y s) := by
  have actualTrap (t : State) (same : t.regs = s.regs)
      (accepted : (haveEL s.regs EL3 && (_get_SCR_EL3_Type_API (Register.SCR_EL3.get s.regs) == 0#1)) = true) :
      ∃ final, TrapPACUse EL3 t = .error (.User (.Error_ExceptionTaken ())) final ∧ CycleEpilogueReady final :=
    trap t same (same.symm ▸ (Bool.and_eq_true_iff.mp accepted).1)
  cases keyA
  case false =>
    obtain ⟨t, fields, same⟩ := pacPrefixB_run s cfg host
    let k := Sail.BitVec.extractLsb (Register.APIBKeyHi_EL1.get s.regs) 63 0 +++
      Sail.BitVec.extractLsb (Register.APIBKeyLo_EL1.get s.regs) 63 0
    let enable := _get_SCTLR_EL2_Type_EnIB (Register.SCTLR_EL2.get s.regs)
    let trap3 := haveEL s.regs EL3 && (_get_SCR_EL3_Type_API (Register.SCR_EL3.get s.regs) == 0#1)
    have step : pacEL0Key false x y s = pacTailB x y (k, enable, false, trap3) t := calc
      pacEL0Key false x y s = (pacPrefixB >>= pacTailB x y) s :=
        congrArg (fun m : SailM (BitVec 64) => m s) (pacSplitB x y)
      _ = _ := by
        change EStateM.bind pacPrefixB (pacTailB x y) s = _
        simp only [EStateM.bind, fields]
        rfl
    rw [step]
    exact pacKeyTail_ready false x y t k enable trap3 (cycleExecReady_sameRegs same phase)
      (ordinary k t same) (actualTrap t same)
  case true =>
    obtain ⟨t, fields, same⟩ := pacPrefixA_run s cfg host
    let k := Sail.BitVec.extractLsb (Register.APIAKeyHi_EL1.get s.regs) 63 0 +++
      Sail.BitVec.extractLsb (Register.APIAKeyLo_EL1.get s.regs) 63 0
    let enable := _get_SCTLR_EL2_Type_EnIA (Register.SCTLR_EL2.get s.regs)
    let trap3 := haveEL s.regs EL3 && (_get_SCR_EL3_Type_API (Register.SCR_EL3.get s.regs) == 0#1)
    have step : pacEL0Key true x y s = pacTailA x y (k, enable, false, trap3) t := calc
      pacEL0Key true x y s = (pacPrefixA >>= pacTailA x y) s :=
        congrArg (fun m : SailM (BitVec 64) => m s) (pacSplitA x y)
      _ = _ := by
        change EStateM.bind pacPrefixA (pacTailA x y) s = _
        simp only [EStateM.bind, fields]
        rfl
    rw [step]
    exact pacKeyTail_ready true x y t k enable trap3 (cycleExecReady_sameRegs same phase)
      (ordinary k t same) (actualTrap t same)

end IsaWitness.Std.UserView.Decode
end
