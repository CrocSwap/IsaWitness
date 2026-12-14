/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedGeneratorExt

variable [IsaWitness.ModelIface.Step.StepFacts]
set_option linter.unusedSectionVars false
noncomputable section
public section
open Lean Elab Command
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode.SystemEl0Undefined

theorem haltedBind {β : Type} (rest : Bool → SailM β) (s : State) :
    (Halted () >>= rest) s =
      rest (!((_get_EDSCR_Type_STATUS (edscrB s.regs) == 0b000001#6) ||
              (_get_EDSCR_Type_STATUS (edscrB s.regs) == 0b000010#6))) s := by
  unfold Halted
  simp only [bind_assoc_at, pure_bind_at, ite_bind_at, Regime.bind_okS (edscr_read_run s)]
  cases (_get_EDSCR_Type_STATUS (edscrB s.regs) == 0b000001#6) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.false_or]

theorem haveAArch32ELBind {β : Type} (e : BitVec 2) (rest : Bool → SailM β) (s : State) :
    (HaveAArch32EL e >>= rest) s = rest (haveAArch32EL s.regs e) s :=
  Regime.bind_okS (Regime.haveAArch32EL_run e s)

theorem mpam3ReadBind {β : Type} (rest : BitVec 64 → SailM β) (s : State) :
    (MPAM3_EL3_read () >>= rest) s =
      rest (BitVec.update (Register._MPAM3_EL3.get s.regs) 63
        (Bit (BitVec.slice (Register.MPAM2_EL2.get s.regs) 63 1))) s := by
  unfold MPAM3_EL3_read
  simp only [bind, EStateM.bind, PreSail.readReg, get, getThe,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure]

theorem mpam1ReadBind {β : Type} (rest : BitVec 64 → SailM β) (s : State) :
    (MPAM1_EL1_read () >>= rest) s =
      rest (BitVec.update (Register._MPAM1_EL1.get s.regs) 63
        (Bit (BitVec.slice (if haveEL s.regs EL3 then
          BitVec.update (Register._MPAM3_EL3.get s.regs) 63
            (Bit (BitVec.slice (Register.MPAM2_EL2.get s.regs) 63 1))
          else Register.MPAM2_EL2.get s.regs) 63 1))) s := by
  have readBind {α γ : Type} (reg : RegisterRef Regs α) (k : α → SailM γ) :
      (readReg reg >>= k) s = k (reg.get s.regs) s := rfl
  unfold MPAM1_EL1_read
  simp only [bind_assoc_at, pure_bind_at, ite_bind_at, readBind,
    Regime.bind_okS (Regime.haveEL_run EL3 s), mpam3ReadBind]
  cases haveEL s.regs EL3 <;>
    simp only [Bool.false_eq_true, Bool.false_eq_true, ↓reduceIte]

theorem sder32ReadBind {β : Type} (rest : BitVec 64 → SailM β) (s : State) :
    (SDER32_EL3_read () >>= rest) s =
      rest (Sail.BitVec.updateSubrange (Register._SDER32_EL3.get s.regs) 63 0
        (BitVec.slice (Register.SDER32_EL2.get s.regs) 0 64)) s := by
  unfold SDER32_EL3_read
  simp only [bind, EStateM.bind, PreSail.readReg, get, getThe,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure]

theorem spmaccessrEl3Bind {β : Type} (rest : BitVec 2 → SailM β) (s : State) :
    (__get_selected_SPMACCESSR_EL3_field () >>= rest) s =
      rest (BitVec.slice (Register.SPMACCESSR_EL3.get s.regs)
        (Sail.Int.toNatChecked
          ((BitVec.toNat (_get_SPMSELR_EL0_Type_SYSPMUSEL (Register.SPMSELR_EL0.get s.regs))) *i 2))
        2) s := by
  unfold __get_selected_SPMACCESSR_EL3_field
  simp only [bind, EStateM.bind, PreSail.readReg, get, getThe,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure]

theorem spmaccessrEl2Bind {β : Type} (rest : BitVec 2 → SailM β) (s : State) :
    (__get_selected_SPMACCESSR_EL2_field () >>= rest) s =
      rest (BitVec.slice (Register.SPMACCESSR_EL2.get s.regs)
        (Sail.Int.toNatChecked
          ((BitVec.toNat (_get_SPMSELR_EL0_Type_SYSPMUSEL (Register.SPMSELR_EL0.get s.regs))) *i 2))
        2) s := by
  unfold __get_selected_SPMACCESSR_EL2_field
  simp only [bind, EStateM.bind, PreSail.readReg, get, getThe,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure]

theorem isHighestELBind {β : Type} (e : BitVec 2) (rest : Bool → SailM β) (s : State) :
    (IsHighestEL e >>= rest) s =
      rest ((if haveEL s.regs EL3 then EL3
        else if haveEL s.regs EL2 then EL2 else EL1) == e) s := by
  unfold IsHighestEL HighestEL
  simp only [bind_assoc_at, pure_bind_at, ite_bind_at,
    Regime.bind_okS (Regime.haveEL_run EL3 s), Regime.bind_okS (Regime.haveEL_run EL2 s)]
  cases haveEL s.regs EL3 <;> cases haveEL s.regs EL2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte]

theorem highestEL_ne_el0 (b c : Bool) :
    ((if b then EL3 else if c then EL2 else EL1) == 0#2) = false := by
  cases b <;> cases c <;> rfl

/-- Extended direct EL0-Undefined checker handling Halted/MPAM/SPMACCESSR/HighestEL. -/
elab "#system_el0_undefined_ext2 " handler:ident : command => do
  let name := mkIdent (.mkSimple (handler.getId.getString! ++ "_el0"))
  elabCommand (← `(command|
    set_option maxHeartbeats 250000 in
    theorem $name (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
        (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (s : State)
        (atEl0 : s.regs.PSTATE.EL = 0#2) :
        $handler el op0 op1 crn op2 crm t s =
          .error (.User (.Error_Undefined ())) s := by
      have readBind {α β : Type} (reg : RegisterRef Regs α) (rest : α → SailM β) :
          (readReg reg >>= rest) s = rest (reg.get s.regs) s := rfl
      have featureBind {β : Type} (feature : Feature) (rest : Bool → SailM β) :
          (IsFeatureImplemented feature >>= rest) s = rest (featureAt s.regs feature) s :=
        Regime.bind_okS (feature_run feature s)
      have haveElBind {β : Type} (e : BitVec 2) (rest : Bool → SailM β) :
          (HaveEL e >>= rest) s = rest (haveEL s.regs e) s :=
        Regime.bind_okS (Regime.haveEL_run e s)
      unfold $handler
      simp only [bind_assoc_at, pure_bind_at, ite_bind_at, readBind, featureBind, haveElBind,
        haltedBind, haveAArch32ELBind, mpam3ReadBind, mpam1ReadBind,
        sder32ReadBind, spmaccessrEl3Bind, spmaccessrEl2Bind, isHighestELBind, highestEL_ne_el0,
        ite_self, Regime.bind_okS (edscr_read_run s), Std.pstate_get, atEl0,
        show ((0#2 : BitVec 2) == EL0) = true from rfl, ↓reduceIte] <;> rfl))

end IsaWitness.Std.UserView.Decode.SystemEl0Undefined
end
