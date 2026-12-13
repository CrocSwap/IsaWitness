/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarNoME
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubExtend.Extend.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult.Defs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 400000

local macro "ordinary_scalar" : tactic => `(tactic|
  repeat' (first | exact ⟨_, Or.inl rfl⟩ | exact ⟨_, Or.inr rfl⟩ | split))

theorem adcs_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubCarry.Adcs.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubCarry.Adcs.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubCarry.Adcs.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubCarry.Adcs.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.AddSubCarry.Adcs.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.AddSubCarry.Adcs.decode_eq
      (Forms.AddSubCarry.exec_eq true false Forms.AddSubCarry.Adcs.operands)
    (by
      intro instruction state
      simp only [Forms.AddSubCarry.execSpec, Forms.AddSubCarry.execProg]
      ordinary_scalar) x s ready off

theorem adcs_noME_noFault {real : Type} [SailReal real] (x : Forms.AddSubCarry.Adcs.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubCarry.Adcs.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubCarry.Adcs.encode x)) s :=
  (adcs_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.AddSubCarry.Adcs.form [] s noFault)

theorem adc_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubCarry.Adc.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubCarry.Adc.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubCarry.Adc.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubCarry.Adc.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.AddSubCarry.Adc.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.AddSubCarry.Adc.decode_eq
      (Forms.AddSubCarry.exec_eq false false Forms.AddSubCarry.Adc.operands)
    (by
      intro instruction state
      simp only [Forms.AddSubCarry.execSpec, Forms.AddSubCarry.execProg]
      ordinary_scalar) x s ready off

theorem adc_noME_noFault {real : Type} [SailReal real] (x : Forms.AddSubCarry.Adc.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubCarry.Adc.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubCarry.Adc.encode x)) s :=
  (adc_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.AddSubCarry.Adc.form [] s noFault)

theorem sbc_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubCarry.Sbc.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubCarry.Sbc.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubCarry.Sbc.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubCarry.Sbc.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.AddSubCarry.Sbc.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.AddSubCarry.Sbc.decode_eq
      (Forms.AddSubCarry.exec_eq false true Forms.AddSubCarry.Sbc.operands)
    (by
      intro instruction state
      simp only [Forms.AddSubCarry.execSpec, Forms.AddSubCarry.execProg]
      ordinary_scalar) x s ready off

theorem sbc_noME_noFault {real : Type} [SailReal real] (x : Forms.AddSubCarry.Sbc.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubCarry.Sbc.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubCarry.Sbc.encode x)) s :=
  (sbc_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.AddSubCarry.Sbc.form [] s noFault)

theorem sbcs_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubCarry.Sbcs.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubCarry.Sbcs.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubCarry.Sbcs.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubCarry.Sbcs.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.AddSubCarry.Sbcs.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.AddSubCarry.Sbcs.decode_eq
      (Forms.AddSubCarry.exec_eq true true Forms.AddSubCarry.Sbcs.operands)
    (by
      intro instruction state
      simp only [Forms.AddSubCarry.execSpec, Forms.AddSubCarry.execProg]
      ordinary_scalar) x s ready off

theorem sbcs_noME_noFault {real : Type} [SailReal real] (x : Forms.AddSubCarry.Sbcs.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubCarry.Sbcs.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubCarry.Sbcs.encode x)) s :=
  (sbcs_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.AddSubCarry.Sbcs.form [] s noFault)

theorem add_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubExtend.Add.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubExtend.Add.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubExtend.Add.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubExtend.Add.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.AddSubExtend.Add.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.AddSubExtend.Add.decode_eq
      (Forms.AddSubExtend.exec_eq false false Forms.AddSubExtend.Add.operands)
    (by
      intro instruction state
      simp only [Forms.AddSubExtend.execSpec, Forms.AddSubExtend.execProg]
      ordinary_scalar) x s ready off

theorem add_noME_noFault {real : Type} [SailReal real] (x : Forms.AddSubExtend.Add.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubExtend.Add.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubExtend.Add.encode x)) s :=
  (add_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.AddSubExtend.Add.form [] s noFault)

theorem sub_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubExtend.Sub.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubExtend.Sub.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubExtend.Sub.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubExtend.Sub.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.AddSubExtend.Sub.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.AddSubExtend.Sub.decode_eq
      (Forms.AddSubExtend.exec_eq false true Forms.AddSubExtend.Sub.operands)
    (by
      intro instruction state
      simp only [Forms.AddSubExtend.execSpec, Forms.AddSubExtend.execProg]
      ordinary_scalar) x s ready off

theorem sub_noME_noFault {real : Type} [SailReal real] (x : Forms.AddSubExtend.Sub.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubExtend.Sub.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubExtend.Sub.encode x)) s :=
  (sub_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.AddSubExtend.Sub.form [] s noFault)

theorem subs_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubExtend.Subs.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubExtend.Subs.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubExtend.Subs.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubExtend.Subs.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.AddSubExtend.Subs.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.AddSubExtend.Subs.decode_eq
      (Forms.AddSubExtend.exec_eq true true Forms.AddSubExtend.Subs.operands)
    (by
      intro instruction state
      simp only [Forms.AddSubExtend.execSpec, Forms.AddSubExtend.execProg]
      ordinary_scalar) x s ready off

theorem subs_noME_noFault {real : Type} [SailReal real] (x : Forms.AddSubExtend.Subs.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubExtend.Subs.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubExtend.Subs.encode x)) s :=
  (subs_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.AddSubExtend.Subs.form [] s noFault)

theorem adr_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddressRelative.Adr.Fields)
    (s : State)
    (ready : UserReady Forms.AddressRelative.Adr.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [3940] {s with regs := Register.SEE.set Forms.AddressRelative.Adr.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.AddressRelative.Adr.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.AddressRelative.Adr.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.AddressRelative.Adr.decode_eq
      (Forms.AddressRelative.exec_eq false Forms.AddressRelative.Adr.operands)
    (by
      intro instruction state
      simp only [Forms.AddressRelative.execSpec]
      ordinary_scalar) x s ready off

theorem adr_noME_noFault {real : Type} [SailReal real] (x : Forms.AddressRelative.Adr.Fields)
    (s : State)
    (ready : UserReady Forms.AddressRelative.Adr.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.AddressRelative.Adr.encode x)) s :=
  (adr_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.AddressRelative.Adr.form [3940] s noFault)

theorem adrp_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddressRelative.Adrp.Fields)
    (s : State)
    (ready : UserReady Forms.AddressRelative.Adrp.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [3941] {s with regs := Register.SEE.set Forms.AddressRelative.Adrp.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.AddressRelative.Adrp.encode x) : SailM
            Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.AddressRelative.Adrp.encode x) : SailM Unit)
         s) :=
  scalar_a64_of_bti_program Forms.AddressRelative.Adrp.decode_eq
      (Forms.AddressRelative.exec_eq true Forms.AddressRelative.Adrp.operands)
    (by
      intro instruction state
      simp only [Forms.AddressRelative.execSpec]
      ordinary_scalar) x s ready off

theorem adrp_noME_noFault {real : Type} [SailReal real] (x : Forms.AddressRelative.Adrp.Fields)
    (s : State)
    (ready : UserReady Forms.AddressRelative.Adrp.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.AddressRelative.Adrp.encode x)) s :=
  (adrp_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.AddressRelative.Adrp.form [3941] s noFault)

theorem ccmpImm_decodeOutcomes {real : Type} [SailReal real]
    (x : Forms.Conditional.CcmpImm.Fields) (s : State)
    (ready : UserReady Forms.Conditional.CcmpImm.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Conditional.CcmpImm.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.Conditional.CcmpImm.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.Conditional.CcmpImm.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.Conditional.CcmpImm.decode_eq
      (Forms.Conditional.exec_eq (.compareImm true) Forms.Conditional.CcmpImm.operands)
    (by
      intro instruction state
      simp only [Forms.Conditional.execSpec, Forms.Conditional.execProg, BtiStep.run_bumps,
                 Forms.Conditional.branchProg, Forms.Conditional.sampleProg,
        Prog.run_setRegs, Prog.run_test]
      ordinary_scalar) x s ready off

theorem ccmpImm_noME_noFault {real : Type} [SailReal real] (x : Forms.Conditional.CcmpImm.Fields)
    (s : State)
    (ready : UserReady Forms.Conditional.CcmpImm.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.Conditional.CcmpImm.encode x)) s :=
  (ccmpImm_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.Conditional.CcmpImm.form [] s noFault)

theorem ccmpReg_decodeOutcomes {real : Type} [SailReal real]
    (x : Forms.Conditional.CcmpReg.Fields) (s : State)
    (ready : UserReady Forms.Conditional.CcmpReg.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Conditional.CcmpReg.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.Conditional.CcmpReg.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.Conditional.CcmpReg.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.Conditional.CcmpReg.decode_eq
      (Forms.Conditional.exec_eq (.compareReg true) Forms.Conditional.CcmpReg.operands)
    (by
      intro instruction state
      simp only [Forms.Conditional.execSpec, Forms.Conditional.execProg, BtiStep.run_bumps,
                 Forms.Conditional.branchProg, Forms.Conditional.sampleProg,
        Prog.run_setRegs, Prog.run_test]
      ordinary_scalar) x s ready off

theorem ccmpReg_noME_noFault {real : Type} [SailReal real] (x : Forms.Conditional.CcmpReg.Fields)
    (s : State)
    (ready : UserReady Forms.Conditional.CcmpReg.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.Conditional.CcmpReg.encode x)) s :=
  (ccmpReg_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.Conditional.CcmpReg.form [] s noFault)

theorem csel_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Conditional.Csel.Fields)
    (s : State)
    (ready : UserReady Forms.Conditional.Csel.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Conditional.Csel.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.Conditional.Csel.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.Conditional.Csel.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.Conditional.Csel.decode_eq
      (Forms.Conditional.exec_eq (.select false false) Forms.Conditional.Csel.operands)
    (by
      intro instruction state
      simp only [Forms.Conditional.execSpec, Forms.Conditional.execProg, BtiStep.run_bumps,
                 Forms.Conditional.branchProg, Forms.Conditional.sampleProg,
        Prog.run_setRegs, Prog.run_test]
      ordinary_scalar) x s ready off

theorem csel_noME_noFault {real : Type} [SailReal real] (x : Forms.Conditional.Csel.Fields)
    (s : State)
    (ready : UserReady Forms.Conditional.Csel.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.Conditional.Csel.encode x)) s :=
  (csel_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.Conditional.Csel.form [] s noFault)

theorem csinc_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Conditional.Csinc.Fields)
    (s : State)
    (ready : UserReady Forms.Conditional.Csinc.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Conditional.Csinc.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.Conditional.Csinc.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.Conditional.Csinc.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.Conditional.Csinc.decode_eq
      (Forms.Conditional.exec_eq (.select true false) Forms.Conditional.Csinc.operands)
    (by
      intro instruction state
      simp only [Forms.Conditional.execSpec, Forms.Conditional.execProg, BtiStep.run_bumps,
                 Forms.Conditional.branchProg, Forms.Conditional.sampleProg,
        Prog.run_setRegs, Prog.run_test]
      ordinary_scalar) x s ready off

theorem csinc_noME_noFault {real : Type} [SailReal real] (x : Forms.Conditional.Csinc.Fields)
    (s : State)
    (ready : UserReady Forms.Conditional.Csinc.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.Conditional.Csinc.encode x)) s :=
  (csinc_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.Conditional.Csinc.form [] s noFault)

theorem csinv_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Conditional.Csinv.Fields)
    (s : State)
    (ready : UserReady Forms.Conditional.Csinv.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Conditional.Csinv.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.Conditional.Csinv.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.Conditional.Csinv.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.Conditional.Csinv.decode_eq
      (Forms.Conditional.exec_eq (.select false true) Forms.Conditional.Csinv.operands)
    (by
      intro instruction state
      simp only [Forms.Conditional.execSpec, Forms.Conditional.execProg, BtiStep.run_bumps,
                 Forms.Conditional.branchProg, Forms.Conditional.sampleProg,
        Prog.run_setRegs, Prog.run_test]
      ordinary_scalar) x s ready off

theorem csinv_noME_noFault {real : Type} [SailReal real] (x : Forms.Conditional.Csinv.Fields)
    (s : State)
    (ready : UserReady Forms.Conditional.Csinv.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.Conditional.Csinv.encode x)) s :=
  (csinv_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.Conditional.Csinv.form [] s noFault)

theorem csneg_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Conditional.Csneg.Fields)
    (s : State)
    (ready : UserReady Forms.Conditional.Csneg.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Conditional.Csneg.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.Conditional.Csneg.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.Conditional.Csneg.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.Conditional.Csneg.decode_eq
      (Forms.Conditional.exec_eq (.select true true) Forms.Conditional.Csneg.operands)
    (by
      intro instruction state
      simp only [Forms.Conditional.execSpec, Forms.Conditional.execProg, BtiStep.run_bumps,
                 Forms.Conditional.branchProg, Forms.Conditional.sampleProg,
        Prog.run_setRegs, Prog.run_test]
      ordinary_scalar) x s ready off

theorem csneg_noME_noFault {real : Type} [SailReal real] (x : Forms.Conditional.Csneg.Fields)
    (s : State)
    (ready : UserReady Forms.Conditional.Csneg.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.Conditional.Csneg.encode x)) s :=
  (csneg_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.Conditional.Csneg.form [] s noFault)

theorem ccmnImm_decodeOutcomes {real : Type} [SailReal real]
    (x : Forms.Conditional.CcmnImm.Fields) (s : State)
    (ready : UserReady Forms.Conditional.CcmnImm.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Conditional.CcmnImm.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.Conditional.CcmnImm.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.Conditional.CcmnImm.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.Conditional.CcmnImm.decode_eq
      (Forms.Conditional.exec_eq (.compareImm false) Forms.Conditional.CcmnImm.operands)
    (by
      intro instruction state
      simp only [Forms.Conditional.execSpec, Forms.Conditional.execProg, BtiStep.run_bumps,
                 Forms.Conditional.branchProg, Forms.Conditional.sampleProg,
        Prog.run_setRegs, Prog.run_test]
      ordinary_scalar) x s ready off

theorem ccmnImm_noME_noFault {real : Type} [SailReal real] (x : Forms.Conditional.CcmnImm.Fields)
    (s : State)
    (ready : UserReady Forms.Conditional.CcmnImm.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.Conditional.CcmnImm.encode x)) s :=
  (ccmnImm_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.Conditional.CcmnImm.form [] s noFault)

theorem extr_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Extract.Extr.Fields)
    (s : State)
    (ready : UserReady Forms.Extract.Extr.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Extract.Extr.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.Extract.Extr.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.Extract.Extr.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.Extract.Extr.decode_eq
      (Forms.Extract.exec_eq Forms.Extract.Extr.operands)
    (by
      intro instruction state
      simp only [Forms.Extract.execSpec, Forms.Extract.execProg]
      ordinary_scalar) x s ready off

theorem extr_noME_noFault {real : Type} [SailReal real] (x : Forms.Extract.Extr.Fields) (s : State)
    (ready : UserReady Forms.Extract.Extr.form s) (off : Debug.Off s) (noFault : btiFault s = false)
        :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.Extract.Extr.encode x)) s :=
  (extr_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.Extract.Extr.form [] s noFault)

theorem clz_decodeOutcomes {real : Type} [SailReal real] (x : Forms.LeadingCount.Clz.Fields)
    (s : State)
    (ready : UserReady Forms.LeadingCount.Clz.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.LeadingCount.Clz.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.LeadingCount.Clz.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.LeadingCount.Clz.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.LeadingCount.Clz.decode_eq
      (Forms.LeadingCount.exec_eq false Forms.LeadingCount.Clz.operands)
    (by
      intro instruction state
      simp only [Forms.LeadingCount.execSpec]
      ordinary_scalar) x s ready off

theorem clz_noME_noFault {real : Type} [SailReal real] (x : Forms.LeadingCount.Clz.Fields)
    (s : State)
    (ready : UserReady Forms.LeadingCount.Clz.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.LeadingCount.Clz.encode x)) s :=
  (clz_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.LeadingCount.Clz.form [] s noFault)

theorem msub_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Multiply.Msub.Fields)
    (s : State)
    (ready : UserReady Forms.Multiply.Msub.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Multiply.Msub.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Msub.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Msub.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.Multiply.Msub.decode_eq
      (Forms.Multiply.exec_eq Forms.Multiply.Msub.op Forms.Multiply.Msub.operands)
    (by
      intro instruction state
      simp only [Forms.Multiply.execSpec, Forms.Multiply.execProg]
      ordinary_scalar) x s ready off

theorem msub_noME_noFault {real : Type} [SailReal real] (x : Forms.Multiply.Msub.Fields) (s : State)
    (ready : UserReady Forms.Multiply.Msub.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Msub.encode x)) s :=
  (msub_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.Multiply.Msub.form [] s noFault)

theorem smulh_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Multiply.Smulh.Fields)
    (s : State)
    (ready : UserReady Forms.Multiply.Smulh.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Multiply.Smulh.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Smulh.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Smulh.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.Multiply.Smulh.decode_eq
      (Forms.Multiply.exec_eq Forms.Multiply.Smulh.op Forms.Multiply.Smulh.operands)
    (by
      intro instruction state
      simp only [Forms.Multiply.execSpec, Forms.Multiply.execProg]
      ordinary_scalar) x s ready off

theorem smulh_noME_noFault {real : Type} [SailReal real] (x : Forms.Multiply.Smulh.Fields)
    (s : State)
    (ready : UserReady Forms.Multiply.Smulh.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Smulh.encode x)) s :=
  (smulh_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.Multiply.Smulh.form [] s noFault)

theorem umulh_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Multiply.Umulh.Fields)
    (s : State)
    (ready : UserReady Forms.Multiply.Umulh.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Multiply.Umulh.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Umulh.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Umulh.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.Multiply.Umulh.decode_eq
      (Forms.Multiply.exec_eq Forms.Multiply.Umulh.op Forms.Multiply.Umulh.operands)
    (by
      intro instruction state
      simp only [Forms.Multiply.execSpec, Forms.Multiply.execProg]
      ordinary_scalar) x s ready off

theorem umulh_noME_noFault {real : Type} [SailReal real] (x : Forms.Multiply.Umulh.Fields)
    (s : State)
    (ready : UserReady Forms.Multiply.Umulh.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Umulh.encode x)) s :=
  (umulh_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.Multiply.Umulh.form [] s noFault)

theorem smaddl_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Multiply.Smaddl.Fields)
    (s : State)
    (ready : UserReady Forms.Multiply.Smaddl.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Multiply.Smaddl.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Smaddl.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Smaddl.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.Multiply.Smaddl.decode_eq
      (Forms.Multiply.exec_eq Forms.Multiply.Smaddl.op Forms.Multiply.Smaddl.operands)
    (by
      intro instruction state
      simp only [Forms.Multiply.execSpec, Forms.Multiply.execProg]
      ordinary_scalar) x s ready off

theorem smaddl_noME_noFault {real : Type} [SailReal real] (x : Forms.Multiply.Smaddl.Fields)
    (s : State)
    (ready : UserReady Forms.Multiply.Smaddl.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Smaddl.encode x)) s :=
  (smaddl_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.Multiply.Smaddl.form [] s noFault)

theorem umsubl_decodeOutcomes {real : Type} [SailReal real]
    (x : Forms.MultiplySubLong.Umsubl.Fields) (s : State)
    (ready : UserReady Forms.MultiplySubLong.Umsubl.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.MultiplySubLong.Umsubl.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.MultiplySubLong.Umsubl.encode x) : SailM
            Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.MultiplySubLong.Umsubl.encode x) : SailM Unit)
         s) :=
  scalar_a64_of_bti_program Forms.MultiplySubLong.Umsubl.decode_eq
      (Forms.MultiplySubLong.exec_eq true Forms.MultiplySubLong.Umsubl.operands)
    (by
      intro instruction state
      simp only [Forms.MultiplySubLong.execSpec]
      ordinary_scalar) x s ready off

theorem umsubl_noME_noFault {real : Type} [SailReal real]
    (x : Forms.MultiplySubLong.Umsubl.Fields) (s : State)
    (ready : UserReady Forms.MultiplySubLong.Umsubl.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.MultiplySubLong.Umsubl.encode x)) s :=
  (umsubl_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.MultiplySubLong.Umsubl.form [] s noFault)

theorem lslv_decodeOutcomes {real : Type} [SailReal real] (x : Forms.VariableShift.Lslv.Fields)
    (s : State)
    (ready : UserReady Forms.VariableShift.Lslv.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.VariableShift.Lslv.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.VariableShift.Lslv.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.VariableShift.Lslv.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.VariableShift.Lslv.decode_eq
      (Forms.VariableShift.exec_eq .ShiftType_LSL Forms.VariableShift.Lslv.operands)
    (by
      intro instruction state
      simp only [Forms.VariableShift.execSpec]
      ordinary_scalar) x s ready off

theorem lslv_noME_noFault {real : Type} [SailReal real] (x : Forms.VariableShift.Lslv.Fields)
    (s : State)
    (ready : UserReady Forms.VariableShift.Lslv.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.VariableShift.Lslv.encode x)) s :=
  (lslv_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.VariableShift.Lslv.form [] s noFault)

theorem lsrv_decodeOutcomes {real : Type} [SailReal real] (x : Forms.VariableShift.Lsrv.Fields)
    (s : State)
    (ready : UserReady Forms.VariableShift.Lsrv.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.VariableShift.Lsrv.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.VariableShift.Lsrv.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.VariableShift.Lsrv.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.VariableShift.Lsrv.decode_eq
      (Forms.VariableShift.exec_eq .ShiftType_LSR Forms.VariableShift.Lsrv.operands)
    (by
      intro instruction state
      simp only [Forms.VariableShift.execSpec]
      ordinary_scalar) x s ready off

theorem lsrv_noME_noFault {real : Type} [SailReal real] (x : Forms.VariableShift.Lsrv.Fields)
    (s : State)
    (ready : UserReady Forms.VariableShift.Lsrv.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.VariableShift.Lsrv.encode x)) s :=
  (lsrv_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.VariableShift.Lsrv.form [] s noFault)

theorem asrv_decodeOutcomes {real : Type} [SailReal real] (x : Forms.VariableShift.Asrv.Fields)
    (s : State)
    (ready : UserReady Forms.VariableShift.Asrv.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.VariableShift.Asrv.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.VariableShift.Asrv.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.VariableShift.Asrv.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.VariableShift.Asrv.decode_eq
      (Forms.VariableShift.exec_eq .ShiftType_ASR Forms.VariableShift.Asrv.operands)
    (by
      intro instruction state
      simp only [Forms.VariableShift.execSpec]
      ordinary_scalar) x s ready off

theorem asrv_noME_noFault {real : Type} [SailReal real] (x : Forms.VariableShift.Asrv.Fields)
    (s : State)
    (ready : UserReady Forms.VariableShift.Asrv.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.VariableShift.Asrv.encode x)) s :=
  (asrv_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.VariableShift.Asrv.form [] s noFault)

theorem rorv_decodeOutcomes {real : Type} [SailReal real] (x : Forms.VariableShift.Rorv.Fields)
    (s : State)
    (ready : UserReady Forms.VariableShift.Rorv.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.VariableShift.Rorv.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.VariableShift.Rorv.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.VariableShift.Rorv.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.VariableShift.Rorv.decode_eq
      (Forms.VariableShift.exec_eq .ShiftType_ROR Forms.VariableShift.Rorv.operands)
    (by
      intro instruction state
      simp only [Forms.VariableShift.execSpec]
      ordinary_scalar) x s ready off

theorem rorv_noME_noFault {real : Type} [SailReal real] (x : Forms.VariableShift.Rorv.Fields)
    (s : State)
    (ready : UserReady Forms.VariableShift.Rorv.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.VariableShift.Rorv.encode x)) s :=
  (rorv_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.VariableShift.Rorv.form [] s noFault)

end IsaWitness.Std.UserView.Decode
end
