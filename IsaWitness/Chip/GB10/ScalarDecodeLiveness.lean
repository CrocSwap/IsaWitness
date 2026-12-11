/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.BtiLiveness
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarNoME
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarIntegerNoME
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarBitwiseNoME
public import IsaWitness.Std.UserView.Decode.Forms.Internal.GuardedScalarNoME
public import IsaWitness.Std.UserView.Decode.Forms.Internal.BranchNoME
public import IsaWitness.Std.UserView.Decode.Forms.Internal.UdfNoME

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.Branch
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 25000

theorem gb10_addImm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubImm.Fields) (s : State)
    (ready : UserReady Forms.AddSubImm.Add.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.AddSubImm.Add.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := addImm_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [3924] s ready off encoding matched), checked.2⟩

theorem gb10_addsImm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubImm.Fields) (s : State)
    (ready : UserReady Forms.AddSubImm.Adds.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.AddSubImm.Adds.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := addsImm_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [3925] s ready off encoding matched), checked.2⟩

theorem gb10_subImm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubImm.Fields) (s : State)
    (ready : UserReady Forms.AddSubImm.Sub.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.AddSubImm.Sub.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := subImm_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [3926] s ready off encoding matched), checked.2⟩

theorem gb10_subsImm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubImm.Fields) (s : State)
    (ready : UserReady Forms.AddSubImm.Subs.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.AddSubImm.Subs.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := subsImm_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [3927] s ready off encoding matched), checked.2⟩

theorem gb10_addShift_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubShift.Fields) (s : State)
    (ready : UserReady Forms.AddSubShift.Add.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.AddSubShift.Add.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := addShift_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_addsShift_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubShift.Fields) (s : State)
    (ready : UserReady Forms.AddSubShift.Adds.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.AddSubShift.Adds.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := addsShift_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_subShift_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubShift.Fields) (s : State)
    (ready : UserReady Forms.AddSubShift.Sub.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.AddSubShift.Sub.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := subShift_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_subsShift_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubShift.Fields) (s : State)
    (ready : UserReady Forms.AddSubShift.Subs.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.AddSubShift.Subs.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := subsShift_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_movk_decodeOutcomes {real : Type} [SailReal real] (x : Forms.MoveWide.Fields) (s : State)
    (ready : UserReady Forms.MoveWide.Movk.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.MoveWide.Movk.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := movk_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [4659] s ready off encoding matched), checked.2⟩

theorem gb10_movz_decodeOutcomes {real : Type} [SailReal real] (x : Forms.MoveWide.Fields) (s : State)
    (ready : UserReady Forms.MoveWide.Movz.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.MoveWide.Movz.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := movz_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [4661] s ready off encoding matched), checked.2⟩

theorem gb10_andShift_decodeOutcomes {real : Type} [SailReal real] (x : Forms.LogicalShift.And.Fields) (s : State)
    (ready : UserReady Forms.LogicalShift.And.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.And.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := andShift_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [3958, 3959] s ready off encoding matched), checked.2⟩

theorem gb10_orrShift_decodeOutcomes {real : Type} [SailReal real] (x : Forms.LogicalShift.Orr.Fields) (s : State)
    (ready : UserReady Forms.LogicalShift.Orr.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Orr.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := orrShift_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [3972, 3973] s ready off encoding matched), checked.2⟩

theorem gb10_madd_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Multiply.Madd.Fields) (s : State)
    (ready : UserReady Forms.Multiply.Madd.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Madd.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := madd_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_umaddl_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Multiply.Umaddl.Fields) (s : State)
    (ready : UserReady Forms.Multiply.Umaddl.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Umaddl.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := umaddl_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_adcs_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubCarry.Adcs.Fields) (s : State)
    (ready : UserReady Forms.AddSubCarry.Adcs.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.AddSubCarry.Adcs.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := adcs_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_adc_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubCarry.Adc.Fields) (s : State)
    (ready : UserReady Forms.AddSubCarry.Adc.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.AddSubCarry.Adc.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := adc_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_sbc_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubCarry.Sbc.Fields) (s : State)
    (ready : UserReady Forms.AddSubCarry.Sbc.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.AddSubCarry.Sbc.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := sbc_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_sbcs_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubCarry.Sbcs.Fields) (s : State)
    (ready : UserReady Forms.AddSubCarry.Sbcs.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.AddSubCarry.Sbcs.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := sbcs_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_add_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubExtend.Add.Fields) (s : State)
    (ready : UserReady Forms.AddSubExtend.Add.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.AddSubExtend.Add.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := add_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_sub_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubExtend.Sub.Fields) (s : State)
    (ready : UserReady Forms.AddSubExtend.Sub.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.AddSubExtend.Sub.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := sub_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_subs_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubExtend.Subs.Fields) (s : State)
    (ready : UserReady Forms.AddSubExtend.Subs.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.AddSubExtend.Subs.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := subs_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_adr_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddressRelative.Adr.Fields) (s : State)
    (ready : UserReady Forms.AddressRelative.Adr.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.AddressRelative.Adr.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := adr_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [3940] s ready off encoding matched), checked.2⟩

theorem gb10_adrp_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddressRelative.Adrp.Fields) (s : State)
    (ready : UserReady Forms.AddressRelative.Adrp.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.AddressRelative.Adrp.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := adrp_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [3941] s ready off encoding matched), checked.2⟩

theorem gb10_ccmpImm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Conditional.CcmpImm.Fields) (s : State)
    (ready : UserReady Forms.Conditional.CcmpImm.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Conditional.CcmpImm.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := ccmpImm_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_ccmpReg_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Conditional.CcmpReg.Fields) (s : State)
    (ready : UserReady Forms.Conditional.CcmpReg.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Conditional.CcmpReg.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := ccmpReg_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_csel_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Conditional.Csel.Fields) (s : State)
    (ready : UserReady Forms.Conditional.Csel.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Conditional.Csel.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := csel_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_csinc_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Conditional.Csinc.Fields) (s : State)
    (ready : UserReady Forms.Conditional.Csinc.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Conditional.Csinc.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := csinc_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_csinv_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Conditional.Csinv.Fields) (s : State)
    (ready : UserReady Forms.Conditional.Csinv.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Conditional.Csinv.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := csinv_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_csneg_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Conditional.Csneg.Fields) (s : State)
    (ready : UserReady Forms.Conditional.Csneg.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Conditional.Csneg.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := csneg_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_ccmnImm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Conditional.CcmnImm.Fields) (s : State)
    (ready : UserReady Forms.Conditional.CcmnImm.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Conditional.CcmnImm.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := ccmnImm_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_extr_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Extract.Extr.Fields) (s : State)
    (ready : UserReady Forms.Extract.Extr.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Extract.Extr.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := extr_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_clz_decodeOutcomes {real : Type} [SailReal real] (x : Forms.LeadingCount.Clz.Fields) (s : State)
    (ready : UserReady Forms.LeadingCount.Clz.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.LeadingCount.Clz.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := clz_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_msub_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Multiply.Msub.Fields) (s : State)
    (ready : UserReady Forms.Multiply.Msub.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Msub.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := msub_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_smulh_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Multiply.Smulh.Fields) (s : State)
    (ready : UserReady Forms.Multiply.Smulh.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Smulh.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := smulh_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_umulh_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Multiply.Umulh.Fields) (s : State)
    (ready : UserReady Forms.Multiply.Umulh.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Umulh.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := umulh_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_smaddl_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Multiply.Smaddl.Fields) (s : State)
    (ready : UserReady Forms.Multiply.Smaddl.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Smaddl.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := smaddl_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_umsubl_decodeOutcomes {real : Type} [SailReal real] (x : Forms.MultiplySubLong.Umsubl.Fields) (s : State)
    (ready : UserReady Forms.MultiplySubLong.Umsubl.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.MultiplySubLong.Umsubl.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := umsubl_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_lslv_decodeOutcomes {real : Type} [SailReal real] (x : Forms.VariableShift.Lslv.Fields) (s : State)
    (ready : UserReady Forms.VariableShift.Lslv.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.VariableShift.Lslv.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := lslv_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_lsrv_decodeOutcomes {real : Type} [SailReal real] (x : Forms.VariableShift.Lsrv.Fields) (s : State)
    (ready : UserReady Forms.VariableShift.Lsrv.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.VariableShift.Lsrv.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := lsrv_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_asrv_decodeOutcomes {real : Type} [SailReal real] (x : Forms.VariableShift.Asrv.Fields) (s : State)
    (ready : UserReady Forms.VariableShift.Asrv.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.VariableShift.Asrv.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := asrv_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_rorv_decodeOutcomes {real : Type} [SailReal real] (x : Forms.VariableShift.Rorv.Fields) (s : State)
    (ready : UserReady Forms.VariableShift.Rorv.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.VariableShift.Rorv.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := rorv_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_andsShift_decodeOutcomes {real : Type} [SailReal real] (x : Forms.LogicalShift.Ands.Fields) (s : State)
    (ready : UserReady Forms.LogicalShift.Ands.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Ands.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := andsShift_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [3960, 3961] s ready off encoding matched), checked.2⟩

theorem gb10_bicShift_decodeOutcomes {real : Type} [SailReal real] (x : Forms.LogicalShift.Bic.Fields) (s : State)
    (ready : UserReady Forms.LogicalShift.Bic.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Bic.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := bicShift_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [3962, 3963] s ready off encoding matched), checked.2⟩

theorem gb10_bicsShift_decodeOutcomes {real : Type} [SailReal real] (x : Forms.LogicalShift.Bics.Fields) (s : State)
    (ready : UserReady Forms.LogicalShift.Bics.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Bics.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := bicsShift_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [3964, 3965] s ready off encoding matched), checked.2⟩

theorem gb10_eonShift_decodeOutcomes {real : Type} [SailReal real] (x : Forms.LogicalShift.Eon.Fields) (s : State)
    (ready : UserReady Forms.LogicalShift.Eon.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Eon.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := eonShift_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [3966, 3967] s ready off encoding matched), checked.2⟩

theorem gb10_eorShift_decodeOutcomes {real : Type} [SailReal real] (x : Forms.LogicalShift.Eor.Fields) (s : State)
    (ready : UserReady Forms.LogicalShift.Eor.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Eor.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := eorShift_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [3968, 3969] s ready off encoding matched), checked.2⟩

theorem gb10_ornShift_decodeOutcomes {real : Type} [SailReal real] (x : Forms.LogicalShift.Orn.Fields) (s : State)
    (ready : UserReady Forms.LogicalShift.Orn.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Orn.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := ornShift_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [3970, 3971] s ready off encoding matched), checked.2⟩

theorem gb10_movn_decodeOutcomes {real : Type} [SailReal real] (x : Forms.MoveWide.Fields) (s : State)
    (ready : UserReady Forms.MoveWide.Movn.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.MoveWide.Movn.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := movn_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [4660] s ready off encoding matched), checked.2⟩

theorem gb10_andsImm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields) (s : State)
    (ready : UserReady Forms.LogicalImm.Ands.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.LogicalImm.Ands.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := andsImm_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [3947, 3948, 3949] s ready off encoding matched), checked.2⟩

theorem gb10_eorImm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields) (s : State)
    (ready : UserReady Forms.LogicalImm.Eor.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.LogicalImm.Eor.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := eorImm_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [3950, 3951, 3952] s ready off encoding matched), checked.2⟩

theorem gb10_orrImm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields) (s : State)
    (ready : UserReady Forms.LogicalImm.Orr.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.LogicalImm.Orr.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := orrImm_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [3953, 3954, 3955] s ready off encoding matched), checked.2⟩

theorem gb10_sbfm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields) (s : State)
    (ready : UserReady Forms.Bitfield.Sbfm.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Bitfield.Sbfm.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := sbfm_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [3981, 3982, 3983, 3984] s ready off encoding matched), checked.2⟩

theorem gb10_rbit_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Reversal.Rbit.Fields) (s : State)
    (ready : UserReady Forms.Reversal.Rbit.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Reversal.Rbit.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := rbit_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_rev_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Reversal.Rev.Fields) (s : State)
    (ready : UserReady Forms.Reversal.Rev.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Reversal.Rev.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := rev_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_rev16_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Reversal.Rev16.Fields) (s : State)
    (ready : UserReady Forms.Reversal.Rev16.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Reversal.Rev16.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := rev16_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_sdiv_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Divide.Sdiv.Fields) (s : State)
    (ready : UserReady Forms.Divide.Sdiv.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Divide.Sdiv.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := sdiv_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_udiv_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Divide.Udiv.Fields) (s : State)
    (ready : UserReady Forms.Divide.Udiv.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Divide.Udiv.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := udiv_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_andImm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields) (s : State)
    (ready : UserReady Forms.LogicalImm.And.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.LogicalImm.And.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := andImm_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [3944, 3945, 3946] s ready off encoding matched), checked.2⟩

theorem gb10_bfm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields) (s : State)
    (ready : UserReady Forms.Bitfield.Bfm.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Bitfield.Bfm.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := bfm_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [3977, 3978, 3979, 3980] s ready off encoding matched), checked.2⟩

theorem gb10_ubfm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields) (s : State)
    (ready : UserReady Forms.Bitfield.Ubfm.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Bitfield.Ubfm.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := ubfm_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [3985, 3986, 3987, 3988] s ready off encoding matched), checked.2⟩

theorem gb10_cbnz_decodeOutcomes {real : Type} [SailReal real] (x : CBNZ.Fields) (s : State)
    (ready : UserReady CBNZ.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (CBNZ.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := cbnz_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_tbz_decodeOutcomes {real : Type} [SailReal real] (x : TBZ.Fields) (s : State)
    (ready : UserReady TBZ.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (TBZ.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := tbz_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_tbnz_decodeOutcomes {real : Type} [SailReal real] (x : TBNZ.Fields) (s : State)
    (ready : UserReady TBNZ.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (TBNZ.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := tbnz_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

theorem gb10_br_decodeOutcomes {real : Type} [SailReal real] (x : BR.Fields) (s : State)
    (ready : UserReady BR.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (BR.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := br_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [4007] s ready off encoding matched), checked.2⟩

theorem gb10_blr_decodeOutcomes {real : Type} [SailReal real] (x : BLR.Fields) (s : State)
    (ready : UserReady BLR.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (BLR.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := blr_decodeOutcomes (real := real) x s ready off (featureAt_of_commonFeature (matchesChip_of_full matched) (f := .FEAT_GCS) (by decide))
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [4005] s ready off encoding matched), checked.2⟩

theorem gb10_udf_decodeOutcomes {real : Type} [SailReal real] (x : Forms.System.Udf.Fields) (s : State)
    (ready : UserReady Forms.System.Udf.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Forms.System.Udf.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := udf_decodeOutcomes (real := real) x s ready off
  exact ⟨checked.1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched), checked.2⟩

end IsaWitness.Chip.GB10
end
