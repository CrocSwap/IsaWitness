/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Pstate
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Other1
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Other2
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Other3

@[expose] public noncomputable section

/-! # Location algebra: laws of `Loc.copy` (C4 split: copy_comm) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std
set_option autoImplicit false
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Copies of non-overlapping locations commute. -/
theorem copy_comm (l l' : Loc) (h : overlap l l' = false) (a b r : Regs) :
    l.copy a (l'.copy b r) = l'.copy b (l.copy a r) := by
  cases l with
  | field f =>
    cases l' with
    | field f' => exact copy_field_comm _ _ h a b r
    | _ => cases f <;> rfl
  | pstate f =>
    cases l' with
    | field f' => cases f' <;> rfl
    | pstate f' => exact copy_pstate_comm _ _ h a b r
    | nzcv => cases f <;> rfl
    | _ => rfl
  | nzcv =>
    cases l' with
    | field f' => cases f' <;> rfl
    | pstate f' => cases f' <;> rfl
    | nzcv => simp [overlap] at h
    | _ => rfl
  | gpr i => exact copy_comm_gpr i l' h a b r
  | z i => exact copy_comm_z i l' h a b r
  | vlow i => exact copy_comm_vlow i l' h a b r
  | p i => exact copy_comm_p i l' h a b r
  | bBitVec_32 k => exact copy_comm_bBitVec_32 k l' h a b r
  | bVector_BitVec_32_16 k => exact copy_comm_bVector_BitVec_32_16 k l' h a b r
  | bVector_BitVec_32_4 k => exact copy_comm_bVector_BitVec_32_4 k l' h a b r
  | bVector_BitVec_64_32 k => exact copy_comm_bVector_BitVec_64_32 k l' h a b r
  | bBitVec_64 k => exact copy_comm_bBitVec_64 k l' h a b r
  | bVector_BitVec_64_16 k => exact copy_comm_bVector_BitVec_64_16 k l' h a b r
  | bVector_BitVec_64_4 k => exact copy_comm_bVector_BitVec_64_4 k l' h a b r
  | bVector_BitVec_32_31 k => exact copy_comm_bVector_BitVec_32_31 k l' h a b r
  | bBool k => exact copy_comm_bBool k l' h a b r
  | bInt k => exact copy_comm_bInt k l' h a b r
  | bBitVec_1 k => exact copy_comm_bBitVec_1 k l' h a b r
  | bBitVec_56 k => exact copy_comm_bBitVec_56 k l' h a b r
  | bBitVec_16 k => exact copy_comm_bBitVec_16 k l' h a b r
  | bBitVec_4 k => exact copy_comm_bBitVec_4 k l' h a b r
  | bBitVec_128 k => exact copy_comm_bBitVec_128 k l' h a b r
  | bVector_Bool_32 k => exact copy_comm_bVector_Bool_32 k l' h a b r
  | bVector_BitVec_64_64 k => exact copy_comm_bVector_BitVec_64_64 k l' h a b r
  | bOption_InterruptID k => exact copy_comm_bOption_InterruptID k l' h a b r
  | bBitVec_8 k => exact copy_comm_bBitVec_8 k l' h a b r
  | bBitVec_2 k => exact copy_comm_bBitVec_2 k l' h a b r
  | bVector_BitVec_64_7 k => exact copy_comm_bVector_BitVec_64_7 k l' h a b r
  | bSignal k => exact copy_comm_bSignal k l' h a b r

end IsaWitness.Std.UserView.LocAlg
