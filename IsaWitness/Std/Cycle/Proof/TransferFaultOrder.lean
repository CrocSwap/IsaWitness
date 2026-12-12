/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.CryptoExit
public import IsaWitness.Std.Forms.VectorTransfer.Bundle
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.VectorResult
import all IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.Forms.VectorTransfer.MoveProgram.Defs

/-! # TransferFaultOrder: the 9 vector transfer forms are `StaticFaultForm` and `AccessExit`

`DUP` (general, scalar, vector), `INS` (general, vector), `UMOV`, `SMOV`, `TBL`, `TBX`: an optional
UNDEFINED selector check, the access guards, then one vector or general register write. -/

open Sail ArmFull IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem FaultOrder.gpr (sites : List Nat) (d : BitVec 5) (v : Regs → BitVec 64) :
    FaultOrder (GprResult.prog sites d v) :=
  FaultOrder.closed.bumps _ FaultOrder.write

theorem FaultOrder.moveProg (lane : Nat) (d : BitVec 5) (v : Regs → BitVec 64) :
    FaultOrder (Forms.VectorTransfer.moveProg lane d v) := by
  unfold Forms.VectorTransfer.moveProg
  exact FaultOrder.guarded (FaultOrder.fpen (FaultOrder.gpr _ _ _)) (FaultOrder.adv (FaultOrder.gpr _ _ _))

theorem AccessExit.moveProg {W : Footprint} {x : State} (lane : Nat) (d : BitVec 5) (v : Regs → BitVec 64) :
    AccessExit W x (Forms.VectorTransfer.moveProg lane d v) := by
  unfold Forms.VectorTransfer.moveProg
  exact AccessExit.ite (AccessExit.checkFpen (AccessExit.of_fpStop (FpStop.gpr _ _ _)))
    (AccessExit.checkAdvSimd (AccessExit.of_fpStop (FpStop.gpr _ _ _)))

local macro "transfer_fault" : tactic => `(tactic|
  (refine ⟨by decide +kernel, FaultOrder.cases _ _ _ (fun a => ?_)⟩
   first
    | exact FaultOrder.vector _ _ _
    | exact FaultOrder.guarded (FaultOrder.vector _ _ _) FaultOrder.fail
    | exact FaultOrder.guarded (FaultOrder.moveProg _ _ _) FaultOrder.fail))

local macro "transfer_access" : tactic => `(tactic|
  (intro W x hs hd
   refine AccessExit.btiCases _ _ _ hd hs (fun a => ?_)
   first
    | exact AccessExit.vectorResult _ _ _
    | exact AccessExit.ite (AccessExit.vectorResult _ _ _) AccessExit.undefined
    | exact AccessExit.ite (AccessExit.moveProg _ _ _) AccessExit.undefined))

private theorem faultTransfer0 : StaticFaultForm Forms.VectorTransfer.DupGeneral.witness := by
  transfer_fault

private theorem accessTransfer0 : AccessForm Forms.VectorTransfer.DupGeneral.witness := by
  transfer_access

private theorem faultTransfer1 : StaticFaultForm Forms.VectorTransfer.InsVector.witness := by
  transfer_fault

private theorem accessTransfer1 : AccessForm Forms.VectorTransfer.InsVector.witness := by
  transfer_access

private theorem faultTransfer2 : StaticFaultForm Forms.VectorTransfer.DupScalar.witness := by
  transfer_fault

private theorem accessTransfer2 : AccessForm Forms.VectorTransfer.DupScalar.witness := by
  transfer_access

private theorem faultTransfer3 : StaticFaultForm Forms.VectorTransfer.Umov.witness := by
  transfer_fault

private theorem accessTransfer3 : AccessForm Forms.VectorTransfer.Umov.witness := by
  transfer_access

private theorem faultTransfer4 : StaticFaultForm Forms.VectorTransfer.InsGeneral.witness := by
  transfer_fault

private theorem accessTransfer4 : AccessForm Forms.VectorTransfer.InsGeneral.witness := by
  transfer_access

private theorem faultTransfer5 : StaticFaultForm Forms.VectorTransfer.Tbl.witness := by
  transfer_fault

private theorem accessTransfer5 : AccessForm Forms.VectorTransfer.Tbl.witness := by
  transfer_access

private theorem faultTransfer6 : StaticFaultForm Forms.VectorTransfer.DupVector.witness := by
  transfer_fault

private theorem accessTransfer6 : AccessForm Forms.VectorTransfer.DupVector.witness := by
  transfer_access

private theorem faultTransfer7 : StaticFaultForm Forms.VectorTransfer.Smov.witness := by
  transfer_fault

private theorem accessTransfer7 : AccessForm Forms.VectorTransfer.Smov.witness := by
  transfer_access

private theorem faultTransfer8 : StaticFaultForm Forms.VectorTransfer.Tbx.witness := by
  transfer_fault

private theorem accessTransfer8 : AccessForm Forms.VectorTransfer.Tbx.witness := by
  transfer_access

@[expose] noncomputable def formsTransfer : List Form :=
  [Forms.VectorTransfer.DupGeneral.form,
   Forms.VectorTransfer.InsVector.form,
   Forms.VectorTransfer.DupScalar.form,
   Forms.VectorTransfer.Umov.form,
   Forms.VectorTransfer.InsGeneral.form,
   Forms.VectorTransfer.Tbl.form,
   Forms.VectorTransfer.DupVector.form,
   Forms.VectorTransfer.Smov.form,
   Forms.VectorTransfer.Tbx.form]

theorem checkedTransferFaults : CheckedFaults formsTransfer := by
  refine CheckedFaults.cons Forms.VectorTransfer.DupGeneral.witness rfl faultTransfer0 ?_
  refine CheckedFaults.cons Forms.VectorTransfer.InsVector.witness rfl faultTransfer1 ?_
  refine CheckedFaults.cons Forms.VectorTransfer.DupScalar.witness rfl faultTransfer2 ?_
  refine CheckedFaults.cons Forms.VectorTransfer.Umov.witness rfl faultTransfer3 ?_
  refine CheckedFaults.cons Forms.VectorTransfer.InsGeneral.witness rfl faultTransfer4 ?_
  refine CheckedFaults.cons Forms.VectorTransfer.Tbl.witness rfl faultTransfer5 ?_
  refine CheckedFaults.cons Forms.VectorTransfer.DupVector.witness rfl faultTransfer6 ?_
  refine CheckedFaults.cons Forms.VectorTransfer.Smov.witness rfl faultTransfer7 ?_
  refine CheckedFaults.cons Forms.VectorTransfer.Tbx.witness rfl faultTransfer8 ?_
  exact CheckedFaults.nil

theorem checkedTransfer : CheckedAccess formsTransfer := by
  refine CheckedAccess.cons (w := Forms.VectorTransfer.DupGeneral.witness) rfl accessTransfer0 ?_
  refine CheckedAccess.cons (w := Forms.VectorTransfer.InsVector.witness) rfl accessTransfer1 ?_
  refine CheckedAccess.cons (w := Forms.VectorTransfer.DupScalar.witness) rfl accessTransfer2 ?_
  refine CheckedAccess.cons (w := Forms.VectorTransfer.Umov.witness) rfl accessTransfer3 ?_
  refine CheckedAccess.cons (w := Forms.VectorTransfer.InsGeneral.witness) rfl accessTransfer4 ?_
  refine CheckedAccess.cons (w := Forms.VectorTransfer.Tbl.witness) rfl accessTransfer5 ?_
  refine CheckedAccess.cons (w := Forms.VectorTransfer.DupVector.witness) rfl accessTransfer6 ?_
  refine CheckedAccess.cons (w := Forms.VectorTransfer.Smov.witness) rfl accessTransfer7 ?_
  refine CheckedAccess.cons (w := Forms.VectorTransfer.Tbx.witness) rfl accessTransfer8 ?_
  exact CheckedAccess.nil

end
end IsaWitness.Std.Cycle.Proof
