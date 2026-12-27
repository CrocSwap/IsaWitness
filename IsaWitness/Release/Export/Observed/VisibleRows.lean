/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Chip.Interface.CycleData
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.Observed.CycleRows
public import IsaWitness.Release.Export.Observed.Visible
public import IsaWitness.Release.Export.Observed.BankChecks
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.Memory.Lanes
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Lanes IsaWitness.Release.Export.Retry
open IsaWitness.Release.Instruction.Lanes IsaWitness.Std.Exception.SvcDecode
open IsaWitness.Forms.Impl.Forms
namespace IsaWitness.Release.Observed
set_option autoImplicit false
set_option maxRecDepth 8192
public section
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

theorem structureRole : ∀ op ∈ formsStructureLoads, (op,Kind.structureLoad) ∈ roles := by
  decide +kernel

theorem structureShown {op : Form} (ld : op ∈ formsStructureLoads) {a b : UserRegs}
    (ag : LaneAgree (structureTargets w) a b) : bank op w a b :=
  .inr ⟨.structureLoad,structureRole op ld,vec ag.1 ag.2⟩

omit [SailReal.Laws real] in
theorem options189 (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    {u : State} (bad : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) (finish : SyncEnd u t) (ec : dataClass t)
    {k : Kind} (role : (d.form,k) ∈ roles) (g : Fin 31 → BitVec 64) (v : Fin 32 → BitVec 128) :
    let a := projRegs s
    let m := operands k w (structureTargets w)
    shownOther real inv s t a ∧ shownOther real inv s t (m.assign a g v) :=
  ⟨.inl rfl,.inr (.inr ⟨ec,f,x,dr,w,r,u,d,cs,reach,form,bad,nz,finish,
    .inr ⟨k,role,((operands k w (structureTargets w)).arbitrary _ g v).1⟩⟩)⟩

theorem options214 {op : Form} {u : State} (ec : dataClass u) (a b : UserRegs) :
    shownCase op w a u b ↔ bank op w a b := by
  unfold shownCase
  split
  · rfl
  next h => exact (h ec).elim

end
end IsaWitness.Release.Observed
