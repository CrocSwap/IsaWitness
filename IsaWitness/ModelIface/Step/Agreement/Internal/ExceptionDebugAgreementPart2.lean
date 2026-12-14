/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemAccessAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionVectorAgreement
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Copy
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Shared
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.ExceptionDebugAgreementDefs
import IsaWitness.ModelIface.Step.ExceptionDebugAgreementDefs
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionDebugAgreementPart1
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ExceptionDebugAgreement

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Kit.Closure
    IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.UserView (ResRel agree_mono')
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

@[expose] public section

theorem agree_copy_whole {V : List Loc} {dst : Loc} {a b : Regs}
    (seed : Regs) (unique : ∀ l, overlap dst l = true → l = dst)
    (h : Agree V a b) : Agree V (dst.copy seed a) (dst.copy seed b) := by
  intro l hl
  cases he : overlap dst l with
  | true =>
    obtain rfl := unique l he
    rw [copy_src, copy_dst]
  | false =>
    have ha := Loc.copy_frame dst l he seed a l (by simp)
    have hb := Loc.copy_frame dst l he seed b l (by simp)
    exact agreeAt_trans (agreeAt_trans (agreeAt_symm ha) (h l hl)) hb

theorem writeSingle {α : Type} {V : List Loc} (dst : Loc) (r : RegisterRef Regs α)
    (value : α) (unique : ∀ l, overlap dst l = true → l = dst)
    (copy : ∀ a b, dst.copy (r.set value a) b = r.set value b) :
    ActionAgreement V SameNonRegs (writeReg r value : SailM PUnit) := by
  intro s t ha hm
  refine ⟨rfl, ?_, sameNonRegs_regs _ _ _ _ hm⟩
  have agree := agree_copy_whole (r.set value s.regs) unique ha
  simpa only [copy] using agree

theorem scopedWriteSingle {α : Type} (dst : Loc) (r : RegisterRef Regs α)
    (value : α) (unique : ∀ l, overlap dst l = true → l = dst)
    (copy : ∀ a b, dst.copy (r.set value a) b = r.set value b) :
    EnableAgreement (writeReg r value : SailM PUnit) := by
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V _
  exact writeSingle dst r value unique copy

theorem entryWriteBank64 (bank : Bank_BitVec_64) (value : BitVec 64) :
    EnableAgreement (writeReg (Regs.ref_BitVec_64 bank) value : SailM Unit) :=
  scopedWriteSingle (.bBitVec_64 bank) (Regs.ref_BitVec_64 bank) value
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => by simp [Loc.copy, Regs.ref_BitVec_64])

theorem entryWriteBank32 (bank : Bank_BitVec_32) (value : BitVec 32) :
    EnableAgreement (writeReg (Regs.ref_BitVec_32 bank) value : SailM Unit) :=
  scopedWriteSingle (.bBitVec_32 bank) (Regs.ref_BitVec_32 bank) value
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => by simp [Loc.copy, Regs.ref_BitVec_32])

theorem entryWriteBType (v : BitVec 2) :
    EnableAgreement (writeReg Register.BTypeNext v : SailM Unit) :=
  scopedWriteSingle (.field .BTypeNext) Register.BTypeNext v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => rfl)

theorem entryWritePstate (p : ProcState) :
    EnableAgreement (writeReg Register.PSTATE p : SailM Unit) := by
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V _ s t ha hm
  refine ⟨rfl, ?_, sameNonRegs_regs _ _ _ _ hm⟩
  intro l hl
  have c := congrArg (fun r : Regs => { r with PSTATE := p }) (ha l hl)
  cases l <;> try (first | exact c | rfl)
  case pstate f => cases f <;> rfl
  case field f => cases f <;> exact c

macro "debug_write" : tactic => `(tactic| first
  | exact entryWritePstate _
  | exact entryWriteBType _
  | exact entryWriteBank64 _ _
  | exact entryWriteBank32 _ _)

macro "entry_step" : tactic => `(tactic| repeat'
  first
  | rl_heads enableAgreementClosed resolving enable_read
  | ev_known_i IsaWitness.Std.UserView.ExceptionDebugAgreement.EnableAuto
  | (ev_head ArmFull.writeReg; debug_write)
  | (ev_head PreSail.writeReg; debug_write)
  | rl_prims enableAgreementClosed resolving enable_read
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem EnableAuto.ArmFull.Functions.VBAR_read (el : BitVec 2) :
    EnableAgreement (VBAR_read el) := by
  unfold _root_.ArmFull.Functions.VBAR_read
  entry_step

theorem vbarCurrentQuery (u : Unit) : EnableAgreement (VBAR_read__1 u) := by
  cases u
  unfold VBAR_read__1
  entry_step

theorem EnableAuto.ArmFull.Functions.HaveFeatNMI (u : Unit) : EnableAgreement (HaveFeatNMI u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveFeatNMI
  entry_step

theorem psrQuery (target : ExceptionalOccurrenceTargetState) (n : Nat) :
    EnableAgreement (GetPSRFromPSTATE target n) := by
  unfold GetPSRFromPSTATE
  entry_step

theorem badWidthSPSR (k : Unit → SailM Unit) :
    (ArmFull.assert false "sail-inputs/03-v8_base.sail:9816.22-9816.23" >>= k) =
    (throw (.Assertion "sail-inputs/03-v8_base.sail:9816.22-9816.23") : SailM Unit) := rfl

theorem spsrWriteQuery (value : BitVec 64) : EnableAgreement (SPSR_set (N := 64) value) := by
  unfold SPSR_set
  simp only [show (64 == 32) = false by decide, badWidthSPSR]
  entry_step

theorem EnableAuto.ArmFull.Functions.ELR_set (el : BitVec 2) (value : BitVec 64) :
    EnableAgreement (ELR_set el value) := by
  unfold _root_.ArmFull.Functions.ELR_set
  entry_step

theorem elrWriteQuery (value : BitVec 64) : EnableAgreement (ELR_set__1 value) := by
  unfold ELR_set__1
  entry_step

theorem EnableAuto.ArmFull.Functions.CurrentInstrSet (u : Unit) : EnableAgreement
    (CurrentInstrSet u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.CurrentInstrSet
  entry_step

theorem EnableAuto.ArmFull.Functions.AArch64_ExceptionClass (e : Exception) (el : BitVec 2) :
    EnableAgreement (AArch64_ExceptionClass e el) := by
  unfold _root_.ArmFull.Functions.AArch64_ExceptionClass
  entry_step

theorem EnableAuto.ArmFull.Functions.ESR_set (el : BitVec 2) (value : BitVec 64) :
    EnableAgreement (ESR_set el value) := by
  unfold _root_.ArmFull.Functions.ESR_set
  entry_step

theorem EnableAuto.ArmFull.Functions.FAR_set (el : BitVec 2) (value : BitVec 64) :
    EnableAgreement (FAR_set el value) := by
  unfold _root_.ArmFull.Functions.FAR_set
  entry_step

theorem EnableAuto.ArmFull.Functions.PFAR_set (el : BitVec 2) (value : BitVec 64) :
    EnableAgreement (PFAR_set el value) := by
  unfold _root_.ArmFull.Functions.PFAR_set
  entry_step

theorem reportExceptionQuery (e : ExceptionRecord) (el : BitVec 2) :
    EnableAgreement (AArch64_ReportException e el) := by
  unfold AArch64_ReportException
  entry_step


end
end IsaWitness.Std.UserView.ExceptionDebugAgreement
