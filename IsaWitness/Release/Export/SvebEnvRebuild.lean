/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Interface.InstructionBytes
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.SeeRetryInv
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.CycleFrameSplitPL
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.S3V2.SeeRetryInv
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ErrorOrder
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ErrorQuiet
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ReturnsOfNil
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.FetchReadAgree
public import IsaWitness.Cycle.Export.S3SeeRetryInv
public import IsaWitness.Cycle.Export.UserSysCacheM11
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Interface.UserCycle
public import IsaWitness.Cycle.Interface.UserCycleOk
public import IsaWitness.Cycle.Interface.UserRoutes
public import IsaWitness.Forms.Export.CallArgs
public import IsaWitness.Forms.Export.InstructionData.Api
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.Forms.Export.ViewQuiet
public import IsaWitness.ModelIface.Arch.Export.S3Fetch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Core.Export.MemCallAcc
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.End
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Fetch
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Retire
public import IsaWitness.Release.Export.CensusSteps
public import IsaWitness.Release.Export.CycleKeepsUserSplitPT
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Release.Export.InstructionFacts.MissingSysStep
public import IsaWitness.Release.Export.S3RebuildCfgDefs
public import IsaWitness.Release.Export.S3RebuildDefs
public import IsaWitness.Release.Export.UserSveMatched
public import IsaWitness.Release.Export.WordScope357
public import IsaWitness.UserView.Interface.AbiImage
/-!
# SvebEnvRebuild: the cycle-start bundle across a register-preserving state change (B2 hEnv)

A step of the thread's environment (the operating system) keeps the thread's registers and may
change memory. `env_start`: from a rebuild `Start` at `s`, a state `p` with `p.regs = s.regs`, the
data-memory backing at `seeReset p` and the next word's facts at `seeReset p` (both about `p`'s
memory, supplied by the caller), there is a `Start` at `p` fetching that word. Every register fact
is carried by the register equality; every memory-dependent fact (the fetch, its walk and
translation outcome, `noResidual`, the data-memory backing) comes from the hypotheses at `p`.
-/
@[expose] public noncomputable section
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Memory.Translation.Scope357
open IsaWitness.Release.Export.CycleKeepsUser
open IsaWitness.Release.Export.CycleKeepsUserOk
open IsaWitness.Release.Export.S3Rebuild
open IsaWitness.Release.Export.S3Rebuild.Start
open IsaWitness.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.S3RebuildCfg.CfgCarry
namespace IsaWitness.Release.Export.SvebEnvRebuild
open IsaWitness.Release.Export.CodeFetchView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open IsaWitness.Release.Export.CycleKeepsUser IsaWitness.Release.Export.CycleKeepsUserOk
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
open IsaWitness.Std.Release
set_option autoImplicit false

/-- The registers `b` are `a` except that the pending interrupt may differ. -/
def SamePend (a b : Regs) : Prop := ∃ x, b = Register.__GIC_Pending.set x a

theorem SamePend.of_eq {a b : Regs} (h : b = a) : SamePend a b := by
  subst h
  refine ⟨Register.__GIC_Pending.get b, ?_⟩
  have same : b.bank_Option_InterruptID.set .__GIC_Pending
      (b.bank_Option_InterruptID .__GIC_Pending) = b.bank_Option_InterruptID := by
    funext x; cases x <;> rfl
  simp [Register.__GIC_Pending, same]

theorem SamePend.trans {a b c : Regs} (h : SamePend a b) (h' : SamePend b c) : SamePend a c := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := h'
  refine ⟨y, ?_⟩
  have twice : (a.bank_Option_InterruptID.set .__GIC_Pending x).set .__GIC_Pending y =
      a.bank_Option_InterruptID.set .__GIC_Pending y := by
    funext z; cases z <;> rfl
  simp [Register.__GIC_Pending, twice]

/-- The pending interrupt is not a location the rebuild depends on. -/
theorem SamePend.agree {a b : Regs} (h : SamePend a b) {ls : List Loc}
    (free : ls.all (fun l => !(Loc.bOption_InterruptID .__GIC_Pending).overlaps l) = true) :
    Agree ls a b := by
  obtain ⟨x, rfl⟩ := h
  intro l hl
  have hno : (Loc.bOption_InterruptID .__GIC_Pending).overlaps l = false := by
    simpa using List.all_eq_true.1 free l hl
  have frame := IsaWitness.Std.Loc.copy_frame (.bOption_InterruptID .__GIC_Pending) l hno
    (Register.__GIC_Pending.set x a) a
  have e : (Loc.bOption_InterruptID .__GIC_Pending).copy (Register.__GIC_Pending.set x a) a =
      Register.__GIC_Pending.set x a := by
    simp [Loc.copy, Register.__GIC_Pending]
  rw [e] at frame
  exact frame l (by simp)

theorem SamePend.seeReset {s p : State} (h : SamePend s.regs p.regs) :
    SamePend (seeReset s).regs (seeReset p).regs := by
  obtain ⟨x, h⟩ := h
  refine ⟨x, ?_⟩
  change Register.SEE.set (-1) p.regs = _
  rw [h]
  rfl

end IsaWitness.Release.Export.SvebEnvRebuild
