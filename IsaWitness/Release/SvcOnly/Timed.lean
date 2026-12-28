/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.Guards
public import IsaWitness.Release.Export.Memory.Lanes.WaitProjectionDefs
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import IsaWitness.Release.Export.StructureCase
public import IsaWitness.Release.Export.SystemTable
public import IsaWitness.Cycle.Export.UserSimdStructL5A
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.UserObserved
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3TimedWait.Wfi
public import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
public import IsaWitness.ModelIface.Step.Export.UserSvc
public import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
public import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
public import IsaWitness.ModelIface.Step.Export.UserBti
public import IsaWitness.ModelIface.Step.Export.UserSyncEnd
public import IsaWitness.ModelIface.Step.Export.S3Undef

@[expose] public section
open IsaWitness.Release.Export.Faults (availableEL2)
open IsaWitness.Release.Export.Proof.Effects (TakenRegs)
noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Instruction.Lanes
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof
open IsaWitness.Release.Export.Faults
namespace IsaWitness.Release.Export.SvcOnly
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.User.Lanes IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Cycle.Proof.User.Faults (BranchTail projRegs_of_execInvP)
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts

open IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User.Entry IsaWitness.Release.Export.Proof.Entry
open IsaWitness.Release.Export.Host IsaWitness.Release.Export.SystemCases
open IsaWitness.Forms.Impl
open IsaWitness.Cycle.Proof.User.Faults IsaWitness.Release.Export.Proof.Faults
open IsaWitness.ModelIface.Step.S3TimedWait IsaWitness.ModelIface.Step.S3DcVa
theorem trap12 {W : Footprint} {x : State} :
    WfxEl12Trace W x NonSvcExit := by
  intro u mid t el rec hi kind regs mem tags lvl ht enabled receipt ed pa htake
  have h := hi.1.1
  have hm : ExecInvW W x mid := execInvW_of_sameRegs_takenInv' hi regs
    (takenInv_congr' mem tags hi.1.1.2.2.2.2.2)
  have ready := hm.1.1.1
  have avail : haveEL mid.regs el = true := by
    rw [regs]
    rcases lvl with rfl | rfl
    · rfl
    exact availableEL2 (enabled rfl)
  obtain ⟨v,run,exit⟩ := entry_nonSvc mid el rec u.regs._PC 0
    (by rw [kind]; intro bad; cases bad) (by rw [kind]; intro bad; cases bad)
    (by rw [kind]; intro bad; cases bad) ready (regs ▸ h.2.1)
    ⟨lvl.imp_right Or.inl,avail,fun he => by rw [regs]; exact enabled he,
      .inl (.inl (by rw [kind]; simp [EntryReportKind])),pa⟩
  cases run.symm.trans htake
  exact exit

theorem trap3 {W : Footprint} {x : State} :
    WfxEl3Callback W x (ExecW x) NonSvcExit := by
  intro u rec hi kind h3 _ pa
  have h := hi.1.1
  obtain ⟨v,run,exit⟩ := entry_nonSvc u EL3 rec u.regs._PC 0
    (by rw [kind]; intro bad; cases bad) (by rw [kind]; intro bad; cases bad)
    (by rw [kind]; intro bad; cases bad) h.1 h.2.1
    ⟨.inr (.inr rfl),h.1.2.2.1,fun he => absurd he (by decide),
      .inl (.inl (by rw [kind]; simp [EntryReportKind])),pa⟩
  change AArch64_TakeException 3#2 rec _ 0 u = _ at run
  rw [run]
  exact ⟨by decide,exit⟩

theorem timed {W : Footprint} {x u : State}
    (dis : W.Pairwise Exception.Disj) (locs : ∀ l ∈ waitStateLocsTW, l ∈ W)
    (hi : ExecInvW W x u) (tw : TimedWait) :
    RunOK2 (ExecInvW W x) (ExecW x) NonSvcExit
      ((Call.userSys (.timedWait tw)).run u) := by
  have hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts := inferInstance
  have hEd : EdscrPreserved12 := fun el rec ret off s t hel hCtx hQuiet hBrbe hTake =>
    hEl3.takeException_preserves_edscr el rec ret off s t
      (hel.elim Or.inl (fun h2 => Or.inr (Or.inl h2))) hCtx hQuiet hBrbe hTake
  have endOf : ∀ t, ExecInvW W x t → NonSvcExit t :=
    fun _ h nz => (nz h.1.1.1.1.user.el0).elim
  have res := timedWait_trace hEd dis locs hi endOf trap12 trap3 tw
  cases hr : (Call.userSys (.timedWait tw)).run u with
  | ok _ v => rw [hr] at res; exact res
  | error e v => rw [hr] at res; cases e <;> exact res

theorem timed_nonSvcCalls {f : Form} {w : FormWitness f} {x : State}
    (fp : CensusFpOK w) (has : CallKind.timedWait ∈ w.effects.calls) :
    NonSvcCalls (censusWritesFp w) [.timedWait] x := by
  intro α a u hk hi _
  have he := List.mem_singleton.mp hk
  cases a with
  | userSys op =>
    cases op with
    | timedWait tw =>
      have locs : ∀ l ∈ waitStateLocsTW, l ∈ censusWritesFp w :=
        fun _ hl => List.mem_insert_of_mem
          (List.mem_append_right _ (waitState_mem_callWrites has hl))
      exact ⟨fun _ => timed fp.2.2.2.1 locs hi tw, fun h => False.elim h⟩
    | _ => contradiction
  | mem op => cases op <;> contradiction
  | sys op => cases op <;> contradiction
  | exc op => cases op <;> contradiction
  | _ => contradiction

end IsaWitness.Release.Export.SvcOnly
