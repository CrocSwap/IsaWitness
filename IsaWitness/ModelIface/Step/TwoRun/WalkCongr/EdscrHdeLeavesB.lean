/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.EdscrHdeLeavesA
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Shims

/-!
# `WalkCongr.EdscrHdeLeavesB`: `EdscrHdeIndep` leaves (Part B)

Add-only replay of `WalkCongr/{S1WalkQueries,S1TTWParams,S1TranslateQueries,
S1TranslateQueries2,S1Permissions,LeafAttributes}` under `EdscrHdeIndep`, plus the
`HDE`-only proof of `EdscrHdeLeaf.ArmFull.Functions.HaltOnBreakpointOrWatchpoint`.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false

#scoped_call_slice ArmFull.Functions.AArch64_S1SLTTEntryAddress
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 20 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_S1DCacheEnabled
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 15 by eh_step

#scoped_call_slice ArmFull.Functions.StageOA
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 10 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_ContiguousBitFaults
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 15 by eh_step

#scoped_call_slice ArmFull.Functions.NormalNCMemAttr
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 10 by eh_step

#scoped_call_slice ArmFull.Functions.undefined_DescriptorType
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 10 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_S1EPD
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 15 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_TTWalkMECID
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 20 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_S1AMECFault
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 20 by eh_step

#scoped_call_slice ArmFull.Functions.ContiguousSize
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 10 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_S1InitialTTWState
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 28 by eh_step

#scoped_call_slice ArmFull.Functions.undefined_TLBRecord
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 10 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_GetS1TTWParams
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 40 by eh_step

#scoped_call_slice ArmFull.Functions.undefined_TLBLine
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 10 by eh_step

#scoped_call_slice ArmFull.Functions.HaveTME
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 10 by eh_step

#scoped_call_slice ArmFull.Functions.HaveSVE
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 10 by eh_step

#scoped_call_slice ArmFull.Functions.S1TLBLookup
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 10 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_S1Enabled
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 20 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_S1MinTxSZ
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 15 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_MaxTxSZ
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 15 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_S1TxSZFaults
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 15 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_S1ICacheEnabled
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 15 by eh_step

#scoped_call_slice ArmFull.Functions.ConstrainUnpredictableBool
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 10 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_SettingAccessFlagPermitted
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 15 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_SettingDirtyStatePermitted
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 15 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_S1DisabledOutput
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer]
  take 20 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_S1OutputMECID
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 12 by eh_step

#scoped_call_slice ArmFull.Functions.CreateFaultyAddressDescriptor
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 12 by eh_step

private theorem haltedAt_eq_not_edscrNonHalted (r : Regs) :
    IsaWitness.Std.haltedAt r = !edscrNonHalted (Register._EDSCR.get r) := by
  unfold IsaWitness.Std.haltedAt edscrNonHalted
  have hf := (IsaWitness.Std.Debug.edscrHaltFields (Register._EDSCR.get r)
    (BitVec.slice (Register.MDCCSR_EL0.get r) 29 2)).2.2
  exact congrArg (fun x => !((x == 1#6) || (x == 2#6))) hf

/-- `Halted` depends only on `edscrNonHalted` (bits [5:0] ∈ {1, 2}). -/
theorem EdscrHdeLeaf.ArmFull.Functions.Halted :
    ∀ (_ : Unit), EdscrHdeIndep (_root_.ArmFull.Functions.Halted ()) := fun _ =>
  ⟨fun s1 s2 res t1 _ hs hr => by
    rw [IsaWitness.Std.halted_run] at hr; cases hr
    exact ⟨s2, by
      rw [IsaWitness.Std.halted_run, haltedAt_eq_not_edscrNonHalted,
        haltedAt_eq_not_edscrNonHalted, hs.2.2], hs⟩⟩

#scoped_call_slice ArmFull.Functions.AArch64_GenerateDebugExceptions
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 20 by eh_step

#scoped_call_slice ArmFull.Functions.HaltingAllowed
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 15 by eh_step

private theorem ehEdscrHdeBit :
    EdscrHdeIndep (do let w ← EDSCR_read (); pure (_get_EDSCR_Type_HDE w == 1#1) : SailM Bool) :=
  ⟨fun s1 s2 res t1 _ hs hr => by
    simp only [Bind.bind, EStateM.bind, IsaWitness.Std.Exception.edscr_read_run, Pure.pure,
      EStateM.pure] at hr ⊢
    cases hr
    refine ⟨s2, ?_, hs⟩
    have hf1 := (IsaWitness.Std.Debug.edscrHaltFields (Register._EDSCR.get s1.regs)
      (BitVec.slice (Register.MDCCSR_EL0.get s1.regs) 29 2)).1
    have hf2 := (IsaWitness.Std.Debug.edscrHaltFields (Register._EDSCR.get s2.regs)
      (BitVec.slice (Register.MDCCSR_EL0.get s2.regs) 29 2)).1
    simp only [IsaWitness.Std.Exception.edscrB] at hf1 hf2 ⊢
    rw [hf1, hf2, hs.2.1]⟩

/-- `HaltOnBreakpointOrWatchpoint` reads only `_get_EDSCR_Type_HDE` (bit 14) of `_EDSCR`. -/
theorem EdscrHdeLeaf.ArmFull.Functions.HaltOnBreakpointOrWatchpoint :
    ∀ (_ : Unit), EdscrHdeIndep (_root_.ArmFull.Functions.HaltOnBreakpointOrWatchpoint ()) :=
  fun _ => by
  unfold _root_.ArmFull.Functions.HaltOnBreakpointOrWatchpoint
  refine ehBind (EdscrHdeLeaf.ArmFull.Functions.HaltingAllowed ()) fun a => ?_
  dsimp only
  refine ehIte (a = true) (fun _ => ehBind ehEdscrHdeBit fun b => ?_) (fun _ => ?_)
  · eh_step
  · eh_step

#scoped_call_slice ArmFull.Functions.AArch64_S1CheckPermissions
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 25 by eh_step
