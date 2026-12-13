/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Pair
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.LeafAttributes
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.S1WalkQueries
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Start
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Oracle
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Devices
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.S1Walk
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.S1Loops
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Descriptor
import IsaWitness.ModelIface.Step.Exception.Internal.Frames.S1WalkFrames
import IsaWitness.ModelIface.Step.Exception.Internal.Frames.CacheWalkFaultLoop
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkStageOneFrame
import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Core.Tools.ReadCongr
public import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkReadiness

/-! Paired stage-one translate and debug-check query leaves (C6-WALK): register reads, query slices,
the guarded-page write and the EDSCR read. -/

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
@[expose] public section
theorem C6WalkRegRead.__impdef_TG0 : Checked (ArmFull.readReg Register.__impdef_TG0) := by
  apply checkedRegRead
  intro a b h
  have e := congrArg Register.__impdef_TG0.get h
  change Register.__impdef_TG0.get b = Register.__impdef_TG0.get a at e
  exact e.symm

theorem C6WalkRegRead.__impdef_TG1 : Checked (ArmFull.readReg Register.__impdef_TG1) := by
  apply checkedRegRead
  intro a b h
  have e := congrArg Register.__impdef_TG1.get h
  change Register.__impdef_TG1.get b = Register.__impdef_TG1.get a at e
  exact e.symm

theorem C6WalkRegRead.__mpam_major : Checked (ArmFull.readReg Register.__mpam_major) := by
  apply checkedRegRead
  intro a b h
  have e := congrArg Register.__mpam_major.get h
  change Register.__mpam_major.get b = Register.__mpam_major.get a at e
  exact e.symm

theorem C6WalkRegRead.__mpam_partid_max : Checked (ArmFull.readReg Register.__mpam_partid_max) := by
  apply checkedRegRead
  intro a b h
  have e := congrArg Register.__mpam_partid_max.get h
  change Register.__mpam_partid_max.get b = Register.__mpam_partid_max.get a at e
  exact e.symm

theorem C6WalkRegRead.__mpam_pmg_max : Checked (ArmFull.readReg Register.__mpam_pmg_max) := by
  apply checkedRegRead
  intro a b h
  have e := congrArg Register.__mpam_pmg_max.get h
  change Register.__mpam_pmg_max.get b = Register.__mpam_pmg_max.get a at e
  exact e.symm

theorem C6WalkRegRead.__mpam_vpmr_max : Checked (ArmFull.readReg Register.__mpam_vpmr_max) := by
  apply checkedRegRead
  intro a b h
  have e := congrArg Register.__mpam_vpmr_max.get h
  change Register.__mpam_vpmr_max.get b = Register.__mpam_vpmr_max.get a at e
  exact e.symm

theorem C6WalkRegRead.PhysicalCount : Checked (ArmFull.readReg Register.PhysicalCount) := by
  apply checkedRegRead
  intro a b h
  have e := congrArg Register.PhysicalCount.get h
  change Register.PhysicalCount.get b = Register.PhysicalCount.get a at e
  exact e.symm

theorem checkedBank32 (reg : Bank_BitVec_32) :
    Checked (ArmFull.readReg (Regs.ref_BitVec_32 reg) : SailM (BitVec 32)) := by
  apply checkedRegRead
  intro a b h
  have e := congrArg (fun r : Regs => r.bank_BitVec_32 reg) h
  change b.bank_BitVec_32 reg = a.bank_BitVec_32 reg at e
  exact e.symm

theorem checkedBankSignal (reg : Bank_Signal) :
    Checked (ArmFull.readReg (Regs.ref_Signal reg) : SailM Signal) := by
  apply checkedRegRead
  intro a b h
  have e := congrArg (fun r : Regs => r.bank_Signal reg) h
  change b.bank_Signal reg = a.bank_Signal reg at e
  exact e.symm

end
end
macro "walk_query_step2" : tactic => `(tactic| repeat'
  first
  | (ev_head ArmFull.readReg; first | exact checkedBank32 _ | exact checkedBankSignal _)
  | exact C6WalkRegRead.__impdef_TG0
  | exact C6WalkRegRead.__impdef_TG1
  | exact C6WalkRegRead.__mpam_major
  | exact C6WalkRegRead.__mpam_partid_max
  | exact C6WalkRegRead.__mpam_pmg_max
  | exact C6WalkRegRead.__mpam_vpmr_max
  | exact C6WalkRegRead.PhysicalCount
  | walk_query_step)


section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
@[expose] public section
#scoped_call_slice ArmFull.Functions.AArch64_S1Enabled
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 40 by walk_query_step2
end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
@[expose] public section
#scoped_call_slice ArmFull.Functions.AArch64_GetS1TTWParams
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 40 by walk_query_step2
end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
@[expose] public section
#scoped_call_slice ArmFull.Functions.AArch64_S1MinTxSZ
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 40 by walk_query_step2
end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
@[expose] public section
#scoped_call_slice ArmFull.Functions.AArch64_MaxTxSZ
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 40 by walk_query_step2
end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
@[expose] public section
#scoped_call_slice ArmFull.Functions.AArch64_S1TxSZFaults
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 40 by walk_query_step2
end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
@[expose] public section
#scoped_call_slice ArmFull.Functions.AArch64_S1HasAlignmentFault
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 40 by walk_query_step2
end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
@[expose] public section
#scoped_call_slice ArmFull.Functions.AArch64_S1CheckPermissions
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 40 by walk_query_step2
end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
@[expose] public section
#scoped_call_slice ArmFull.Functions.AArch64_SettingAccessFlagPermitted
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 40 by walk_query_step2
end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
@[expose] public section
#scoped_call_slice ArmFull.Functions.AArch64_SettingDirtyStatePermitted
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 40 by walk_query_step2
end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
@[expose] public section
#scoped_call_slice ArmFull.Functions.AArch64_S1ICacheEnabled
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 40 by walk_query_step2
end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
@[expose] public section
#scoped_call_slice ArmFull.Functions.CreateAddressDescriptor
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 40 by walk_query_step2
end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
@[expose] public section
#scoped_call_slice ArmFull.Functions.AArch64_S1OutputMECID
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 40 by walk_query_step2
end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
@[expose] public section
#scoped_call_slice ArmFull.Functions.undefined_TLBLine
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 40 by walk_query_step2
end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
@[expose] public section
#scoped_call_slice ArmFull.Functions.CreateFaultyAddressDescriptor
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 40 by walk_query_step2
end
end


section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
set_option autoImplicit false
@[expose] public section

/-- Setting the guarded-page flag to a public value is a paired public step. -/
theorem C6WalkQueryLeaf.ArmFull.Functions.SetInGuardedPage (b : Bool) : Checked (SetInGuardedPage b)
    :=
  by
  unfold _root_.ArmFull.Functions.SetInGuardedPage
  apply checkedRegWrite
  intro r₁ r₂ h
  unfold IsaWitness.Std.Leak.UserContentRegsEq at h ⊢
  first
  | exact congrArg (Register.InGuardedPage.set b) h
  | (conv => lhs; rw [h])
    simp only [IsaWitness.Std.Leak.userContentOf, Register.InGuardedPage, Register.TPIDR_EL0,
      Register.TPIDR2_EL0, Register.SPSR_EL1, Register.SPSR_EL2, RegisterRef.set, RegisterRef.get]
    rfl

theorem C6WalkQueryLeaf.ArmFull.Functions.EDSCR_read (u : Unit) :
    Checked (_root_.ArmFull.Functions.EDSCR_read u) := by
  cases u
  refine pairedPublicStep (result := IsaWitness.Std.Exception.edscrB) (step := id)
    (fun s => IsaWitness.Std.Exception.edscr_read_run s) ?_
  intro a b h
  refine ⟨?_, h⟩
  have e1 := congrArg Register._EDSCR.get h
  have e2 := congrArg Register.MDCCSR_EL0.get h
  change Register._EDSCR.get b = Register._EDSCR.get a at e1
  change Register.MDCCSR_EL0.get b = Register.MDCCSR_EL0.get a at e2
  unfold IsaWitness.Std.Exception.edscrB
  rw [e1, e2]


#scoped_call_slice ArmFull.Functions.AArch64_GenerateDebugExceptionsFrom
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 40 by walk_query_step2

#scoped_call_slice ArmFull.Functions.AArch64_GenerateDebugExceptions
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 40 by walk_query_step2

#scoped_call_slice ArmFull.Functions.HaltOnBreakpointOrWatchpoint
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 40 by walk_query_step2


#scoped_call_slice ArmFull.Functions.S1TLBLookup
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [] take 40 by walk_query_step2

#scoped_call_slice ArmFull.Functions.AArch64_S1DisabledOutput
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 40 by walk_query_step2
end
end
