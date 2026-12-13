/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.Tail
import IsaWitness.ModelIface.Arch.Exception.Defs.Tail
public import IsaWitness.ModelIface.Arch.Exception.Internal.Run

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! The part of `AArch64_TakeException` after the entry prefix (assertion, Debug-state test, IESB
and transaction
handling), copied literally from the frozen model so the prefix can be stated as an equation. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 200000
section
open signal
open option
open exception
open arm_acc_type
open __InstrEnc
open WFxType
open VFPNegMul
open VCGTtype
open VCGEType
open VBitOps
open VBitOp
open VARange
open Unpredictable
open TranslationStage
open TimeStamp
open TMFailure
open TLBIOp
open TLBIMemAttr
open TLBILevel
open TGx
open SystemHintOp
open Signal
open ShiftType
open Shareability
open SecurityState
open SVECmp
open SRType
open SMEExceptionType
open SDFType
open RestrictType
open Register
open Regime
open ReduceOp
open PrivilegeLevel
open PrefetchHint
open PSTATEField
open PGSe
open PASpace
open PARTIDspaceType
open OpType
open MoveWideOp
open MemType
open MemTagType
open MemOp
open MemAtomicOp
open MOPSStage
open MBReqTypes
open MBReqDomain
open LogicalOp
open InterruptID
open InstrSet
open ImmediateOp
open GPCF
open GCSInstruction
open Feature
open Fault
open FPUnaryOp
open FPType
open FPRounding
open FPMaxMinOp
open FPExc
open FPConvOp
open ExtendType
open ExceptionalOccurrenceTargetState
open Exception
open ErrorState
open DeviceType
open DescriptorType
open DSBAlias
open CrossTriggerIn
open CountOp
open Constraint
open CompareOp
open CacheType
open CachePASpace
open CacheOpScope
open CacheOp
open BranchType
open BarrierExt
open Barrier
open ArchVersion
open AccessType
open ATAccess

end
end IsaWitness.Std.Exception

namespace IsaWitness.Std.Exception
open IsaWitness.Std
set_option linter.unusedSimpArgs false

theorem pstate_get (r : Regs) : Register.PSTATE.get r = r.PSTATE := rfl

theorem drawBool_run (n : Nat) (s : State) : ∃ v,
    (do let l ← PreSail.occLabel n; undefined_bool_at l () : SailM Bool) s = .ok v (bumpState n s)
        := by
  obtain ⟨v, hv⟩ := undef_pure Undef.bool trivial (nextLabel n s) (bumpState n s)
  exact ⟨v, by simpa [bind, EStateM.bind, occLabel_run, Undef.run] using hv⟩

/-- **Entry prefix.** Under the ordinary-entry context, `AArch64_TakeException` is its literal tail,
run after
the two prefix draws, with no pending synchronous error. -/
theorem take_prefix (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s s1 :
    State)
    (hEL : haveELB s.regs el = true) (h32 : ELUsingAArch32 el s = .ok false s1) (h1r : s1.regs =
        s.regs)
    (hle : s.regs.PSTATE.EL.toNat ≤ el.toNat) (hH : haltedB s.regs = false)
    (hI : featureAt s.regs .FEAT_IESB = false) (hT : featureAt s.regs .FEAT_TME = false) :
    AArch64_TakeException el rec ret off s = takeTail el rec ret off false (bumpState 717 (bumpState
        716 s1)) := by
  have hge : (el.toNat ≥b s1.regs.PSTATE.EL.toNat) = true := by rw [h1r]; simpa [GE.ge] using hle
  have hH1 : haltedB s1.regs = false := by rw [h1r]; exact hH
  have hI1 : featureAt s1.regs .FEAT_IESB = false := by rw [h1r]; exact hI
  have hT1 : featureAt s1.regs .FEAT_TME = false := by rw [h1r]; exact hT
  unfold AArch64_TakeException
  simp only [bind, EStateM.bind, haveEL_run, hEL, h32, readReg, PreSail.readReg, get, getThe,
      MonadStateOf.get,
    EStateM.get, pure, EStateM.pure, pstate_get, ite_true, Bool.not_false, halted_run, hH1,
        ArmFull.assert,
    PreSail.assert, hge, Bool.false_eq_true, ite_false, ArmFull.occLabel, ArmFull.undefined_bool_at,
    PreSail.undefined_bool_at, PreSail.chooseAt, occLabel_run, isFeatureImplemented_run, HaveIESB,
        HaveTME,
    bumpState, hI1, hT1, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, set, EStateM.set]
  rfl

end IsaWitness.Std.Exception
