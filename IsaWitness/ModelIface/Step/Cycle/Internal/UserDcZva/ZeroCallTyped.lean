/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.ZeroMemTyped
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.ZeroControls

/-! # D369/A26/D1144: `ZeroCallTyped` — `DC ZVA` call V3-quietness & SVE-freedom (M7 L3B) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.S3Zva

namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- `DC_ZVA_SysOpsWrite` returning `.ok () t` under `ZeroControlRegs` produces an append-only
event log with empty `dataVATraceV3` and `NoSveDataZva`. -/
theorem dcZva_call_typed {s t : State} (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (x : BitVec 5)
    (hel0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) (hc : ZeroControlRegs s.regs)
    (hCreate : ∀ u, u.regs = s.regs → u.mem = s.mem → u.events = s.events → u.tags = s.tags →
      ∃ acc u1, CreateAccDescDCZero false true u = .ok acc u1 ∧
        acc.acctype = .AccessType_DCZero ∧
        u1.regs = u.regs ∧ u1.mem = u.mem ∧ u1.events = u.events ∧ u1.tags = u.tags)
    (hAbortNoOk : ∀ va f u1 u2, AArch64_Abort va f u1 ≠ .ok () u2)
    (hWalk : ∀ u u1 acc (ad : AddressDescriptor) (u2 : State),
      u.regs = s.regs → u.mem = s.mem → u.events = s.events → u.tags = s.tags →
      u1.regs = u.regs → u1.mem = u.mem → u1.events = u.events → u1.tags = u.tags →
      CreateAccDescDCZero false true u = .ok acc u1 →
      AArch64_TranslateAddress
        (Align_bits (IsaWitness.Std.Forms.AddSubShift.rd64 x s.regs) (zvaSizeS u1.regs))
        acc true (zvaSizeS u1.regs) (bumpState 1677 u1) = .ok ad u2 →
      u2.regs = u1.regs ∧ EventsPrefixZva (bumpState 1677 u1) u2 ∧
        dataVATraceV3 (eventDelta (bumpState 1677 u1) u2) = [] ∧
        NoSveDataZva (bumpState 1677 u1) u2)
    (hr : DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el op0 op1 crn op2 crm x.toNat s = .ok () t) :
    EventsPrefixZva s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧ NoSveDataZva s t :=
  dcZva_noDataV3 el op0 op1 crn op2 crm x hel0 h32 h64 hc.mte hc.tme hCreate hAbortNoOk hWalk hr

end IsaWitness.Std.Leak
