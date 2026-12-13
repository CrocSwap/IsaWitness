/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Fault.WalkReads
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- A data translation contributes no explicit data bytes, whether the
returned descriptor carries a fault or a physical address. -/
public theorem data_walk {s u : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (htlb : Register.__tlb_enabled.get s.regs = false)
    (hrme : featureAt s.regs .FEAT_RME = false)
    (hreg : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (data : (acc.acctype == .AccessType_IFETCH) = false)
    {al : Bool} {n : Int} {ad : AddressDescriptor}
    (h : AArch64_TranslateAddress va acc al n s = .ok ad u) :
    EventsPrefix s u ∧ dataVATraceV2 (eventDelta s u) = [] ∧ u.regs = s.regs ∧
    (∃ alt ∈ (translate c (memOf s) (accessOf acc al) va).alts, u.mem = applyUpdate c.ee s.mem
     alt.update) ∧
    (IsFault ad = true → Exception.TranslationFaultShape ad.fault ∧ ad.fault.access = acc) := by
  obtain ⟨a, t, eqn, alt, hm, es, _, frame, accesses, shape⟩ :=
    Exception.translateAddress_with_fault_shape scope al n
  rw [h] at eqn
  cases eqn
  have base : leafBase acc (translate c (memOf s) (accessOf acc al) va) s = s := by
    unfold leafBase
    split
    · exact regsAt_data data _ _
    · rfl
  rw [base] at frame
  have ⟨pref, non⟩ := translateAddress_nonGicNonExplicit va acc al n scope.el0 s u ad
    htlb hrme hreg hmde hhde h
  refine ⟨pref, ?_, frame.1, ⟨alt, hm, frame.2.1⟩, shape⟩
  rw [eventDelta_of_append frame.2.2.1] at non ⊢
  exact (nonGicNonExplicit_to_dataVATraceV2_nil non (walk_no_gic scope al hm accesses)).2.2
end IsaWitness.Std.Leak
