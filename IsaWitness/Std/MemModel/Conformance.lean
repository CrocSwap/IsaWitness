/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.SinglePE

/-! Single-PE consistency under explicit realization and atomicity premises. -/
namespace IsaWitness.Std.MemModel.Conformance

set_option autoImplicit false
@[expose] public section

/-- **Consumer-First W1 Split Theorem (D1631)**:
    Generic chip conformance (`Conforms C Executes`) + L1 T1 (`SinglePE`) +
    explicit named OPEN obligations (`O-B3a`, `O-B3b`, `O-B3c`, `O-Linux`)
    imply sequential single-PE semantics (`SinglePE.Sequential`) and
    `SeqAArch64Memory` for every single-threaded executed run.
    Note: `UserCycleSCRun` and `SeqAArch64Memory` are caller-chosen at L1 until
    a deployment supplies them. -/
theorem seqAArch64_memory_of_conforms
    (C : ChipMemConfig)
    (Executes UserCycleSCRun SeqAArch64Memory : HwRun → Prop)
    (hC2 : Conforms C Executes)
    (hB3a : BridgeRealizesObligation C.variant Executes)
    (hB3b : BridgeSinglePEObligation C.variant Executes)
    (hB3c : BridgeUserSCRunObligation C.variant UserCycleSCRun)
    (hLinux : LinuxStepAtomicityObligation Executes UserCycleSCRun SeqAArch64Memory) :
    ∀ x : HwRun, Executes x → x.singleThreaded →
      SinglePE.Sequential C.variant x.exec ∧ SeqAArch64Memory x := by
  intro x hx hst
  have _ := hB3a x hx
  rcases hC2 x hx with ⟨ex, ⟨hex, hwf⟩, hcons⟩
  subst hex
  rcases hB3b x hx hst with ⟨hsp⟩
  have hseq : SinglePE.Sequential C.variant x.exec :=
    SinglePE.singlePE_consistent_implies_sequential C.variant x.exec hsp hwf hcons
  have hsc : UserCycleSCRun x := hB3c x hseq
  exact ⟨hseq, hLinux x hx hst hsc⟩


/-- **Consumer-First W1 Split Theorem over Observed Traces (`HwTrace`, A1/A2)**:
    Generic trace conformance (`ConformsTrace C Executes`) + L1 T1 (`SinglePE`)
    + named OPEN trace obligations (`O-B3b`, `O-B3c`, `O-Linux`) imply a
    consistent, sequential realizing execution and `SeqAArch64Memory tr` for
    every single-threaded executed trace. -/
theorem seqAArch64_memory_of_conformsTrace
    (C : ChipMemConfig)
    (Executes UserCycleSCRun SeqAArch64Memory : HwTrace → Prop)
    (hC2 : ConformsTrace C Executes)
    (hB3b : BridgeTraceSinglePEObligation C.variant Executes)
    (hB3c : BridgeTraceUserSCRunObligation C.variant UserCycleSCRun)
    (hLinux : LinuxTraceStepAtomicityObligation Executes UserCycleSCRun SeqAArch64Memory) :
    ∀ tr : HwTrace, Executes tr → tr.singleThreaded →
      (∃ ex : CandidateExec tr.carrier,
        RealizesTrace C.variant tr ex ∧ SinglePE.Sequential C.variant ex) ∧
      SeqAArch64Memory tr := by
  intro tr htr hst
  rcases hC2 tr htr with ⟨ex, hreal, hcons⟩
  rcases hB3b tr ex htr hst hreal with ⟨hsp⟩
  have hwf : ex.WellFormed C.variant := hreal.2.2.2.2.2.2.2.2.2.2.2
  have hseq : SinglePE.Sequential C.variant ex :=
    SinglePE.singlePE_consistent_implies_sequential C.variant ex hsp hwf hcons
  have hsc : UserCycleSCRun tr := hB3c tr ex hreal hseq
  exact ⟨⟨ex, hreal, hseq⟩, hLinux tr htr hst hsc⟩

/-- **Consumer-First W1 Split Theorem over Observed Traces (`HwTrace`, V2)**:
    `ConformsTraceV2` (with `rf`-total `RealizesTraceV2`) + L1 T1 (`SinglePE`)
    + named OPEN obligations (`O-B3b` V2, `O-B3c` V2, `O-Linux`) imply a
    consistent, sequential `rf`-total realizing execution and
    `SeqAArch64Memory tr` for every single-threaded executed trace. -/
theorem seqAArch64_memory_of_conformsTraceV2
    (C : ChipMemConfig)
    (Executes UserCycleSCRun SeqAArch64Memory : HwTrace → Prop)
    (hC2 : ConformsTraceV2 C Executes)
    (hB3b : BridgeTraceSinglePEObligationV2 C.variant Executes)
    (hB3c : BridgeTraceUserSCRunObligationV2 C.variant UserCycleSCRun)
    (hLinux : LinuxTraceStepAtomicityObligation Executes UserCycleSCRun SeqAArch64Memory) :
    ∀ tr : HwTrace, Executes tr → tr.singleThreaded →
      (∃ ex : CandidateExec tr.carrier,
        RealizesTraceV2 C.variant tr ex ∧ SinglePE.Sequential C.variant ex) ∧
      SeqAArch64Memory tr := by
  intro tr htr hst
  rcases hC2 tr htr with ⟨ex, hreal, hcons⟩
  rcases hB3b tr ex htr hst hreal with ⟨hsp⟩
  have hwf : ex.WellFormed C.variant := hreal.1.2.2.2.2.2.2.2.2.2.2.2
  have hseq : SinglePE.Sequential C.variant ex :=
    SinglePE.singlePE_consistent_implies_sequential C.variant ex hsp hwf hcons
  have hsc : UserCycleSCRun tr := hB3c tr ex hreal hseq
  exact ⟨⟨ex, hreal, hseq⟩, hLinux tr htr hst hsc⟩

end
end IsaWitness.Std.MemModel.Conformance
