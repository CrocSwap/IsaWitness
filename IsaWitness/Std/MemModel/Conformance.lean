/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.SinglePE

/-!
# Generic L1 Hardware Conformance Statement & Consumer-First W1 Interface (D1629/D1631)

100% chip-agnostic (zero chip names, no Lean `axiom`, zero `sorry`):

- `HwRun`: abstract hardware run record aligned with `OSWitness.Deploy.RealRun`
  at the event-trace boundary (refined by AX-bridge `O-B3a`).
- `Realizes`: named L1 realization predicate (NOT a free caller parameter of
  `Conforms`; refined by AX-bridge `O-B3a`).
- `Conforms`: ONE generic L1 hardware conformance statement for ANY admissible
  chip configuration `C : ChipMemConfig` (mixed-size is `C.variant.mixed`),
  parameterized only by the deployment's G-exec-gated `Executes : HwRun → Prop`.
- `seqAArch64_memory_of_conforms`: consumer-first W1 split theorem showing
  `Conforms C Executes` + L1 T1 (`SinglePE.singlePE_consistent_implies_sequential`)
  + explicit named OPEN obligations (`O-B3a`, `O-B3b`, `O-B3c`, `O-Linux`) imply
  sequential single-PE memory semantics and the memory portion of `SeqAArch64`.

> **Consumer-site note (Reviewer-2 C2 MED)**: `UserCycleSCRun` and
> `SeqAArch64Memory` are caller-chosen predicates at L1 until `OSWitness`
> instantiates them to the concrete EL0 user-cycle and `SeqAArch64` memory
> definitions and discharges `O-B3a`, `O-B3b`, `O-B3c`, and `O-Linux`.
-/
namespace IsaWitness.Std.MemModel.Conformance

set_option autoImplicit false
@[expose] public section

/-- **Consumer-First W1 Split Theorem (D1631)**:
    Generic chip conformance (`Conforms C Executes`) + L1 T1 (`SinglePE`) +
    explicit named OPEN obligations (`O-B3a`, `O-B3b`, `O-B3c`, `O-Linux`)
    imply sequential single-PE semantics (`SinglePE.Sequential`) and
    `SeqAArch64Memory` for every single-threaded executed run.
    Note: `UserCycleSCRun` and `SeqAArch64Memory` are caller-chosen at L1 until
    `OSWitness` instantiates them. -/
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

end
end IsaWitness.Std.MemModel.Conformance
