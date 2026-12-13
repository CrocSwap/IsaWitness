module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.SvcDecode
import IsaWitness.ModelIface.Arch.Exception.Defs.SvcDecode
public import ArmFull

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# IsaWitness.Std.Exception.SvcDecode (L1 hand-down, ct-1 svc-decode-r1)

The receipt-free part of the SVC syscall-kind guard (ct-chain-r7-svc 85c9ded8, Doug-approved
2026-12-03), restated
over the `afterSee` machine of a cycle instead of a spine receipt. Imports L0 (`ArmFull`) only.

* `InstructionPathAt afterSee`: the cycle's own pending-interrupt check returned `false`, so any
exception was
  raised by instruction execution (an IRQ taken at that check leaves ESR stale);
* `cycleA64Word afterSee`: the A64 word this cycle fetched (`svcFetchRun` is a literal prefix of
  `__InstructionExecute` up to and including `__FetchInstr`; `none` off the instruction path, on a
  fetch abort,
  for a non-A64 encoding, or under a pending EDESR);
* `svcWordB afterSee`: that word is an A64 SVC.

surge-program-a's `IsaWitness.Std.Arch.Exception.Internal.Svc` links this to the entry receipt
(`svcWordB → Exc.callSupervisor imm`,
omit hMF in
class SVC, ESR.ISS = imm).

`Machine`, `allPendingClasses` and `ReachesPending` are copies of `ArmCertV1.L1.UserStep`'s (same
bodies, so
definitionally equal), kept here so that this module imports only L0. They give way to the L1 lead's
names when
Exception.Entry lands.
-/

namespace IsaWitness.Std.Exception.SvcDecode

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

set_option autoImplicit false

noncomputable section

/-- PROVED. The instruction path excludes an interrupt taken at the same check (the Sail steps are
  deterministic). -/
theorem instructionPath_excludes_interrupt {afterSee : Machine} (path : InstructionPathAt afterSee)
    {pending taken : Machine} {request : InterruptReq}
    (reached : ReachesPending afterSee pending request)
    (took : TakePendingInterrupts (allPendingClasses request) pending =
      .error (.User (.Error_ExceptionTaken ())) taken) : False := by
  obtain ⟨pending', checked, request', ⟨d', c', h', e1', e2', e3'⟩, quiet⟩ := path
  obtain ⟨d, c, h, e1, e2, e3⟩ := reached
  rw [e1] at e1'
  cases e1'
  rw [e2] at e2'
  cases e2'
  rw [e3] at e3'
  cases e3'
  rw [took] at quiet
  cases quiet

/-- PROVED. The computed test decides `InstructionPathAt`. -/
theorem instructionPathB_iff (afterSee : Machine) :
    instructionPathB afterSee = true ↔ InstructionPathAt afterSee := by
  unfold instructionPathB InstructionPathAt ReachesPending
  constructor
  · intro h
    split at h <;> try contradiction
    rename_i discarded afterChoice e1
    split at h <;> try contradiction
    rename_i afterHalt e2
    split at h <;> try contradiction
    rename_i request pending e3
    split at h <;> try contradiction
    rename_i checked e4
    exact ⟨pending, checked, request, ⟨discarded, afterChoice, afterHalt, e1, e2, e3⟩, e4⟩
  · rintro ⟨pending, checked, request, ⟨discarded, afterChoice, afterHalt, e1, e2, e3⟩, e4⟩
    simp [e1, e2, e3, e4]

/-- PROVED. -/
theorem svcWordB_iff (afterSee : Machine) : svcWordB afterSee = true ↔ ∃ word, SvcWordAt afterSee
    word := by
  unfold svcWordB SvcWordAt
  constructor
  · intro h
    split at h
    · rename_i w hw; exact ⟨w, hw, h⟩
    · cases h
  · rintro ⟨w, hw, hs⟩
    rw [hw]; exact hs

/-- PROVED. A fetched word implies the instruction path. -/
theorem instructionPathB_of_cycleA64Word {afterSee : Machine} {w : BitVec 32}
    (h : cycleA64Word afterSee = some w) : instructionPathB afterSee = true := by
  unfold cycleA64Word at h
  split at h <;> try contradiction
  rename_i discarded afterChoice e1
  split at h <;> try contradiction
  rename_i afterHalt e2
  split at h <;> try contradiction
  rename_i request pending e3
  split at h <;> try contradiction
  rename_i checked e4
  simp [instructionPathB, e1, e2, e3, e4]

/-- PROVED. An SVC word implies the instruction path. -/
theorem instructionPath_of_svcWordB {afterSee : Machine} (h : svcWordB afterSee = true) :
    InstructionPathAt afterSee := by
  obtain ⟨w, hw, _⟩ := (svcWordB_iff afterSee).1 h
  exact (instructionPathB_iff afterSee).1 (instructionPathB_of_cycleA64Word hw)

/-- PROVED (sanity). `svc #0` is an SVC word; `hvc #0`, `brk #0` and `nop` are not. -/
theorem isSvcWord_examples : IsSvcWord 0xd4000001#32 = true ∧ IsSvcWord 0xd4000002#32 = false ∧
    IsSvcWord 0xd4200000#32 = false ∧ IsSvcWord 0xd503201f#32 = false := by decide

end

end IsaWitness.Std.Exception.SvcDecode
