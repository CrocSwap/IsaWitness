/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Cycle.Internal.L4.EntryNoDataV3
public import IsaWitness.ModelIface.Step.Proof.SveV1.M.Ends
public import IsaWitness.ModelIface.Step.Interface.S3Undef
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat

public section
open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open UserView Leak
set_option autoImplicit false

/-- The exception handler starts after the decoder has failed. The cut is independent
of the number of byte attempts already visible at that point. -/
theorem undefinedEvents [IsaWitness.ModelIface.Step.StepFacts]
    [undef : IsaWitness.ModelIface.Step.S3Undef.Facts] {s t : State}
    {enc : __InstrEnc} {word : BitVec 32}
    (live : CycleExecReady s) (cfg : CycleSynchronousEntryConfig s.regs)
    (handler : execHandler enc word (.Error_Undefined ()) s =
      .error (.User (.Error_ExceptionTaken ())) t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  have a64 : UsingAArch32 () s = .ok false s :=
    Exception.usingAArch32_false s live.1.user.aarch64 (by simp [live.1.user.aa64el0])
  have trapped : ((IsSEE (.Error_Undefined ()) || IsUNDEFINED (.Error_Undefined ())) ||
      IsUNPREDICTABLE (.Error_Undefined ())) = true := rfl
  simp only [execHandler, trapped, ite_true, bind, EStateM.bind, a64,
    Bool.false_eq_true, ite_false] at handler
  obtain ⟨_, _, _, u, _, _, same, ctx, quiet, take, fault, _⟩ :=
    undef.undef_take s live cfg.1 cfg.2.1
  rw [fault] at handler
  cases handler
  obtain ⟨pre, _, rows⟩ :=
    IsaWitness.ModelIface.Step.Cycle.L4.entry_noDataV3 same ctx quiet take
  exact ⟨pre, rows⟩

end IsaWitness.Std.SveV1
