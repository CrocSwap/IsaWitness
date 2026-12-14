/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BtiNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchTargetNoME

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- Use the exact BTI split to exclude SError from the outer decoder. No
exception-entry liveness hypothesis is needed for this outcome classification. -/
theorem noSError_a64_bti_at {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {sites : List Nat}
    (x : F) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (nonReset : BttNotReset s.regs)
    (dispatch : (__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (encode x) : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x)
        (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}))
    (ordinary :
      let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
      (featureAt after.regs .FEAT_BTI = false ∨ btiFault after = false) →
      AvoidsSErrorAt (body x) after ∧ NoSee (body x after)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
  let decode := __DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (encode x)
  have regs : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have user : Debug.UserCtx after := by
    obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := Debug.UserCtx.of_ready ready
    constructor <;> rw [regs]
    all_goals assumption
  have branch : BttNotReset after.regs := by rw [regs]; exact nonReset
  have checked : AvoidsSErrorAt decode s ∧ NoSee (decode s) := by
    rcases decodeA64_bti_outcome_at x s ready dispatch with ⟨ordinaryGuard, result⟩ | ⟨_, _, result⟩
    · have actual : decode s = body x after := result
      refine ⟨?_, by rw [actual]; exact (ordinary ordinaryGuard).2⟩
      intro value final failed
      exact (ordinary ordinaryGuard).1 value final (actual.symm.trans failed)
    · let entry := AArch64_BranchTargetException (pcBits after)
      have actual : decode s = EStateM.bind entry (fun _ => body x) after := result
      have classified := branchTargetException_noSee (pcBits after) after user branch
      have safe := branchTargetException_noSError (pcBits after) after user branch
      have terminal : ∀ value final, entry after ≠ .ok value final := by
        intro value final
        obtain ⟨_, before, ⟨record, _, rfl⟩, _, handoff⟩ :=
          Exception.branchTargetException_handoff (pcBits after) after user.el0
            user.noAArch32Above.2.2
        intro normal
        have entered := handoff.symm.trans normal
        exact takeException_noOk _ record after.regs._PC 0 before value final entered
      have entryResult : decode s = entry after := by
        rw [actual, EStateM.bind]
        cases observed : entry after with
        | ok value final => exact False.elim (terminal value final observed)
        | error err final => rfl
      refine ⟨?_, by rw [entryResult]; exact classified⟩
      intro value final failed
      exact safe value final (entryResult.symm.trans failed)
  have actual := decodeExecute_eq_of_noSee (encode x) s off checked.2
  intro value final failed
  exact checked.1 value final (actual.symm.trans failed)

end IsaWitness.Std.UserView.Decode
end
