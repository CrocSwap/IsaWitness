/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.UndefRetry
public import IsaWitness.Cycle.Proof.User.EntryProjection
public import IsaWitness.ModelIface.Arch.Interface.UserEntryVlow
public import IsaWitness.Cycle.Interface.Kit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release

namespace IsaWitness.Cycle.Proof.User
set_option autoImplicit false

theorem undefined_projection
    [hV : IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hRT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [hU : IsaWitness.ModelIface.Step.S3Undef.Facts]
    {sX s : State} (ready : ExecW sX s)
    (enc : __InstrEnc) (w : BitVec 32) (ex : exception)
    (trapped : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    ∃ t, execHandler enc w ex s = .error (.User (.Error_ExceptionTaken ())) t ∧
      ExceptionOutcomeFrom [] .undefined s t ∧ projRegs t = projRegs s := by
  have phase := ready.1
  have controls := ready.2.1.1
  have hA64 : UsingAArch32 () s = .ok false s :=
    hEod.usingAArch32_run s phase.1.user.aarch64 phase.1.user.aa64el0
  have hTrapped' : ((IsSEE ex || IsUNDEFINED ex) || IsUNPREDICTABLE ex) = true := by
    rw [Bool.or_assoc, trapped, Bool.or_true]
  have hHandler : execHandler enc w ex s = AArch64_UndefinedFault () s := by
    simp only [execHandler, hTrapped', ↓reduceIte, bind, EStateM.bind, hA64, Bool.false_eq_true]
  obtain ⟨el, rec, entry, t, hLv, hTy, hSame, hCtx, hQuiet, hTake, hRun, hEL, hRec, hSpe, hSS⟩ :=
    hU.undef_take s phase controls.1 controls.2.1
  have hRecS := hRT.receipt_transport_nil el rec s.regs._PC 0 hLv s entry t
    phase.1.user.aarch64 hSame.1 hSame.2.1 hSame.2.2.1 hRec
  have he : ExceptionOutcomeFrom [] .undefined s t := by
    unfold ExceptionOutcomeFrom
    exact ⟨el, rec, s.regs._PC, 0, hLv.elim .inl (fun h => .inr (.inl h)),
      by rw [hTy]; rfl, hEL, hRecS, fun h => by rw [hTy] at h; cases h⟩
  refine ⟨t, hHandler.trans hRun, he,
    projRegs_of_retryEntry phase.1.user.el0 phase.1.user.aarch64 he rfl ?_ ?_⟩
  · intro i
    rw [hV.low el rec s.regs._PC 0 entry hCtx hQuiet _ t hTake i, hSame.1]
  · obtain ⟨q, d, -, hret, -⟩ := hRec
    rw [hEL, hret]

end IsaWitness.Cycle.Proof.User
