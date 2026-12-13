/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.FetchCongr.S2
public import IsaWitness.ModelIface.Arch.Translate.Internal.IgpCongr
public import IsaWitness.ModelIface.Arch.Translate.Internal.IgpCongr.OpenInst
public import IsaWitness.ModelIface.Arch.Interface.Open.FetchCongr

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Translate.IgpCongr

namespace IsaWitness.Std.UserView.FetchCongrProof

private theorem cfgAt_of_wkeep {R : RegisterRef Regs Bool}
    (hTlb : ∀ b r, Register.__tlb_enabled.get (R.set b r) = Register.__tlb_enabled.get r)
    (hTcr1 : ∀ b r, Register.TCR_EL1.get (R.set b r) = Register.TCR_EL1.get r)
    (hTcr2 : ∀ b r, Register.TCR_EL2.get (R.set b r) = Register.TCR_EL2.get r)
    (hRegime : ∀ x, WKeep R (TranslationRegime x))
    (hS1En : ∀ x y, WKeep R (AArch64_S1Enabled x y))
    (hEL2 : ∀ x, WKeep R (EL2Enabled x))
    (hRME : ∀ x, WKeep R (HaveRME x))
    (hWP : ∀ x y z, WKeep R (AArch64_GetS1TTWParams x y z))
    (hTG : ∀ x, WKeep R (AArch64_HaveS1TG x))
    (hPOE : ∀ x y, WKeep R (AArch64_S1E0POEnabled x y))
    (hMin : ∀ w x y z, WKeep R (AArch64_S1MinTxSZ w x y z))
    (hMax : ∀ x, WKeep R (AArch64_MaxTxSZ x))
    (hMair : ∀ x y, WKeep R (S1ConstrainUnpredictableRESMAIR x y))
    (hEpd : ∀ x y, WKeep R (AArch64_S1EPD x y))
    (hTtbr : ∀ x y, WKeep R (AArch64_S1TTBR x y))
    (hLpa : ∀ x, WKeep R (Have52BitPAExt x))
    (hPaMax : ∀ x, WKeep R (AArch64_PAMax x))
    (hOa : ∀ x y z, WKeep R (AArch64_PhysicalAddressSize x y z))
    (hDc : ∀ x, WKeep R (AArch64_S1DCacheEnabled x))
    (hIc : ∀ x, WKeep R (AArch64_S1ICacheEnabled x))
    (hImp : ∀ x, WKeep R (__IMPDEF_boolean x))
    (hNt : WKeep R (AArch64_BlocknTFaults 0#1 (BitVec.ofNat 64 (1 <<< 16))))
    (s : State) (b : Bool) (va : BitVec 64) :
    cfgAt (W R b s) va = cfgAt s va := by
  unfold cfgAt
  have rw1 : ∀ {α : Type} (p : SailM α), WKeep R p → runVal p (W R b s) = runVal p s :=
    fun _ hp => runVal_write hp b s
  simp only [
    rw1 _ (hRegime _), rw1 _ (hS1En _ _), rw1 _ (hEL2 _), rw1 _ (hRME _),
    rw1 _ (hWP _ _ _), rw1 _ (hTG _), rw1 _ (hPOE _ _), rw1 _ (hMin _ _ _ _),
    rw1 _ (hMax _), rw1 _ (hMair _ _), rw1 _ (hEpd _ _), rw1 _ (hTtbr _ _),
    rw1 _ (hLpa _), rw1 _ (hPaMax _), rw1 _ (hOa _ _ _), rw1 _ (hDc _),
    rw1 _ (hIc _), rw1 _ (hImp _), rw1 _ hNt]; simp only [W, hTlb, hTcr1, hTcr2]

theorem cfgAt_Igp (s : State) (b : Bool) (va : BitVec 64) :
    cfgAt (W Register.InGuardedPage b s) va = cfgAt s va :=
  cfgAt_of_wkeep (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => (IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.TranslationRegime _))
    (fun _ _ => (IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_S1Enabled _ _))
    (fun _ => (IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.EL2Enabled _))
    (fun _ => (IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.HaveRME _))
    (fun _ _ _ => (IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _))
    (fun _ => (IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_HaveS1TG _))
    (fun _ _ => (IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_S1E0POEnabled _ _))
    (fun _ _ _ _ => (IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _ _ _))
    (fun _ => (IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_MaxTxSZ _))
    (fun _ _ =>
      (IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _))
    (fun _ _ => (IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_S1EPD _ _))
    (fun _ _ => (IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_S1TTBR _ _))
    (fun _ => (IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.Have52BitPAExt _))
    (fun _ => (IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_PAMax _))
    (fun _ _ _ =>
      (IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _))
    (fun _ => (IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_S1DCacheEnabled _))
    (fun _ => (IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_S1ICacheEnabled _))
    (fun _ => (IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.__IMPDEF_boolean _))
    ((IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_BlocknTFaults _ _))
    s b va

theorem cfgAt_Btype (s : State) (b : Bool) (va : BitVec 64) :
    cfgAt (W Register.BTypeCompatible b s) va = cfgAt s va :=
  cfgAt_of_wkeep (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.TranslationRegime _)).1)
    (fun _ _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_S1Enabled _ _)).1)
    (fun _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.EL2Enabled _)).1)
    (fun _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.HaveRME _)).1)
    (fun _ _ _ =>
      ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _)).1)
    (fun _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_HaveS1TG _)).1)
    (fun _ _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_S1E0POEnabled _ _)).1)
    (fun _ _ _ _ =>
      ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _ _ _)).1)
    (fun _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_MaxTxSZ _)).1)
    (fun _ _ =>
      ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)).1)
    (fun _ _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_S1EPD _ _)).1)
    (fun _ _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_S1TTBR _ _)).1)
    (fun _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.Have52BitPAExt _)).1)
    (fun _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_PAMax _)).1)
    (fun _ _ _ =>
      ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _)).1)
    (fun _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_S1DCacheEnabled _)).1)
    (fun _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_S1ICacheEnabled _)).1)
    (fun _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.__IMPDEF_boolean _)).1)
    (((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_BlocknTFaults _ _)).1)
    s b va

theorem cfgAt_Step (s : State) (b : Bool) (va : BitVec 64) :
    cfgAt (W Register.__InstructionStep b s) va = cfgAt s va :=
  cfgAt_of_wkeep (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.TranslationRegime _)).2)
    (fun _ _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_S1Enabled _ _)).2)
    (fun _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.EL2Enabled _)).2)
    (fun _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.HaveRME _)).2)
    (fun _ _ _ =>
      ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _)).2)
    (fun _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_HaveS1TG _)).2)
    (fun _ _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_S1E0POEnabled _ _)).2)
    (fun _ _ _ _ =>
      ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _ _ _)).2)
    (fun _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_MaxTxSZ _)).2)
    (fun _ _ =>
      ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)).2)
    (fun _ _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_S1EPD _ _)).2)
    (fun _ _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_S1TTBR _ _)).2)
    (fun _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.Have52BitPAExt _)).2)
    (fun _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_PAMax _)).2)
    (fun _ _ _ =>
      ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _)).2)
    (fun _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_S1DCacheEnabled _)).2)
    (fun _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_S1ICacheEnabled _)).2)
    (fun _ => ((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.__IMPDEF_boolean _)).2)
    (((FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_BlocknTFaults _ _)).2)
    s b va

instance instFetchCongrOpen :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open where
  cfgAt_Btype := cfgAt_Btype
  cfgAt_Step := cfgAt_Step
  cfgAt_Igp := cfgAt_Igp
  keep_AArch64_S1Enabled x0 x1 :=
    (FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_S1Enabled x0 x1)
  keep_CurrentSecurityState x0 :=
    (FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.CurrentSecurityState x0)
  keep_AArch64_GenerateDebugExceptions x0 :=
    (FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions x0)
  keep_HaltOnBreakpointOrWatchpoint x0 :=
    (FetchKeep.iff _).1 (FetchKeepAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint x0)

end IsaWitness.Std.UserView.FetchCongrProof
