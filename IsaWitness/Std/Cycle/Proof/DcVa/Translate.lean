module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenArmPS
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import IsaWitness.Std.Model.Agree
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall
import IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Proof.S3RctxStep
import all IsaWitness.Std.Cycle.Proof.S3EsbStep
import all IsaWitness.Std.Model.Regime
import IsaWitness.Std.Model.EndOfDecode
import IsaWitness.Std.Arch.Exception.Internal.Run

public import IsaWitness.Std.Cycle.Proof.DcVa.Defs

/-! # The DC/IC translation contract at its bind sites (decision 194): fault outcomes become the data abort -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Regime

open IsaWitness.Std.Cycle.Proof.DcVa

namespace IsaWitness.Std.Cycle.Proof.SysGen.DcVa
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

/-- `DcTranslateContract` at a DC descriptor, for any continuation `K` of the translation: on a non-faulting result
`K` keeps the invariant; on a faulting one `K` starts with the data abort (the model's `if IsFault … then
AArch64_Abort …` join). -/
theorem g_dcTranslate_bind2 {Is : State → Prop} {β : Type} (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hc : DcTranslateContract W sX) (cr : CacheRecord) (va : BitVec 64) (size : Int)
    {K : AddressDescriptor → SailM β}
    (hok : ∀ md, IsFault md = false → G (ExecInvW W sX) Is (ExecW sX) (ExcTakenDone W sX) (K md))
    (hfault : ∀ md, IsFault md = true → ∃ (r : BitVec 64) (f : Unit → SailM β), K md = AArch64_Abort r md.fault >>= f) :
    G (ExecInvW W sX) Is (ExecW sX) (ExcTakenDone W sX)
      (CreateAccDescDC cr >>= fun acc => AArch64_TranslateAddress va acc true size >>= K) := by
  rw [show (CreateAccDescDC cr >>= fun acc => AArch64_TranslateAddress va acc true size >>= K) =
    ((CreateAccDescDC cr >>= fun acc => AArch64_TranslateAddress va acc true size) >>= K) from (bind_assoc _ _ _).symm]
  intro u hu
  obtain ⟨hO, hE⟩ := hc.1 cr va size u hu
  show RunOK2 Is (ExecW sX) (ExcTakenDone W sX) (EStateM.bind (CreateAccDescDC cr >>= fun acc =>
    AArch64_TranslateAddress va acc true size) K u)
  simp only [EStateM.bind]
  generalize (CreateAccDescDC cr >>= fun acc => AArch64_TranslateAddress va acc true size) u = r at hO hE ⊢
  rcases r with ⟨ad, u'⟩ | ⟨e, u'⟩
  · obtain ⟨hok', hf⟩ := hO ad u' rfl
    show RunOK2 Is (ExecW sX) (ExcTakenDone W sX) (K ad u')
    cases hF : IsFault ad
    · exact hok ad hF u' (hok' hF)
    · obtain ⟨shape, data, hregs, htags, hInv⟩ := hf hF
      obtain ⟨r, f, hK⟩ := hfault ad hF
      obtain ⟨final, hab, hdone⟩ := dataAbort_entry_inv hW ha64 hu r ad.fault.access data ad.fault u' shape rfl
        hregs htags hInv
      rw [hK]
      show RunOK2 Is (ExecW sX) (ExcTakenDone W sX) (EStateM.bind (AArch64_Abort r ad.fault) _ u')
      simp only [EStateM.bind, hab]
      exact (runOK2_user (.Error_ExceptionTaken ()) final).2
        ⟨by simp [AllowedExc, IsExceptionTaken], by simpa [IsExceptionTaken] using ⟨.dataAbort, hdone.1, hdone.2⟩⟩
  · have h := hE e u' rfl
    cases e <;> exact h

/-- The SailME (early-return) form at an IC descriptor, for `AArch64_IC__1`. -/
theorem ge_icTranslate_bind2 {Is : State → Prop} {ε β : Type} (hW : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hc : DcTranslateContract W sX) (cr : CacheRecord) (va : BitVec 64)
    (size : Int) {K : AddressDescriptor → SailME ε β}
    (hok : ∀ md, IsFault md = false → GE (ExecInvW W sX) Is (ExecW sX) (ExcTakenDone W sX) (K md))
    (hfault : ∀ md, IsFault md = true → ∃ (r : BitVec 64) (f : Unit → SailME ε β),
      K md = (monadLift (AArch64_Abort r md.fault) : SailME ε Unit) >>= f) :
    GE (ExecInvW W sX) Is (ExecW sX) (ExcTakenDone W sX)
      ((monadLift (CreateAccDescIC cr) : SailME ε AccessDescriptor) >>= fun acc =>
        (monadLift (AArch64_TranslateAddress va acc true size) : SailME ε AddressDescriptor) >>= K) := by
  intro u hu
  obtain ⟨hO, hE⟩ := hc.2 cr va size u hu
  have hbind : (CreateAccDescIC cr >>= fun acc => AArch64_TranslateAddress va acc true size) u =
      EStateM.bind (CreateAccDescIC cr) (fun acc => AArch64_TranslateAddress va acc true size) u := rfl
  show RunOK2E Is (ExecW sX) (ExcTakenDone W sX)
    (EStateM.bind (EStateM.map Except.ok (CreateAccDescIC cr)) (ExceptT.bindCont _) u)
  simp only [EStateM.bind, EStateM.map]
  cases h1 : CreateAccDescIC cr u with
  | error e t =>
    have h := hE e t (by rw [hbind]; simp only [EStateM.bind, h1])
    cases e <;> exact h
  | ok acc u1 =>
    show RunOK2E Is (ExecW sX) (ExcTakenDone W sX)
      (EStateM.bind (EStateM.map Except.ok (AArch64_TranslateAddress va acc true size)) (ExceptT.bindCont _) u1)
    simp only [EStateM.bind, EStateM.map]
    cases h2 : AArch64_TranslateAddress va acc true size u1 with
    | error e t =>
      have h := hE e t (by rw [hbind]; simp only [EStateM.bind, h1, h2])
      cases e <;> exact h
    | ok ad u' =>
      obtain ⟨hok', hf⟩ := hO ad u' (by rw [hbind]; simp only [EStateM.bind, h1, h2])
      show RunOK2E Is (ExecW sX) (ExcTakenDone W sX) (ExceptT.run (K ad) u')
      cases hF : IsFault ad
      · exact hok ad hF u' (hok' hF)
      · obtain ⟨shape, data, hregs, htags, hInv⟩ := hf hF
        obtain ⟨r, f, hK⟩ := hfault ad hF
        obtain ⟨final, hab, hdone⟩ := dataAbort_entry_inv hW ha64 hu r ad.fault.access data ad.fault u' shape rfl
          hregs htags hInv
        rw [hK]
        show RunOK2E Is (ExecW sX) (ExcTakenDone W sX)
          (EStateM.bind (EStateM.map Except.ok (AArch64_Abort r ad.fault)) (ExceptT.bindCont f) u')
        simp only [EStateM.bind, EStateM.map, hab]
        exact ⟨by simp [AllowedExc, IsExceptionTaken], by simpa [IsExceptionTaken] using ⟨.dataAbort, hdone.1, hdone.2⟩⟩


open IsaWitness.Std.Cycle in

end

end IsaWitness.Std.Cycle.Proof.SysGen.DcVa
