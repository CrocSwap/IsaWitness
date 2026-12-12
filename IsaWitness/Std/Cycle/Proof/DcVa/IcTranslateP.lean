/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.DcVa.DcOutcomeP
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGDefs

/-! # The IC translate-then-abort join in the census shape (SysInstrErrors item 6)

`ge_icTranslate_bind2P`: the SailME (early-return) form of `g_dcTranslate_bind2P` at an IC descriptor, for
`AArch64_IC__1`, under `DcTranslateContractP`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen.DcVa
open IsaWitness.Std.Cycle.Proof.DcVa
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

theorem ge_icTranslate_bind2P {Is : State → Prop} {ε β : Type} (hc : DcTranslateContractP W sX)
    (cr : CacheRecord) (va : BitVec 64) (size : Int) {K : AddressDescriptor → SailME ε β}
    (hok : ∀ md, IsFault md = false →
      GE (ExecInvP W sX) Is (fun v => projRegs v = projRegs sX) (TakenRegs sX) (K md))
    (hfault : ∀ md, IsFault md = true → ∃ (r : BitVec 64) (f : Unit → SailME ε β),
      K md = (monadLift (AArch64_Abort r md.fault) : SailME ε Unit) >>= f) :
    GE (ExecInvP W sX) Is (fun v => projRegs v = projRegs sX) (TakenRegs sX)
      ((monadLift (CreateAccDescIC cr) : SailME ε AccessDescriptor) >>= fun acc =>
        (monadLift (AArch64_TranslateAddress va acc true size) : SailME ε AddressDescriptor) >>= K) := by
  intro u hu
  obtain ⟨ad, u', hrun, hregs, hok', hf⟩ := hc.2 cr va size u hu.1
  have hbind : (CreateAccDescIC cr >>= fun acc => AArch64_TranslateAddress va acc true size) u =
      EStateM.bind (CreateAccDescIC cr) (fun acc => AArch64_TranslateAddress va acc true size) u := rfl
  show RunOK2E Is (fun v => projRegs v = projRegs sX) (TakenRegs sX)
    (EStateM.bind (EStateM.map Except.ok (CreateAccDescIC cr)) (ExceptT.bindCont _) u)
  simp only [EStateM.bind, EStateM.map]
  cases h1 : CreateAccDescIC cr u with
  | error e t =>
    rw [hbind] at hrun; simp only [EStateM.bind, h1] at hrun; cases hrun
  | ok acc u1 =>
    show RunOK2E Is (fun v => projRegs v = projRegs sX) (TakenRegs sX)
      (EStateM.bind (EStateM.map Except.ok (AArch64_TranslateAddress va acc true size)) (ExceptT.bindCont _) u1)
    simp only [EStateM.bind, EStateM.map]
    cases h2 : AArch64_TranslateAddress va acc true size u1 with
    | error e t =>
      rw [hbind] at hrun; simp only [EStateM.bind, h1, h2] at hrun; cases hrun
    | ok ad' u'' =>
      rw [hbind] at hrun; simp only [EStateM.bind, h1, h2] at hrun
      cases hrun
      show RunOK2E Is (fun v => projRegs v = projRegs sX) (TakenRegs sX) (ExceptT.run (K ad) u')
      cases hF : IsFault ad
      · exact hok ad hF u' (execInvP_of_regs hu (hok' hF) hregs)
      · obtain ⟨shape, data⟩ := hf hF
        obtain ⟨r, f, hK⟩ := hfault ad hF
        obtain ⟨final, hab, hdone⟩ := dcAbort_takenRegs hu r ad.fault shape data hregs
        rw [hK]
        show RunOK2E Is (fun v => projRegs v = projRegs sX) (TakenRegs sX)
          (EStateM.bind (EStateM.map Except.ok (AArch64_Abort r ad.fault)) (ExceptT.bindCont f) u')
        simp only [EStateM.bind, EStateM.map, hab]
        exact ⟨by simp [AllowedExc, IsExceptionTaken], by simpa [IsExceptionTaken] using hdone⟩

end

end IsaWitness.Std.Cycle.Proof.SysGen.DcVa
