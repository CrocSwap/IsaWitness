module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.Fiq

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.IntEntries` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.IntEntries`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 400000

omit hMF in
/-- The routed level of a physical SError taken from EL0. -/
def serrorTarget0 (haveEL3 scrEa el2En tge inHost amo : Bool) : BitVec 2 :=
  if haveEL3 && scrEa then 3#2 else if el2En && (tge || (!inHost && amo)) then 2#2 else 1#2

omit hMF in
def PSErrorEntry0 : Prop :=
  ∀ (s : State) (esb haveEL3 scrEa el2En tge inHost amo : Bool), s.regs.PSTATE.EL = 0#2 →
    (∀ t, Same s t → Keeps (HaveEL 3#2) t haveEL3) → (Register.SCR_EL3.get s.regs).getLsbD 3 = scrEa
        →
    (∀ t, Same s t → Keeps (EL2Enabled ()) t el2En) →
    (Register.HCR_EL2.get s.regs).getLsbD 27 = tge → (Register.HCR_EL2.get s.regs).getLsbD 5 = amo →
    (∀ t, Same s t → Keeps (IsInHost ()) t inHost) →
    (∀ t, Same s t → ∃ v, Keeps (AArch64_PhysicalSErrorSyndrome esb) t v) →
    (∀ t, Same s t → ∃ v, Keeps (IsSErrorEdgeTriggered ()) t v) →
    Lead (AArch64_TakePhysicalSErrorException esb) s (fun Y => ∃ rec : ExceptionRecord,
      rec.exceptype = .Exception_SError ∧
      Y = AArch64_TakeException (serrorTarget0 haveEL3 scrEa el2En tge inHost amo) rec s.regs._PC
          0x180)

omit hMF in
def VirqEntry : Prop :=
  ∀ (s : State), (s.regs.PSTATE.EL = 0#2 ∨ s.regs.PSTATE.EL = 1#2) →
    (∀ t, Same s t → Keeps (EL2Enabled ()) t true) →
    (Register.HCR_EL2.get s.regs).getLsbD 27 = false → (Register.HCR_EL2.get s.regs).getLsbD 4 =
        true →
    Lead (AArch64_TakeVirtualIRQException ()) s (fun Y => ∃ rec : ExceptionRecord,
      rec.exceptype = .Exception_IRQ ∧ rec.syndrome = 0 ∧ Y = AArch64_TakeException 1#2 rec
          s.regs._PC 0x80)

omit hMF in
def VfiqEntry : Prop :=
  ∀ (s : State), (s.regs.PSTATE.EL = 0#2 ∨ s.regs.PSTATE.EL = 1#2) →
    (∀ t, Same s t → Keeps (EL2Enabled ()) t true) →
    (Register.HCR_EL2.get s.regs).getLsbD 27 = false → (Register.HCR_EL2.get s.regs).getLsbD 3 =
        true →
    Lead (AArch64_TakeVirtualFIQException ()) s (fun Y => ∃ rec : ExceptionRecord,
      rec.exceptype = .Exception_FIQ ∧ rec.syndrome = 0 ∧ Y = AArch64_TakeException 1#2 rec
          s.regs._PC 0x100)

omit hMF in
/-- **Virtual SError entry (statement).** From EL0 with EL2 enabled, HCR_EL2.TGE = 0 and HCR_EL2.AMO
= 1, the virtual
SError entry hands off to clearing the pending virtual SError and `AArch64_TakeException` at EL1
with an SError
record and vector offset 0x180. -/
def VseEntry0 : Prop :=
  ∀ (s : State) (ras : Bool), s.regs.PSTATE.EL = 0#2 →
    (∀ t, Same s t → Keeps (EL2Enabled ()) t true) →
    (Register.HCR_EL2.get s.regs).getLsbD 27 = false → (Register.HCR_EL2.get s.regs).getLsbD 5 =
        true →
    (∀ t, Same s t → Keeps (HaveRASExt ()) t ras) →
    Lead (AArch64_TakeVirtualSErrorException ()) s (fun Y => ∃ rec : ExceptionRecord,
      rec.exceptype = .Exception_SError ∧
      Y = (do ClearPendingVirtualSError (); AArch64_TakeException 1#2 rec s.regs._PC 0x180))

end IsaWitness.Std.Exception
