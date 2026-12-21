module
public import IsaWitness.ModelIface.Arch.Exception.Defs.IrqTarget
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
import IsaWitness.ModelIface.Arch.Exception.Internal.Irq

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.Fiq` (charter H6: definition-only module;
  the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.Fiq`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 200000

omit hMF in
/-- **Physical FIQ entry (statement).** From a source below EL3 (or with SCR_EL3.FIQ routing to
EL3), the FIQ entry
hands off to `AArch64_TakeException` at the routed level with an FIQ record (syndrome 0) and vector
offset 0x100. -/
def FiqEntryV2 : Prop :=
  ∀ (s : State) (haveEL3 scrFiq el2En tge fmo : Bool),
    (∀ t, Same s t → Keeps (HaveEL 3#2) t haveEL3) → (Register.SCR_EL3.get s.regs).getLsbD 2 =
        scrFiq →
    (∀ t, Same s t → Keeps (EL2Enabled ()) t el2En) →
    (Register.HCR_EL2.get s.regs).getLsbD 27 = tge → (Register.HCR_EL2.get s.regs).getLsbD 3 = fmo →
    (s.regs.PSTATE.EL ≠ 3#2 ∨ (haveEL3 && scrFiq) = true) →
    Lead (AArch64_TakePhysicalFIQException ()) s (fun Y => ∃ rec : ExceptionRecord,
      rec.exceptype = .Exception_FIQ ∧ rec.syndrome = 0 ∧
      Y = AArch64_TakeException (irqTarget haveEL3 scrFiq el2En tge fmo s.regs.PSTATE.EL) rec
          s.regs._PC 0x100)

end IsaWitness.Std.Exception
