/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Abt
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Svc

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E2 v2: the data-abort hand-off. Supersedes `DataAbortEntry` (v1), which was false as stated:
`AArch64_AbortSyndrome` runs after the draws at sites 871-873 and draws itself (`ExceptionSyndrome`,
site 721 and
UNKNOWN fields), so the record is not a `Query` at the pre-state; and the model emits
`take_exception (some fault)`
between the syndrome and the entry. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false


omit hMF in
/-- **E2 v2 (statement).** Every query is assumed at all register-equal states (the model evaluates
them after
draws). The hand-off is: `take_exception (some fault)`, then entry at the routed level with the
abort
syndrome computed at a register-equal state, return address `PC`, offset 0. -/
def DataAbortEntryV2 : Prop :=
  ∀ (va : BitVec 64) (fault : FaultRecord) (s : State) (el2En s2 rme : Bool),
    fault.gpcf.gpf = .GPCF_None →
    (s.regs.PSTATE.EL = 0#2 ∨ s.regs.PSTATE.EL = 1#2) →
    (∀ t, Same s t → Keeps (IsExternalAbort__1 fault) t false) →
    (∀ t, Same s t → Keeps (HaveNV2Ext ()) t false) →
    (∀ t, Same s t → Keeps (HaveRME ()) t rme) →
    (∀ t, Same s t → Keeps (EL2Enabled ()) t el2En) →
    (∀ t, Same s t → Keeps (IsSecondStage fault) t s2) →
    Lead (AArch64_DataAbort va fault) s (fun Y => ∃ (rec : ExceptionRecord) (u : State),
      Same s u ∧ Keeps (AArch64_AbortSyndrome .Exception_DataAbort fault va
        (abortTarget el2En ((Register.HCR_EL2.get s.regs).getLsbD 27) s2)) u rec ∧
      Y = (take_exception (some fault) >>= fun _ =>
        AArch64_TakeException (abortTarget el2En ((Register.HCR_EL2.get s.regs).getLsbD 27) s2) rec
            s.regs._PC 0))

end IsaWitness.Std.Exception

namespace IsaWitness.Std.Exception
set_option autoImplicit false

omit hMF in
/-- **E3 v2 (statement).** Supersedes `IrqEntry` (v1), which was false at EL3 when the IRQ is not
routed to EL3
(`irqTarget` gave EL3, but the model fails `assert (EL == EL0 || EL == EL1)`): the premise below
excludes it.
Queries are assumed at register-equal states, as in E2 v2. -/
def IrqEntryV2 : Prop :=
  ∀ (s : State) (haveEL3 scrIrq el2En tge imo : Bool),
    (∀ t, Same s t → Keeps (HaveEL 3#2) t haveEL3) → (Register.SCR_EL3.get s.regs).getLsbD 1 =
        scrIrq →
    (∀ t, Same s t → Keeps (EL2Enabled ()) t el2En) →
    (Register.HCR_EL2.get s.regs).getLsbD 27 = tge → (Register.HCR_EL2.get s.regs).getLsbD 4 = imo →
    (s.regs.PSTATE.EL ≠ 3#2 ∨ (haveEL3 && scrIrq) = true) →
    Lead (AArch64_TakePhysicalIRQException ()) s (fun Y => ∃ rec : ExceptionRecord,
      rec.exceptype = .Exception_IRQ ∧ rec.syndrome = 0 ∧
      Y = AArch64_TakeException (irqTarget haveEL3 scrIrq el2En tge imo s.regs.PSTATE.EL) rec
          s.regs._PC 0x80)

end IsaWitness.Std.Exception
