/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.BaseDefs

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.SimdAccess
namespace IsaWitness.ModelIface.Step.SysReg.Projected
set_option autoImplicit false

/-- Strong trap premise: `AArch64_SystemAccessTrap` throws `Error_ExceptionTaken` into `E`. -/
def SysTrapExc (W : Footprint) (sX : State) (E : State → Prop) : Prop :=
  ∀ (target : BitVec 2) (ec : Int),
    (target = EL1 ∨ (target = EL2 ∧ SimdAccess.el2At sX.regs = true) ∨ target = EL3) →
    (ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29) →
    ∀ u, ExecInvW W sX u →
      ∃ final, AArch64_SystemAccessTrap target ec u =
        .error (.User (.Error_ExceptionTaken ())) final ∧ E final

/-- `GT` lifted to `SailME Unit Unit` via `SailME.run`. -/
def GTME (W : Footprint) (sX : State) (E : State → Prop) (m : SailME Unit Unit) : Prop :=
  GT W sX E (SailME.run m)

/-- Pure `SailME Unit α` that returns `.ok v` without changing regs, mem, or tags. -/
def PsME (W : Footprint) (sX : State) {α : Type} (m : SailME Unit α) : Prop :=
  ∀ s, ExecInvW W sX s →
    ∃ v t, m s = .ok (.ok v) t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags

/-- Linear sequential block: either returns `()` preserving regs/mem/tags, or terminates with
an allowed Sail error (e.g. `Error_Undefined`, `Error_ExceptionTaken`) into `ExecW`/`E`. -/
def PsOrGTME (W : Footprint) (sX : State) (E : State → Prop) (m : SailME Unit Unit) : Prop :=
  ∀ s, ExecInvW W sX s →
    (∃ t, m s = .ok (.ok ()) t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags) ∨
    (∃ e t, m s = .error (.User e) t ∧
      (IsSEE e || IsUNDEFINED e || IsUNPREDICTABLE e || IsExceptionTaken e) = true ∧
      (if IsExceptionTaken e then E t else Weak W sX t))

end IsaWitness.ModelIface.Step.SysReg.Projected
