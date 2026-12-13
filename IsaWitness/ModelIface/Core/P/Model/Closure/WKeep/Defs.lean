/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.P.Model.Closure.RL
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.Defs.Tactic

@[expose] public noncomputable section

/-!
# Programs that commute with one register write

`WKeep R p`: running `p` after writing `v` to register `R` is running `p` and then writing `v`:
`p (W R v s) = mapFin (W R v) (p s)` for every `v` and `s`, where `W R v s := { s with regs := R.set v s.regs }`.
So `p` never reads `R` and never writes anything the write to `R` overlaps. Value, exception and every other
state field agree, draws included: the write leaves `choiceState` / `choiceOcc` alone, so draws see the same
labels and the same oracle state.

`WKeep R` is `ClosedRL (sameRegs R)` (`wClosed`): a register read needs `r.get` to agree across the write, a
register write `r := x` needs `R.set v` and `r.set x` to commute. Both side conditions are closed per register by
`reg_read_eq` (definitional unfolding / bank-map laws). The generator therefore proves `WKeep R` for whole call
graphs from the code, callees first and memoised, with no decision-tree drive.

Usage (one constant per written register, since `#prop_gen` keys lemmas by the property's name):

    write_keep IgpKeep : Register.InGuardedPage       -- defines `IgpKeep`, `IgpKeep.closed`, macro-free
    #prop_gen ArmFull.Functions.AArch64_GetS1TTWParams IgpKeep IgpKeepAuto by write_keep_tac IgpKeep IgpKeepAuto

and then `WKeep.okVal_eq _ ((IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_GetS1TTWParams r ss va)) v s :
okVal (AArch64_GetS1TTWParams r ss va (W R v s)) = okVal (AArch64_GetS1TTWParams r ss va s)`
(`okVal (m s)` is `Translate.Equiv.runVal m s` by definition).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

set_option Elab.async false

namespace IsaWitness.Std.Kit.Closure.WKeep
set_option autoImplicit false

open IsaWitness.Std.Kit.Closure (St M)
open IsaWitness.Std.Kit.Closure.RL (ClosedRL)





section
variable {τ : Type} (R : RegisterRef Regs τ)

end


end IsaWitness.Std.Kit.Closure.WKeep
