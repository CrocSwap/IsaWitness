/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.P.Model.Run
public import IsaWitness.ModelIface.Core.P.Kit.BtiEffects

/-!
# `ModelIface.Core.Export.CardProg`: program facts the instruction cards cite

Each theorem has the statement of the named internal theorem (`type_of%`) and
is proved by it: how a program's first call and its end run, and that a write
bound may be widened.
-/

public section
namespace IsaWitness.ModelIface.Core.Export.CardProg
set_option autoImplicit false

theorem run_call : type_of% @IsaWitness.Std.Prog.run_call := @IsaWitness.Std.Prog.run_call

theorem run_done : type_of% @IsaWitness.Std.Prog.run_done := @IsaWitness.Std.Prog.run_done

theorem writes_mono :
    type_of% @IsaWitness.Std.BtiStep.writes_mono :=
  @IsaWitness.Std.BtiStep.writes_mono

end IsaWitness.ModelIface.Core.Export.CardProg
end
