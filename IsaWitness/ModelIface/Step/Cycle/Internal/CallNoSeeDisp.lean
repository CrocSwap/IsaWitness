/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Tools.NoUser

/-!
# Calls never raise `Error_See`: call-vocabulary dispatchers (D989, v10 `S3CallNoSeeDisp`)

Proves `NoUserBut NotSee` for `Exc.run`, `PacOp.run`, `ProfOp.run`, `DebugOp.run`, and
`ModelDefect.run` via `source_no_user`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Tools.NoUser

namespace IsaWitness.ModelIface.Step.CallNoSee
set_option autoImplicit false

public section

/-- Not `Error_See`. -/
@[expose] def NotSee : exception → Prop
  | .Error_See _ => False
  | _ => True

instance (e : exception) : Decidable (NotSee e) := by
  cases e <;> unfold NotSee <;> infer_instance

theorem isSEE_false_of_notSee {e : exception} (h : NotSee e) : IsSEE e = false := by
  cases e <;> first | rfl | exact h.elim

/-! ## Proven dispatchers -/

source_no_user excRun_noSee : fun (e : Exc) => e.run allowing NotSee
source_no_user pacRun_noSee : fun (o : PacOp) => o.run allowing NotSee
source_no_user profRun_noSee : fun (o : ProfOp) => o.run allowing NotSee
source_no_user debugRun_noSee : fun (o : DebugOp) => o.run allowing NotSee
source_no_user defectRun_noSee : fun (o : ModelDefect) => o.run allowing NotSee

end
end IsaWitness.ModelIface.Step.CallNoSee
