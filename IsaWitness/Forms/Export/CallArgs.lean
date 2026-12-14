module
public import IsaWitness.Forms.Table.CallArgs

/-!
# IsaWitness.Forms.Export.CallArgs: `callArgs_ok` over `Export.data` (D869 / D906)

Exports `Export.CallArgs.callArgs_ok` for `Q := @CensusEncQV2` across all 774 forms in
`Export.data`, discharging the `callArgs_ok` field of `Forms.Open` at the S3 V2 call predicate
(without coupling polymorphic `IsaWitness.Forms.Export` to Cycle [F]).
-/

public section
set_option autoImplicit false
namespace IsaWitness.Forms.Export.CallArgs
open IsaWitness.Std IsaWitness.Std.Cycle.Proof

theorem callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    ∀ (f : Form) (d : FormData f), IsaWitness.Forms.Export.data f = some d →
      d.AllProgs (·.CallArgs @CensusEncQV2 (fun _ => True)) :=
  IsaWitness.Forms.Export.callArgs_ok

end IsaWitness.Forms.Export.CallArgs
end
