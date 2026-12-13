module
public import IsaWitness.Forms.Table.ViewQuiet

/-!
# IsaWitness.Forms.Export.ViewQuiet: `viewQuiet_ok` over `Export.data` (D869)

Exports `Export.viewQuiet_ok` for `V := (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm)`
across all 774 forms in `Export.data`, discharging the `viewQuiet_ok` field of `Forms.Open` at the
S3 V2 view predicate (without coupling polymorphic `IsaWitness.Forms.Export` to Cycle [F]).
-/

public section
set_option autoImplicit false
namespace IsaWitness.Forms.Export.ViewQuiet
open IsaWitness.Std IsaWitness.Std.Cycle.Proof

theorem viewQuiet_ok : ∀ (f : Form) (d : FormData f), IsaWitness.Forms.Export.data f = some d →
    d.AllProgs (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) :=
  IsaWitness.Forms.Export.viewQuiet_ok

end IsaWitness.Forms.Export.ViewQuiet
end
