module
public import IsaWitness.Forms.AddressRelative.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.AddressRelative.Table0`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.AddressRelative.Adrp.viewQuiet_ok :
    Forms.AddressRelative.Adrp.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.AddressRelative.Adr.viewQuiet_ok :
    Forms.AddressRelative.Adr.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
