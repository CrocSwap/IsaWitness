module
public import IsaWitness.Forms.AddSubCarry.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.AddSubCarry.Table0`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.AddSubCarry.Adcs.viewQuiet_ok :
    Forms.AddSubCarry.Adcs.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.AddSubCarry.Adc.viewQuiet_ok :
    Forms.AddSubCarry.Adc.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.AddSubCarry.Sbcs.viewQuiet_ok :
    Forms.AddSubCarry.Sbcs.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.AddSubCarry.Sbc.viewQuiet_ok :
    Forms.AddSubCarry.Sbc.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
