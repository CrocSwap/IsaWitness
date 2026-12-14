module
public import IsaWitness.Forms.SimdFpPair.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.SimdFpPair.Table0`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.SimdFpPair.StpPost.viewQuiet_ok :
    Forms.SimdFpPair.StpPost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpPair.LdpPost.viewQuiet_ok :
    Forms.SimdFpPair.LdpPost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpPair.LdpOffset.viewQuiet_ok :
    Forms.SimdFpPair.LdpOffset.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpPair.StpPre.viewQuiet_ok :
    Forms.SimdFpPair.StpPre.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpPair.LdpPre.viewQuiet_ok :
    Forms.SimdFpPair.LdpPre.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpPair.Stnp.viewQuiet_ok :
    Forms.SimdFpPair.Stnp.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpPair.StpOffset.viewQuiet_ok :
    Forms.SimdFpPair.StpOffset.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpPair.Ldnp.viewQuiet_ok :
    Forms.SimdFpPair.Ldnp.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
