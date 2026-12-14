module
public import IsaWitness.Forms.VectorLogical.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! Coalesced ViewQuiet facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section
theorem Forms.VectorLogical.BicImm.viewQuiet_ok :
    Forms.VectorLogical.BicImm.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorLogical.Movi.viewQuiet_ok :
    Forms.VectorLogical.Movi.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorLogical.Bsl.viewQuiet_ok :
    Forms.VectorLogical.Bsl.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorLogical.Not.viewQuiet_ok :
    Forms.VectorLogical.Not.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorLogical.Eor.viewQuiet_ok :
    Forms.VectorLogical.Eor.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorLogical.Mvni.viewQuiet_ok :
    Forms.VectorLogical.Mvni.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorLogical.BicReg.viewQuiet_ok :
    Forms.VectorLogical.BicReg.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorLogical.Orn.viewQuiet_ok :
    Forms.VectorLogical.Orn.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorLogical.Bif.viewQuiet_ok :
    Forms.VectorLogical.Bif.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorLogical.Bit.viewQuiet_ok :
    Forms.VectorLogical.Bit.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorLogical.OrrReg.viewQuiet_ok :
    Forms.VectorLogical.OrrReg.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorLogical.And.viewQuiet_ok :
    Forms.VectorLogical.And.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorLogical.FmovImmediate.viewQuiet_ok :
    Forms.VectorLogical.FmovImmediate.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorLogical.FmovHalfImmediate.viewQuiet_ok :
    Forms.VectorLogical.FmovHalfImmediate.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorLogical.OrrImm.viewQuiet_ok :
    Forms.VectorLogical.OrrImm.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
