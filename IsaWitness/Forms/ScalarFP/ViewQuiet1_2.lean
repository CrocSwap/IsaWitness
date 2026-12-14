module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table1`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.ScalarFP.FcvtasFullScalar.viewQuiet_ok :
    Forms.ScalarFP.FcvtasFullScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FcvtnuFullVector.viewQuiet_ok :
    Forms.ScalarFP.FcvtnuFullVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FcvtpsFullScalar.viewQuiet_ok :
    Forms.ScalarFP.FcvtpsFullScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FcvtnuHalfScalar.viewQuiet_ok :
    Forms.ScalarFP.FcvtnuHalfScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintA.viewQuiet_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintA.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.Fadd.viewQuiet_ok :
    Forms.ScalarFP.Fadd.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.viewQuiet_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FcvtmuFullScalar.viewQuiet_ok :
    Forms.ScalarFP.FcvtmuFullScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZVector.viewQuiet_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.viewQuiet_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmul.viewQuiet_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmul.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.Fmov.viewQuiet_ok :
    Forms.ScalarFP.Fmov.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
