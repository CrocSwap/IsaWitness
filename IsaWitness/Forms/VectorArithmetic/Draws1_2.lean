module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SuqaddScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SuqaddScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.MlsVector.drawsSafe_ok :
    Forms.VectorArithmetic.MlsVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqxtnScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqxtnScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Sminv.drawsSafe_ok :
    Forms.VectorArithmetic.Sminv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UdotElement.drawsSafe_ok :
    Forms.VectorArithmetic.UdotElement.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SshlVector.drawsSafe_ok :
    Forms.VectorArithmetic.SshlVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrshrunVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqrshrunVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmeqZeroScalar.drawsSafe_ok :
    Forms.VectorArithmetic.CmeqZeroScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Saddlv.drawsSafe_ok :
    Forms.VectorArithmetic.Saddlv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrdmulhVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqrdmulhVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Rev32.drawsSafe_ok :
    Forms.VectorArithmetic.Rev32.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UrshrVector.drawsSafe_ok :
    Forms.VectorArithmetic.UrshrVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
