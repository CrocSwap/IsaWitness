module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Frames
import IsaWitness.ModelIface.Core.P.Frames
import IsaWitness.ModelIface.Core.P.Kit.GprResult
import IsaWitness.ModelIface.Core.P.Kit.SimdReg
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Single
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFP
import IsaWitness.ModelIface.Core.P.Model.BtiStep
public section
/-! Core [X] (D656): the `ModelFacts.Frames.Facts` instance. -/
open IsaWitness.ModelIface.Core.P.Frames IsaWitness.Std

instance IsaWitness.ModelIface.Core.Export.framesFacts :
    IsaWitness.ModelIface.ModelFacts.Frames.Facts where
  gprResult_frames := GprResult.frames
  x_frames := LdstKit.x_frames
  sp_frames := LdstKit.sp_frames
  spe_frames := LdstKit.spe_frames
  speSIMDFP_frames := LdstKit.speSIMDFP_frames
  see_frames := BtiStep.see_frames
  updateZ_frames := SimdReg.updateZ_frames
  sample_frames := sample_frames
  prog_framesOK := prog_framesOK
  storeWith_framesOK := storeWith_framesOK
  setX_framesOK := setX_framesOK
  setSP_framesOK := setSP_framesOK
  speTail_framesOK := speTail_framesOK
  speSIMDFPTail_framesOK := speSIMDFPTail_framesOK
  decodePrefix_framesOK := decodePrefix_framesOK
