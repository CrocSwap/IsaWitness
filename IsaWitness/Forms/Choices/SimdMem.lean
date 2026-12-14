module
public import IsaWitness.Forms.SimdFpImmediate.Table0
public import IsaWitness.Forms.SimdFpLiteral.Table0
public import IsaWitness.Forms.SimdFpOrdered.Table0
public import IsaWitness.Forms.SimdFpPair.Table0
public import IsaWitness.Forms.SimdFpRegister.Table0
public import IsaWitness.Forms.SimdFpUnsigned.Table0
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Choices.Table

/-! Consolidated `choices_ok` for SimdFp* and SimdStructure (D924). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpImmediate.Ldur.choices_ok :
    Forms.SimdFpImmediate.Ldur.data.AllProgs
      (·.ChoiceSites Forms.SimdFpImmediate.Ldur.data.choices) := by
  ch_walk

theorem Forms.SimdFpImmediate.StrPre.choices_ok :
    Forms.SimdFpImmediate.StrPre.data.AllProgs
      (·.ChoiceSites Forms.SimdFpImmediate.StrPre.data.choices) := by
  ch_walk

theorem Forms.SimdFpImmediate.LdrPre.choices_ok :
    Forms.SimdFpImmediate.LdrPre.data.AllProgs
      (·.ChoiceSites Forms.SimdFpImmediate.LdrPre.data.choices) := by
  ch_walk

theorem Forms.SimdFpImmediate.LdrPost.choices_ok :
    Forms.SimdFpImmediate.LdrPost.data.AllProgs
      (·.ChoiceSites Forms.SimdFpImmediate.LdrPost.data.choices) := by
  ch_walk

theorem Forms.SimdFpImmediate.StrPost.choices_ok :
    Forms.SimdFpImmediate.StrPost.data.AllProgs
      (·.ChoiceSites Forms.SimdFpImmediate.StrPost.data.choices) := by
  ch_walk

theorem Forms.SimdFpImmediate.Stur.choices_ok :
    Forms.SimdFpImmediate.Stur.data.AllProgs
      (·.ChoiceSites Forms.SimdFpImmediate.Stur.data.choices) := by
  ch_walk

theorem Forms.SimdFpLiteral.choices_ok :
    Forms.SimdFpLiteral.data.AllProgs
      (·.ChoiceSites Forms.SimdFpLiteral.data.choices) := by
  ch_walk

theorem Forms.SimdFpOrdered.Stlur.choices_ok :
    Forms.SimdFpOrdered.Stlur.data.AllProgs
      (·.ChoiceSites Forms.SimdFpOrdered.Stlur.data.choices) := by
  ch_walk

theorem Forms.SimdFpOrdered.Ldapur.choices_ok :
    Forms.SimdFpOrdered.Ldapur.data.AllProgs
      (·.ChoiceSites Forms.SimdFpOrdered.Ldapur.data.choices) := by
  ch_walk

theorem Forms.SimdFpPair.StpPost.choices_ok :
    Forms.SimdFpPair.StpPost.data.AllProgs
      (·.ChoiceSites Forms.SimdFpPair.StpPost.data.choices) := by
  ch_walk

theorem Forms.SimdFpPair.LdpPost.choices_ok :
    Forms.SimdFpPair.LdpPost.data.AllProgs
      (·.ChoiceSites Forms.SimdFpPair.LdpPost.data.choices) := by
  ch_walk

theorem Forms.SimdFpPair.LdpOffset.choices_ok :
    Forms.SimdFpPair.LdpOffset.data.AllProgs
      (·.ChoiceSites Forms.SimdFpPair.LdpOffset.data.choices) := by
  ch_walk

theorem Forms.SimdFpPair.StpPre.choices_ok :
    Forms.SimdFpPair.StpPre.data.AllProgs
      (·.ChoiceSites Forms.SimdFpPair.StpPre.data.choices) := by
  ch_walk

theorem Forms.SimdFpPair.LdpPre.choices_ok :
    Forms.SimdFpPair.LdpPre.data.AllProgs
      (·.ChoiceSites Forms.SimdFpPair.LdpPre.data.choices) := by
  ch_walk

theorem Forms.SimdFpPair.Stnp.choices_ok :
    Forms.SimdFpPair.Stnp.data.AllProgs
      (·.ChoiceSites Forms.SimdFpPair.Stnp.data.choices) := by
  ch_walk

theorem Forms.SimdFpPair.StpOffset.choices_ok :
    Forms.SimdFpPair.StpOffset.data.AllProgs
      (·.ChoiceSites Forms.SimdFpPair.StpOffset.data.choices) := by
  ch_walk

theorem Forms.SimdFpPair.Ldnp.choices_ok :
    Forms.SimdFpPair.Ldnp.data.AllProgs
      (·.ChoiceSites Forms.SimdFpPair.Ldnp.data.choices) := by
  ch_walk

theorem Forms.SimdFpRegister.Ldr.choices_ok :
    Forms.SimdFpRegister.Ldr.data.AllProgs
      (·.ChoiceSites Forms.SimdFpRegister.Ldr.data.choices) := by
  ch_walk

theorem Forms.SimdFpRegister.Str.choices_ok :
    Forms.SimdFpRegister.Str.data.AllProgs
      (·.ChoiceSites Forms.SimdFpRegister.Str.data.choices) := by
  ch_walk

theorem Forms.SimdFpUnsigned.Ldr.choices_ok :
    Forms.SimdFpUnsigned.Ldr.data.AllProgs
      (·.ChoiceSites Forms.SimdFpUnsigned.Ldr.data.choices) := by
  ch_walk

theorem Forms.SimdFpUnsigned.Str.choices_ok :
    Forms.SimdFpUnsigned.Str.data.AllProgs
      (·.ChoiceSites Forms.SimdFpUnsigned.Str.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.St4LanePost.choices_ok :
    Forms.SimdStructure.St4LanePost.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.St4LanePost.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.St1Lane.choices_ok :
    Forms.SimdStructure.St1Lane.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.St1Lane.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.St2MultiplePost.choices_ok :
    Forms.SimdStructure.St2MultiplePost.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.St2MultiplePost.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.St1MultiplePost.choices_ok :
    Forms.SimdStructure.St1MultiplePost.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.St1MultiplePost.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.St3.choices_ok :
    Forms.SimdStructure.St3.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.St3.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld4ReplicatePost.choices_ok :
    Forms.SimdStructure.Ld4ReplicatePost.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld4ReplicatePost.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld2ReplicatePost.choices_ok :
    Forms.SimdStructure.Ld2ReplicatePost.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld2ReplicatePost.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld2LanePost.choices_ok :
    Forms.SimdStructure.Ld2LanePost.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld2LanePost.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld3Lane.choices_ok :
    Forms.SimdStructure.Ld3Lane.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld3Lane.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld3MultiplePost.choices_ok :
    Forms.SimdStructure.Ld3MultiplePost.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld3MultiplePost.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld2.choices_ok :
    Forms.SimdStructure.Ld2.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld2.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.St3Lane.choices_ok :
    Forms.SimdStructure.St3Lane.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.St3Lane.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.St2LanePost.choices_ok :
    Forms.SimdStructure.St2LanePost.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.St2LanePost.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld1ReplicatePost.choices_ok :
    Forms.SimdStructure.Ld1ReplicatePost.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld1ReplicatePost.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld1Replicate.choices_ok :
    Forms.SimdStructure.Ld1Replicate.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld1Replicate.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld1Lane.choices_ok :
    Forms.SimdStructure.Ld1Lane.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld1Lane.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld2Replicate.choices_ok :
    Forms.SimdStructure.Ld2Replicate.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld2Replicate.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld4LanePost.choices_ok :
    Forms.SimdStructure.Ld4LanePost.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld4LanePost.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld3ReplicatePost.choices_ok :
    Forms.SimdStructure.Ld3ReplicatePost.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld3ReplicatePost.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld4Replicate.choices_ok :
    Forms.SimdStructure.Ld4Replicate.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld4Replicate.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.St4Lane.choices_ok :
    Forms.SimdStructure.St4Lane.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.St4Lane.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.St3MultiplePost.choices_ok :
    Forms.SimdStructure.St3MultiplePost.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.St3MultiplePost.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.St1LanePost.choices_ok :
    Forms.SimdStructure.St1LanePost.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.St1LanePost.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.St4MultiplePost.choices_ok :
    Forms.SimdStructure.St4MultiplePost.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.St4MultiplePost.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld2Lane.choices_ok :
    Forms.SimdStructure.Ld2Lane.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld2Lane.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld4.choices_ok :
    Forms.SimdStructure.Ld4.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld4.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.St1.choices_ok :
    Forms.SimdStructure.St1.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.St1.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld4Lane.choices_ok :
    Forms.SimdStructure.Ld4Lane.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld4Lane.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.St2.choices_ok :
    Forms.SimdStructure.St2.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.St2.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.St2Lane.choices_ok :
    Forms.SimdStructure.St2Lane.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.St2Lane.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.St3LanePost.choices_ok :
    Forms.SimdStructure.St3LanePost.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.St3LanePost.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.St4.choices_ok :
    Forms.SimdStructure.St4.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.St4.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld1.choices_ok :
    Forms.SimdStructure.Ld1.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld1.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld2MultiplePost.choices_ok :
    Forms.SimdStructure.Ld2MultiplePost.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld2MultiplePost.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld4MultiplePost.choices_ok :
    Forms.SimdStructure.Ld4MultiplePost.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld4MultiplePost.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld3Replicate.choices_ok :
    Forms.SimdStructure.Ld3Replicate.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld3Replicate.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld1LanePost.choices_ok :
    Forms.SimdStructure.Ld1LanePost.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld1LanePost.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld3.choices_ok :
    Forms.SimdStructure.Ld3.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld3.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld1MultiplePost.choices_ok :
    Forms.SimdStructure.Ld1MultiplePost.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld1MultiplePost.data.choices) := by
  ch_walk

theorem Forms.SimdStructure.Ld3LanePost.choices_ok :
    Forms.SimdStructure.Ld3LanePost.data.AllProgs
      (·.ChoiceSites Forms.SimdStructure.Ld3LanePost.data.choices) := by
  ch_walk

end
end IsaWitness.Forms.Impl
