/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Tools.Quiet
public import IsaWitness.ModelIface.Step.Shims

/-! v10 `Arch.Translate.Internal.L2.TopFrame.frame_tac2` for Step (FrameOk lemmas via Step.Shims,
`quiet_tac` from Core.Tools.Quiet). -/

public section

namespace IsaWitness.Std.Translate.Proof

macro "step_frame_tac2" : tactic => `(tactic| repeat (first
  | with_reducible exact FrameOk.occ _ | with_reducible exact FrameOk.undefTLBC _
  | with_reducible exact FrameOk.undefFR _ | with_reducible exact FrameOk.undefAD _
  | with_reducible exact FrameOk.undefBool _ | with_reducible exact FrameOk.undefBvAt _ _
  | with_reducible exact FrameOk.undefGPCF _ | with_reducible exact FrameOk.unkAccD
  | with_reducible exact FrameOk.undefTGx _ | with_reducible exact FrameOk.getS
  | with_reducible exact FrameOk.pureV _ | with_reducible exact FrameOk.feat _
  | with_reducible exact FrameOk.el2En | with_reducible exact FrameOk.elUsing _ (by decide)
  | with_reducible exact FrameOk.haveEL _ | with_reducible exact FrameOk.haveA64
  | (refine FrameOk.ofQuiet ?_; quiet_tac; done) | refine FrameOk.map _ ?_
  | refine FrameOk.iteT (by decide) ?_ | refine FrameOk.iteE (by decide) ?_
  | refine FrameOk.iteF ?_ ?_
  | refine FrameOk.bind ?_ (fun _ => ?_)))


end IsaWitness.Std.Translate.Proof
