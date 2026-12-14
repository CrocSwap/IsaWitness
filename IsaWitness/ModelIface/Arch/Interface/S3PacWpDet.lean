/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet

@[expose] public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

namespace IsaWitness.ModelIface.Arch.S3PacWpDet
set_option autoImplicit false

/-- Walk-parameter projection (definitionally equal to `Translate.Proof.wpProj`). -/
abbrev wpProj (w : S1TTWParams) :=
  (w.tgx, w.txsz, w.tbi, w.tbid, w.e0pd, w.hpd, w.ha, w.hd, w.wxn, w.ee, w.mair, w.ps, w.d128, w.ds,
    w.pie, w.aie, w.mtx, w.haft, w.pnch)

/-- [F] (D1026): Additive Arch export of `regime0_det` and `wp_det` for `S3Pac`. -/
class Facts : Prop where
  regime0_det : ∀ (s0 : State),
    DetH (TranslationRegime EL0) (TranslationRegime EL0) s0 (fun a b => a = b)
  wp_det : ∀ {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 : S1TTWParams},
    CfgFacts s va c wp0 → s.regs = s0.regs →
    RegsRuns (AArch64_GetS1TTWParams c.regime SecurityState.SS_NonSecure va) s0
      (fun w => wpProj w = wpProj wp0)

end IsaWitness.ModelIface.Arch.S3PacWpDet
