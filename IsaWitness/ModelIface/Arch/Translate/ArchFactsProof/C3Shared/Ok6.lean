/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Shared.Base
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.Basic
public import IsaWitness.ModelIface.Arch.Translate.Internal.Facts

/-!
# The two VA halves share the stage 1 walk controls

`AArch64_S1TTWParamsEL10` / `…EL20` compute `ee`, `ha`, `hd` from `SCTLR_ELx`, `TCR_ELx` (and
`HCR_EL2.E2H`) and
FEAT_HAFDBS only, in either VA half; the configurations `cfgAt` selects for two VAs of one state
therefore agree on
them, and on the regime, which does not depend on the VA.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate
    IsaWitness.Std.Translate.Proof

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std.ArchFacts
set_option autoImplicit false

theorem iteFalse_ok {c : Prop} [Decidable c] {x : SailM Bool} {s0 : State}
    (h : OkR x s0 (fun _ => True)) : OkR (if c then x else pure false) s0 (fun _ => True) :=
  OkR.ite (fun _ => h) (fun _ => OkR.pure trivial)

omit hMF in
/-- Walk parameters whose stage 1 controls (`ee`, `ha`, `hd`) equal those of `w`. -/
abbrev SameCtl (w a : S1TTWParams) : Prop := a.ee = w.ee ∧ a.ha = w.ha ∧ a.hd = w.hd


end IsaWitness.Std.ArchFacts
