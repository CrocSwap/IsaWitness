/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Word357Defs
public import IsaWitness.Std.Cycle.Proof.S3HypDefs

/-! # D368 definitions (definitions only): the structural word premise per fetch alternative

`WordFetch357S s c acc`: every successful fetch alternative of the cycle-start PC reads a word satisfying `WordOK357S`
(A30 plus the D322/D332/D335/D357 register cuts), in the form of `Release.WordPremises.noImpDefSys`. It subsumes
`noImpDefSys` and `noLdxpDefect`.
-/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

@[expose] def WordFetch357S (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) : Prop :=
  ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
    ∀ pa a g p, alt.outcome = .ok pa a g p → WordOK357S (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa)

end

end IsaWitness.Std.Cycle.Proof
