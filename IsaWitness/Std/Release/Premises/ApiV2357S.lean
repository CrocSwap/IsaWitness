/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.DefsV2357S
public import IsaWitness.Std.Release.Premises.Api
public import IsaWitness.Std.Cycle.Proof.S3Word357
public import IsaWitness.Std.Cycle.Proof.S3Word357Fetch

/-!
# The L1 cycle-start premises, structural word version: API (D368)

* `L1CycleStartPremises357S.toL1` / `toS3Hyp` / `word357`: projections (forget the structural word scope).
* `l1CycleStartPremises357S_iff`: the bundle is exactly `S3Hyp ∧ WordFetch357S`.
* `runScope357S_of_fetch`: the L1 run scope at `LandScopeQ357S` from `S3HypBase` and `WordFetch357S`
  (`runScope_of_word357S` of pipeline after `word357S_of_reachExec`); `L1CycleStartPremises357S.runScope357S` from the bundle.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Release
set_option autoImplicit false

public section

theorem L1CycleStartPremises357S.toL1 {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (h : L1CycleStartPremises357S inv s c acc) : L1CycleStartPremises inv s c acc :=
  ⟨h.chip, h.osMaintained, h.word.toWordPremises, h.runState⟩

theorem L1CycleStartPremises357S.toS3Hyp {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (h : L1CycleStartPremises357S inv s c acc) : S3Hyp inv s c acc :=
  h.toL1.toS3Hyp

theorem L1CycleStartPremises357S.word357 {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (h : L1CycleStartPremises357S inv s c acc) : WordFetch357S s c acc :=
  h.word.word357

theorem L1CycleStartPremises357S.ofS3Hyp {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (h : S3Hyp inv s c acc) (hw : WordFetch357S s c acc) :
    L1CycleStartPremises357S inv s c acc :=
  let l := L1CycleStartPremises.ofS3Hyp h
  ⟨l.chip, l.osMaintained, { l.word with word357 := hw }, l.runState⟩

/-- The structural grouping is exactly `S3Hyp` plus the structural word scope. -/
theorem l1CycleStartPremises357S_iff {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} : L1CycleStartPremises357S inv s c acc ↔ S3Hyp inv s c acc ∧ WordFetch357S s c acc :=
  ⟨fun h => ⟨h.toS3Hyp, h.word357⟩, fun h => L1CycleStartPremises357S.ofS3Hyp h.1 h.2⟩

/-- **The L1 run scope at `LandScopeQ357S` (D368)** from the start hypotheses and the structural word premise. -/
theorem runScope357S_of_fetch (real : Type) [SailReal real] {inv : InventoryWitnesses} {s : State}
    {c : Translate.Cfg} {acc : AccessDescriptor} (h : S3HypBase inv s c acc) (hW : WordFetch357S s c acc) :
    S3RunScope real @LandScopeQ357S inv s :=
  runScope_of_word357S real inv s h.invCanon (word357S_of_reachExec h hW)

theorem L1CycleStartPremises357S.runScope357S (real : Type) [SailReal real] {inv : InventoryWitnesses} {s : State}
    {c : Translate.Cfg} {acc : AccessDescriptor} (h : L1CycleStartPremises357S inv s c acc) :
    S3RunScope real @LandScopeQ357S inv s :=
  runScope357S_of_fetch real h.toS3Hyp.toS3HypBase h.word357

end

end IsaWitness.Std.Release
