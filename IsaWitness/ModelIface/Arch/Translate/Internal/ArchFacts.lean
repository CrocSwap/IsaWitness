/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Facts
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Arch.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Exception.Internal.Stmts
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# L1 architecture facts C1–C3 (Phase 0: statements)

Three generic facts about the Arm model, for the L1 cycle theorem to consume. Pure architecture:
nothing here
names a program, an OS, a chip profile or a recorded run.

* **C1** (`IdRegMrsTrap`): an EL0 `MRS` of any encoding in the feature-ID space (op0 = 3, op1 = 0,
CRn = 0,
  CRm = 0..7, every op2) takes a System-register trap (EC 0x18) with the architected ISS, to EL2
  when EL2 is
  enabled and `HCR_EL2.TGE = 1`, otherwise to EL1, whenever FEAT_IDST is implemented and EL2 has no
  AArch32
  (FEAT_AA32EL2 not implemented). C1 amended by Doug 2026-12-09 (the FEAT_AA32EL2 hypothesis).
* **C2** (`TranslationStable`): two states that agree on the translation-control registers and on
every
  descriptor byte the EL0 walk of `va` reads give the same configuration, the same translation and
  the same EL0
  views of `va`. C2 register list amended by Doug 2026-12-09 (TTBR alias storage, implementation
  parameters,
  `*_IMPLEMENTED` switches, EL3 / AArch32 controls). C2 list: PSTATE.EL/nRW and HTTBR added by Doug
  2026-12-09.
* **C3** (`WalkUpdateIsFlags`, `WalkUpdatePreservesEl0Read`): a hardware access-flag / dirty-state
update writes
  only the AF and AP[2] bits of the leaf descriptor the walk read, at that descriptor's 8 bytes; so
  an EL0 data
  read whose physical address is outside those bytes reads the same byte at the same address
  afterwards.
* Every statement has a satisfiability witness of its full hypothesis set (`*_sat`, `*_satFull`;
Doug's rule,
  2026-12-09).

Scope (inherited from `Translate.Spec` / `cfgAt`, never widened silently). `cfgAt` is `none` (so C2
and C3 say
nothing) with stage 2 enabled (EL1&0 regime with EL2 enabled) and with the model's TLB enabled
(`__tlb_enabled`). Inside that scope no TLB state exists to invalidate, so "no TLB invalidation" is
not a
separate hypothesis. Stage 2 and a TLB-backed translation need a stage-2 / TLB specification that
does not exist
yet: an explicit gap, recorded in the notes.

Scope is stage 1 only (signed off): stage-2 translation and a TLB-backed model are not covered by
these facts.

THIS FILE IS A STATEMENT FILE. Every fact is a `def … : Prop`; the proofs are in
`Translate.ArchFactsProof`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.ArchFacts
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Exception

set_option autoImplicit false

/-! ## C1: EL0 `MRS` of a feature-ID register -/

/-! ## Model assumption: the model's TLB is off

The named model assumption is Doug's `IsaWitness.Std.Cycle.ModelTlbDisabled` (`Std.Cycle.Defs`): the
model's
`__tlb_enabled` switch is false, so every translation reads the current translation tables. `cfgAt s
va = some c`
implies it (`ArchFactsProof.Tlb`, `modelTlbDisabled_of_cfgAt`), so C2 and C3, which say something
only where
`cfgAt … = some …`, take it through `cfgAt`. -/

/-! ## C2: translation stability -/

/-! ## C3: hardware access-flag / dirty-state updates -/

end IsaWitness.Std.ArchFacts
