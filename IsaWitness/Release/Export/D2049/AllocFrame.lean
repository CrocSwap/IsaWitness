/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.D2049.SvebKit11
public import IsaWitness.Release.Export.D2049.SvebKit14
public import IsaWitness.Release.Export.S3RebuildFetchFrame
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Tls
/-! Joint witnesses for the instruction-frame route. The CT0 load gives a
backed next word. The W11 add gives the descriptor and VA range facts. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.D2049.AllocFrame
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Release.Export.S3Rebuild IsaWitness.Release.Export.S3RebuildCfg
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (raw_of)
set_option autoImplicit false

theorem w_rebuild :
    ∀ {real : Type} [Sail.SailReal real] [Sail.SailReal.Laws real],
      ∃ (inv : InventoryWitnesses) (s t : State) (c : Translate.Cfg)
        (acc : ArmFull.AccessDescriptor) (w : BitVec 32) (sF : State) (b0 b1 b2 b3 : BitVec 8),
        Start real inv s c acc w sF ∧ Agree rebuildLocs (seeReset s).regs t.regs ∧
        UserCycle real inv s t ∧ DataMemoryBacked (seeReset t) ∧
        NextWordFacts inv (seeReset t) b0 b1 b2 b3 := by
  intro real _ _
  obtain ⟨inv, s, t, c, acc, w, sF, b0, b1, b2, b3, B, hav, hc, db, N⟩ :=
    SvebKit14.w_s3Rebuild (real := real)
  exact ⟨inv, s, t, c, acc, w, sF, b0, b1, b2, b3, B, raw_of B hav hc, hc, db, N⟩

theorem w_kept :
    ∀ {real : Type} [Sail.SailReal real] [Sail.SailReal.Laws real],
      ∃ (inv : InventoryWitnesses) (s t : State) (c : Translate.Cfg)
        (acc : ArmFull.AccessDescriptor) (w : BitVec 32) (sF : State),
        Start real inv s c acc w sF ∧ Agree rebuildLocs (seeReset s).regs t.regs ∧
        UserCycle real inv s t := by
  intro real _ _
  obtain ⟨inv, s, t, c, acc, w, sF, -, -, -, -, B, raw, hc, -⟩ := w_rebuild (real := real)
  exact ⟨inv, s, t, c, acc, w, sF, B, raw, hc⟩

theorem w_hcfg :
    ∀ {real : Type} [Sail.SailReal real] [Sail.SailReal.Laws real],
      Exists fun [IsaWitness.ModelIface.ModelFacts.ForArch] =>
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts ∧
      IsaWitness.ModelIface.Step.S3ExecChain.Facts ∧
      IsaWitness.ModelIface.Step.S3MemHelpers.Facts ∧
      IsaWitness.ModelIface.Arch.S3Straddle.Facts ∧
      ∃ (inv : InventoryWitnesses) (s t : State) (c : Translate.Cfg)
        (acc : ArmFull.AccessDescriptor) (w : BitVec 32) (sF : State),
        Start real inv s c acc w sF ∧ Agree rebuildLocs (seeReset s).regs t.regs ∧
        UserCycle real inv s t ∧ c.oaBits < 56 ∧
        (seeReset t).regs._PC.getLsbD 55 = (seeReset s).regs._PC.getLsbD 55 ∧
        ∀ a ∈ (Translate.translate c (Translate.memOf (seeReset t)) fetchAccess
          (seeReset t).regs._PC).reads, ∀ i < 8,
          ((seeReset t).mem.get? (a + i)).isSome ∧ Translate.isMMIO (a + i) = false := by
  intro real _ _
  obtain ⟨fa, tf, ec, mh, st, inv, s, t, c, acc, w, sF, B, hav, hc, oa, rng, desc⟩ :=
    SvebKit11.w_hcfg_next (real := real)
  exact ⟨fa, tf, ec, mh, st, inv, s, t, c, acc, w, sF, B, raw_of B hav hc, hc, oa, rng, desc⟩

end IsaWitness.Release.Export.D2049.AllocFrame
