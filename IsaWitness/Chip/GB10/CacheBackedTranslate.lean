/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CacheStageOneNoME
public import IsaWitness.Chip.GB10.CacheTranslateNoME
public import IsaWitness.Chip.GB10.ReleaseDischargeAccess
import all IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Arch.Translate.Internal.L2.S1Top
import all IsaWitness.Std.Arch.Translate.Internal.L2.Loop

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.UserView

namespace IsaWitness.Chip.GB10.CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
set_option Elab.async false

open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.UserView.Decode

/-- Both actual outer translators run over the same backed page tables. Their
setup changes events or choices while preserving the checked registers and RAM. -/
theorem backedCacheTranslateAddress_of_cfg {base : State} {va : BitVec 64} {c : Cfg} (phase : CycleExecReady base)
    (cfg : cfgAt base va = some c) (hostCfg : c.regime = .Regime_EL20)
    (ha : c.ha = true) (acc : AccessDescriptor) (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (kind : acc.acctype = .AccessType_DC ∨ acc.acctype = .AccessType_IC ∨ acc.acctype = .AccessType_DCZero)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false)
    (aligned : Bool) (size : Int)
    (backing : c.epd = false → ∀ a ∈ (c.walkFrom (memOf base) va 4 c.startLevel c.tableBase0 {}).1, DescPresent base a) :
    NoME (AArch64_TranslateAddress va acc aligned size) base := by
  have user := ((cycleExecReady_iff base).1 phase).1.user
  obtain ⟨_, facts⟩ := cfgAt_facts cfg
  have host : runVal (TranslationRegime EL0) base = some .Regime_EL20 := hostCfg ▸ facts.regime
  have noFetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases kind with k | k | k <;> rw [k] <;> rfl
  have nv : (acc.acctype == .AccessType_NV2) = false := by
    rcases kind with k | k | k <;> rw [k] <;> rfl
  refine translateAddress_noME_of_full base phase va acc aligned size el host nv noFetch
    (fun t regs mem => fullTranslate_noME_of_s1 t va acc aligned el ns ?_ ?_)
  · have hostEval := EvalTo.ofDetH (regime0_det base) host rfl
    obtain ⟨_, ran, _⟩ := hostEval t regs
    simp only [runVal, ran]
  · intro f u noFault _ _ _ frame ram
    rw [← hostCfg]
    refine backedCacheS1Translate facts rfl ⟨user.el0, user.aarch64, user.aa64el0, user.noAArch32Above⟩
      ?_ el ns kind plain ha backing aligned f noFault u (frame.trans regs) (ram.trans mem)
    have common : AArch64_S1Enabled .Regime_EL20 acc.acctype =
        AArch64_S1Enabled .Regime_EL20 .AccessType_GPR := by
      unfold AArch64_S1Enabled
      rfl
    rw [hostCfg, common]
    simpa only [hostCfg] using facts.s1

theorem backedCacheTranslateAddress {base : State} {va : BitVec 64} {c : Cfg}
    (phase : CycleExecReady base) (_shape : VheWitnessShape base)
    (cfg : cfgAt base va = some c) (hostCfg : c.regime = .Regime_EL20) (ha : c.ha = true)
    (acc : AccessDescriptor) (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (kind : acc.acctype = .AccessType_DC ∨ acc.acctype = .AccessType_IC ∨ acc.acctype = .AccessType_DCZero)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false)
    (aligned : Bool) (size : Int)
    (backing : c.epd = false → ∀ a ∈ (c.walkFrom (memOf base) va 4 c.startLevel c.tableBase0 {}).1,
      DescPresent base a) : NoME (AArch64_TranslateAddress va acc aligned size) base :=
  backedCacheTranslateAddress_of_cfg phase cfg hostCfg ha acc el ns kind plain aligned size backing

end IsaWitness.Chip.GB10.CacheMaintenance
end
