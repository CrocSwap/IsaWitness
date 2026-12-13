/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.RdFrames
import IsaWitness.ModelIface.Arch.Exception.Defs.RdFrames
public import IsaWitness.ModelIface.Arch.Exception.Internal.RdSplit

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E1 (EntryQ field reads): configuration frames (cfg) of the steps before the reads, read-only
frames (rmte) of
the five field conditions, and the transfer from a model read state to QueryD at the stated state.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

source_projection_frame mz_cfg : fun (el : BitVec 2) => MaybeZeroSVEUppers el using cfg
source_projection_frame voBlock_cfg : fun (el : BitVec 2) (off : Int) => voBlock el off using cfg
source_projection_frame gpsr_cfg : GetPSRFromPSTATE .AArch64_NonDebugState 64 using cfg
source_projection_frame spsrBlock_cfg : fun (el : BitVec 2) (rec : ExceptionRecord) =>
    spsrBlock el rec using cfg
source_projection_frame seg4pre_cfg : fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (vo : Int) =>
  seg4pre el rec ret vo using cfg
source_projection_frame nva_rmte : fun (el : BitVec 2) => nvAdjCond el using rmte
source_projection_frame lo32_rmte : fun (el : BitVec 2) => lowerUsing32 el using rmte
source_projection_frame exl_rmte : GetCurrentEXLOCKEN () using rmte
source_projection_frame nmi_rmte : fun (el : BitVec 2) => nmiCond el using rmte
source_projection_frame pan_rmte : panCond using rmte
/-- `GetCurrentEXLOCKEN` on its success path reads only PSTATE.EL and GCSCR_ELx: its two UNKNOWN
draws sit on the
EL0 path (after `Unreachable`) and on an impossible fifth EL, so the choice counters are not read.
-/
theorem exl_congr2 (a b : State) (hEL : a.regs.PSTATE.EL = b.regs.PSTATE.EL)
    (h1 : a.regs.bank_BitVec_64 .GCSCR_EL1 = b.regs.bank_BitVec_64 .GCSCR_EL1)
    (h2 : a.regs.bank_BitVec_64 .GCSCR_EL2 = b.regs.bank_BitVec_64 .GCSCR_EL2)
    (h3 : a.regs.bank_BitVec_64 .GCSCR_EL3 = b.regs.bank_BitVec_64 .GCSCR_EL3) :
    Kit.Tools.ReadCongr.OkCongr (GetCurrentEXLOCKEN () a) (GetCurrentEXLOCKEN () b) := by
  intro v t h
  have hc : a.regs.PSTATE.EL = 0#2 ∨ a.regs.PSTATE.EL = 1#2 ∨ a.regs.PSTATE.EL = 2#2 ∨
      a.regs.PSTATE.EL = 3#2 := by
    generalize a.regs.PSTATE.EL = x; revert x; decide
  rcases hc with h0 | h0 | h0 | h0
  all_goals
    have h0' : b.regs.PSTATE.EL = _ := hEL ▸ h0
    simp [GetCurrentEXLOCKEN, bind, EStateM.bind, readReg, PreSail.readReg, pure, EStateM.pure,
        Unreachable, throw,
      throwThe, MonadExceptOf.throw, EStateM.throw, ArmFull.assert, PreSail.assert, EL0, EL1, EL2,
          EL3, h0, h0', h1, h2, h3,
      get, getThe, MonadStateOf.get, EStateM.get] at h ⊢
  all_goals exact h.1

theorem queryD_transfer {α : Type} (x : SailM α) (hf : Kit.Core.ObservationFrame.Preserves rmte x)
    (a s : State) (v : α) (ta : State) (hc : Kit.Tools.ReadCongr.OkCongr (x a) (x s)) (h : x a = .ok
        v ta) :
    QueryD x s v := by
  obtain ⟨t', ht'⟩ := hc v ta h
  have hp := hf s
  rw [ht'] at hp
  simp only [Kit.Core.ObservationFrame.stateOf, rmte] at hp
  injection hp with h1 hp
  injection hp with h2 hp
  injection hp with h3 h4
  exact ⟨t', ht', h1, h2, h3, h4⟩

theorem nva_queryD (el : BitVec 2) (a s : State) (hcfg : cfg a = cfg s) (v : Bool) (ta : State)
    (h : nvAdjCond el a = .ok v ta) : QueryD (nvAdjCond el) s v := by
  simp only [cfg, Prod.mk.injEq] at hcfg
  obtain ⟨hEL, hnRW, hF, h3, hS, hH, -, -, -, -, -⟩ := hcfg
  exact queryD_transfer _ (nva_rmte el) a s v ta (nva_congr el a s h3 hEL hH hS hF) h

theorem lo32_queryD (el : BitVec 2) (a s : State) (hcfg : cfg a = cfg s) (v : Bool) (ta : State)
    (h : lowerUsing32 el a = .ok v ta) : QueryD (lowerUsing32 el) s v := by
  simp only [cfg, Prod.mk.injEq] at hcfg
  obtain ⟨hEL, hnRW, hF, h3, hS, hH, -, -, -, -, -⟩ := hcfg
  exact queryD_transfer _ (lo32_rmte el) a s v ta (lo32_congr el a s hnRW h3 hS hH hEL hF) h

theorem exl_queryD (a s : State) (hcfg : cfg a = cfg s) (v : Bool) (ta : State)
    (h : GetCurrentEXLOCKEN () a = .ok v ta) : QueryD (GetCurrentEXLOCKEN ()) s v := by
  simp only [cfg, Prod.mk.injEq] at hcfg
  obtain ⟨hEL, hnRW, hF, h3, hS, hH, -, -, g1, g2, g3⟩ := hcfg
  exact queryD_transfer _ exl_rmte a s v ta (exl_congr2 a s hEL g1 g2 g3) h

theorem nmi_queryD (el : BitVec 2) (a s : State) (hcfg : cfg a = cfg s) (v : Bool) (ta : State)
    (h : nmiCond el a = .ok v ta) : QueryD (nmiCond el) s v := by
  simp only [cfg, Prod.mk.injEq] at hcfg
  obtain ⟨hEL, hnRW, hF, h3, hS, hH, -, -, -, -, -⟩ := hcfg
  exact queryD_transfer _ (nmi_rmte el) a s v ta (nmi_congr el a s hnRW h3 hS hH hEL hF) h

theorem pan_queryD (a s : State) (hcfg : cfg a = cfg s) (v : Bool) (ta : State)
    (h : panCond a = .ok v ta) : QueryD panCond s v := by
  simp only [cfg, Prod.mk.injEq] at hcfg
  obtain ⟨hEL, hnRW, hF, h3, hS, hH, c1, c2, -, -, -⟩ := hcfg
  exact queryD_transfer _ pan_rmte a s v ta (pan_congr a s c2 hS hEL c1 h3 hH hF) h

/-- `cfg` at `entryView el s`: the pre-state's configuration with PSTATE.EL / nRW set to the target.
  -/
theorem cfg_entryView (el : BitVec 2) (a s : State) (hEL : a.regs.PSTATE.EL = el) (hnRW :
    a.regs.PSTATE.nRW = 0#1)
    (hF : a.regs.FeatureImpl = s.regs.FeatureImpl)
    (hrest : (cfg a).2.2.2 = (cfg s).2.2.2) : cfg a = cfg (entryView el s) := by
  simp only [cfg, entryView, Prod.mk.injEq] at hrest ⊢
  exact ⟨hEL, hnRW, hF, hrest⟩
end IsaWitness.Std.Exception
