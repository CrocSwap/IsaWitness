/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Chip.GB10.ReleaseWalkControls
import all IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Arch.Translate.Internal.Facts
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- Values of the VHE walk queries that can vary with the programmed registers and address.
The release configuration computes all the other fields from the walk parameters and profile. -/
structure ReleaseWalkValues where
  params : S1TTWParams
  epd : BitVec 1
  ttbr : BitVec 128

def ReleaseWalkValues.config (v : ReleaseWalkValues) (s : State) : Cfg :=
  let w := v.params
  { regime := .Regime_EL20, tgx := w.tgx, txsz := 16, tbi := w.tbi == 1#1,
    tbid := w.tbid == 1#1, epd := v.epd == 1#1, e0pd := w.e0pd == 1#1, hpd := w.hpd == 1#1,
    ha := true, hd := true, wxn := false, ee := false,
    oaBits := 40, lpa := false, ps52 := false, paMax52 := false,
    mair := vheMair, ttbr := BitVec.setWidth 64 v.ttbr, dcache := true,
    icache := true, contigFault := false, nTFault := Register.__block_bbm_implemented.get s.regs == 1 || Register.__block_bbm_implemented.get s.regs == 2 }

/-- The fixed host configuration is visible without reducing the configuration constructor. -/
theorem ReleaseWalkValues.config_host (v : ReleaseWalkValues) (s : State) :
    let c := v.config s
    c.regime = .Regime_EL20 ∧ c.txsz = 16 ∧ c.oaBits = 40 ∧ c.ha = true ∧ c.hd = true ∧
    c.ee = false ∧ c.wxn = false ∧ c.mair = vheMair ∧ c.dcache = true ∧ c.icache = true ∧
    c.ttbr = BitVec.setWidth 64 v.ttbr := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The selected granule and actual table-register observations for this VA. -/
structure ReleaseWalkAt (s : State) (va : BitVec 64) (v : ReleaseWalkValues) : Prop where
  tlb : Register.__tlb_enabled.get s.regs = false
  params : runVal (AArch64_GetS1TTWParams .Regime_EL20 .SS_NonSecure va) s = some v.params
  granule : ∃ tg, tgDecode s va .Regime_EL20 = some tg
  epd : runVal (AArch64_S1EPD .Regime_EL20 va) s = some v.epd
  ttbr : runVal (AArch64_S1TTBR .Regime_EL20 va) s = some v.ttbr

/-- Only TLB mode and the validity of the selected granule can exclude a programmed
VHE address here. The actual walk record, EPD and TTBR are produced by Sail. -/
theorem ReleaseWalkAt.of_registers {s : State} (d : ReleaseStateDischarge s) (va : BitVec 64)
    (tlb : Register.__tlb_enabled.get s.regs = false) (granule : ∃ tg, tgDecode s va .Regime_EL20 = some tg) :
    ∃ v, ReleaseWalkAt s va v := by
  obtain ⟨wp, got, _⟩ := gb10_walk_parameters d va
  obtain ⟨⟨ep, epd⟩, ⟨tt, ttbr⟩⟩ := hostTableValues s va
  exact ⟨⟨wp, ep, tt⟩, tlb, got, granule, epd, ttbr⟩

theorem ReleaseWalkAt.of_lower {s : State} (d : ReleaseStateDischarge s) (va : BitVec 64)
    (tlb : Register.__tlb_enabled.get s.regs = false) (lower : va.getLsbD 55 = false) :
    ∃ v, ReleaseWalkAt s va v :=
  of_registers d va tlb ⟨_, gb10_release_lower_granule d.vhe lower⟩

theorem gb10_release_cfgAt {s : State} {va : BitVec 64} {v : ReleaseWalkValues}
    (state : ReleaseStateDischarge s) (sample : ReleasePeCensus s) (walk : ReleaseWalkAt s va v) :
    cfgAt s va = some (v.config s) := by
  have ctrl := gb10_release_walkControls_of_off state.vhe state.step.user
    ((cycleExecReady_iff s).1 state.execution).2 state.step.off
  have rme : runVal (HaveRME ()) s = some false := by
    change runVal (IsFeatureImplemented .FEAT_RME) s = some false
    simp only [runVal, isFeatureImplemented_run, state.hardware.noRme]
  obtain ⟨wp, observed, fields⟩ := gb10_walk_parameters state va
  cases Option.some.inj (observed.symm.trans walk.params)
  have ps := fields.ps.trans ctrl.ips
  have mair := fields.mair.trans state.vhe.mair
  have ha : v.params.ha = 1#1 := by
    rw [fields.ha, state.vhe.hcr]
    exact ctrl.ha
  have hd : v.params.hd = 1#1 := by
    rw [fields.hd, state.vhe.hcr]
    exact ctrl.hd
  have hw := state.hardware.feature
  have noLpa := hw .FEAT_LPA false (by decide)
  have lpa : runVal (Have52BitPAExt ()) s = some false := by
    change runVal (IsFeatureImplemented .FEAT_LPA) s = some false
    simp only [runVal, isFeatureImplemented_run, noLpa]
  obtain ⟨tg, decoded⟩ := walk.granule
  obtain ⟨lo,hi,minQ,maxQ,low,high⟩ := hostSizeBounds (hw _ _ (by decide)) (hw _ _ (by decide))
    (hw _ _ (by decide)) v.params.tgx
  apply cfgAt_of_facts (wp := v.params)
  exact { regime := ctrl.hostRegime
          v1 := rfl
          s1 := gb10_vhe_s1_enabled state.vhe _
          el2 := ⟨(el2Enabled s).1, by simp only [runVal, el2Enabled_run], rfl⟩
          tlb := walk.tlb
          rme := rme
          wpRun := walk.params
          zero := fields.supported
          tg := ⟨tg, decoded, hostGranule tg s⟩
          poe := ⟨hostNoOverlay (hw _ _ (by decide)) _, hostNoOverlay (hw _ _ (by decide)) _⟩
          txsz := by rw [fields.d128, fields.ds, fields.txsz]; exact ⟨lo,hi,minQ,maxQ,low,high⟩
          mair := by rw [mair]; exact gb10_release_mair_queries s
          epd := ⟨_, walk.epd, rfl⟩
          ttbr := ⟨_, walk.ttbr, rfl⟩
          lpa := lpa
          pamax := ⟨40, gb10_pamax40 sample, rfl⟩
          oa := ⟨40, by rw [fields.d128, ps]; exact hostOutput40 s _ noLpa (hw _ _ (by decide)) sample.paWidth, rfl⟩
          dc := ctrl.dataCache
          ic := ctrl.instructionCache
          contig := rfl
          nT := blockFault_from_level (hw _ _ (by decide))
          tgx := rfl, txszEq := by rw [fields.txsz]; rfl, tbi := rfl, tbid := rfl, e0pd := rfl, hpd := rfl,
          ha := by rw [ha]; rfl
          hd := by rw [hd]; rfl
          wxn := by rw [fields.wxn, ctrl.wxn]; rfl
          ee := by rw [fields.ee, ctrl.ee]; rfl
          ps52 := by rw [ps]; rfl
          mairEq := mair.symm }

end IsaWitness.Chip.GB10
end
