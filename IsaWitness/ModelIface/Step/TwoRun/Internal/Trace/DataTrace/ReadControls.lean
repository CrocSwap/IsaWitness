/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.ReadOpen
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false

theorem readControls [IsaWitness.ModelIface.ModelFacts.ForArch]
    [tf : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [db : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
    [ed : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    {W : Footprint} {sX s : State} (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20) :
    (Register.__tlb_enabled.get s.regs = false ∧ featureAt s.regs .FEAT_RME = false) ∧
    Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
    _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
    _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1 := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (ram.cfg 0#64)
  obtain ⟨_, fx⟩ := tf.cfgAt_facts hc
  obtain ⟨_, f⟩ := tf.cfgAt_facts ((inv.1.1.2.2.2.2.1 0#64).trans hc)
  have step := inv.1.1.1.1
  refine ⟨⟨f.tlb, ?_⟩, f.regime.trans (fx.regime.symm.trans host), step.off.mdscr.2, ?_⟩
  · have hr := f.rme
    unfold Translate.runVal HaveRME at hr
    rw [ed.feature_run] at hr
    exact Option.some.inj hr
  · obtain ⟨w, ans, hde, -, -⟩ := step.off.noHalt.edscr
    obtain ⟨u, before, _⟩ := ans s ⟨rfl, rfl, rfl, rfl⟩
    have hr : EDSCR_read () s = .ok (Exception.edscrB s.regs) s := rfl
    rw [hr] at before
    have e := (EStateM.Result.ok.inj before).1
    subst w
    exact (db.edscrHaltFields (Register._EDSCR.get s.regs)
      (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2)).1.symm.trans hde

end IsaWitness.Std.Leak.TypedMem
