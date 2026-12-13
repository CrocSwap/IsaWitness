/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryProfileOwner
import IsaWitness.ModelIface.Arch.Exception.Internal.ReadsExist
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

/-! Branch-record eligibility and vector-base register reads. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 300000

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Exception.Iesb.currentSecurity_regs,IsaWitness.Std.Exception.Iesb.el2Enabled_reg\
      s,IsaWitness.Std.Exception.Iesb.elUsingAArch32_regs" in
source_projection_frame branchRecordAllowed_regs : (fun (el : BitVec 2) => BranchRecordAllowed el)
  using (fun s : State => s.regs)

public theorem vbar_regs (el : BitVec 2) : Preserves (fun s : State => s.regs) (VBAR_read el) :=
  fun s => congrArg Prod.fst (vb_rmte el s)

public theorem s1Regime_regs (el : BitVec 2) : Preserves (fun s : State => s.regs)
    (S1TranslationRegime el) := by
  intro s
  by_cases h : el = EL0
  · subst el
    rw [IsaWitness.Std.Regime.s1Regime0_run]
    exact IsaWitness.Std.Regime.s1Regime0_regs s
  · simp only [S1TranslationRegime, bne_iff_ne.mpr h, ite_true]
    rfl


public theorem vbarCurrent_regs : Preserves (fun s : State => s.regs) (VBAR_read__1 ()) := by
  unfold VBAR_read__1 S1TranslationRegime__1
  exact bind_preserves _ _ _ (bind_preserves _ _ _ (fun _ => rfl) fun p => s1Regime_regs p.EL)
      vbar_regs

end IsaWitness.Std.Exception.Iesb
