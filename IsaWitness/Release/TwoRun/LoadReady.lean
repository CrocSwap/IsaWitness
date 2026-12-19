/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.MemPolicyDefs
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.ModelIface.Step.TwoRun.MemReadPair.Defs

/-! Per-state load readiness. -/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false

/-- The per-state facts of a state where an EL0 GPR load's two-run pair applies (the per-state
fields of `LoadTableInv`, without its baseline and its quantifiers over register files). -/
structure LoadReady (pubMem : Nat → Prop) (s : State) : Prop where
  tables : TablesPublic pubMem s
  el20 : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20
  mde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1
  hde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1
  tlbOff : Register.__tlb_enabled.get s.regs = false
  rmeOff : featureAt s.regs .FEAT_RME = false
  memPrem : MemPremises s
  abortReady : DataAbortReady s

end IsaWitness.Release.TwoRun
