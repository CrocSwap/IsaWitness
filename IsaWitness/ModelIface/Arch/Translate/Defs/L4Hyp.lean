module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.WpProj
public import IsaWitness.ModelIface.Arch.Translate.Defs.Facts

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

omit hMF in
/-- The common hypotheses of the L4 value obligations. -/
structure L4Hyp (s s0 : State) (va : BitVec 64) (c : Cfg) (wp0 w : S1TTWParams) : Prop where
  facts : CfgFacts s va c wp0
  regs : s.regs = s0.regs
  proj : wpProj w = wpProj wp0
  /-- `GetS1TTWParams` sets `disch := if d128 = 1 then TCR2.DisCHn else 0` (outside `wpProj`;
    discharged by wmm-1). -/
  disch : w.disch = 0#1
  /-- The machine executes at EL0 in AArch64 with no AArch32 Exception level above (from `InScope`,
    d2.6.1). -/
  exec : s0.regs.PSTATE.EL = EL0 ∧ s0.regs.PSTATE.nRW = 0#1 ∧ featureAt s0.regs .FEAT_AA64EL0 = true
      ∧
    (featureAt s0.regs .FEAT_AA32EL1 = false ∧ featureAt s0.regs .FEAT_AA32EL2 = false ∧
      featureAt s0.regs .FEAT_AA32EL3 = false)

end IsaWitness.Std.Translate.Proof
