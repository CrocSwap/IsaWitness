/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.SveTopAddr
public import IsaWitness.ModelIface.Arch.Fetch.FetchTransport
import IsaWitness.ModelIface.Arch.Fetch.FetchTransport

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Mem IsaWitness.Std.Regime
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem inScope_same_regs_memV2 {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScopeV2 s va acc c) (regs : t.regs = s.regs) (mem : t.mem = s.mem) : InScopeV2 t va
        acc c := by
  have v1 := (cfgAt_facts scope.cfg).choose_spec.v1
  have raw : memOf t = memOf s := by unfold memOf; rw [mem]
  refine {
    cfg := cfgAt_some_of_regs scope.cfg regs
    el0 := scope.el0
    nonsecure := scope.nonsecure
    kind := scope.kind
    plain := scope.plain
    s1on := (runVal_same_regs (s1en_det c.regime v1 acc.acctype s) regs).trans scope.s1on
    execEL0 := by simpa only [regs] using scope.execEL0
    aarch64 := by simpa only [regs] using scope.aarch64
    aa64el0 := by simpa only [regs] using scope.aa64el0
    noA32 := by simpa only [regs] using scope.noA32
    curSS := (runVal_same_regs (css_det s) regs).trans scope.curSS
    noSPE := by simpa only [regs] using scope.noSPE
    debugQuiet := by simpa only [regs, runVal_same_regs (gde_det s) regs,
      runVal_same_regs (halt_det s) regs] using scope.debugQuiet
    descMem := by simpa only [raw, mem] using scope.descMem }

end IsaWitness.Std.Translate.Proof
end
