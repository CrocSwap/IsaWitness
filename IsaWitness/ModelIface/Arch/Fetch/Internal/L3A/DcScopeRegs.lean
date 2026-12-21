/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Translate.Internal.Det
import IsaWitness.ModelIface.Arch.Translate.Internal.Facts
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Fetch.Internal.L3A.AsyncScope
public import IsaWitness.ModelIface.Arch.Interface.Open.DcTranslate

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime

namespace IsaWitness.ModelIface.Arch.L3A
set_option autoImplicit false
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

private theorem s1en_det_dc (r : Regime) (hr : isV1Regime r = true) (a : AccessType) (s0 : State) :
    DetH (AArch64_S1Enabled r a) (AArch64_S1Enabled r a) s0 (fun x y => x = y) := by
  cases r <;> simp [isV1Regime] at hr <;> (unfold AArch64_S1Enabled; det_tac)

/-- **D1167 `DcScopeTransport` (Row 149)**: transport `DcScope` across equal registers and memory
with no tag equality and no extra `cfgAt`/`runVal` hypotheses. -/
theorem dcScope_of_regs_mem {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : DcScope s va acc c) (hregs : t.regs = s.regs) (hmem : t.mem = s.mem) :
    DcScope t va acc c := by
  have v1 := (cfgAt_facts scope.cfg).choose_spec.v1
  refine
    { cfg := cfgAt_some_of_regs scope.cfg hregs
      el0 := scope.el0
      nonsecure := scope.nonsecure
      kind := scope.kind
      plain := scope.plain
      s1on := (runVal_same_regs (s1en_det_dc c.regime v1 acc.acctype s) hregs).trans scope.s1on
      execEL0 := by simpa only [hregs] using scope.execEL0
      aarch64 := by simpa only [hregs] using scope.aarch64
      aa64el0 := by simpa only [hregs] using scope.aa64el0
      noA32 := by simpa only [hregs] using scope.noA32
      curSS := (runVal_same_regs (css_det s) hregs).trans scope.curSS
      noSPE := by simpa only [hregs] using scope.noSPE
      debugQuiet := by
        simpa only [hregs, runVal_same_regs (gde_det s) hregs,
          runVal_same_regs (halt_det s) hregs] using scope.debugQuiet
      descMem := by
        intro a ha i hi
        have hraw : memOf t = memOf s := by unfold memOf; rw [hmem]
        rw [hraw] at ha
        simpa only [hmem] using scope.descMem a ha i hi }

end IsaWitness.ModelIface.Arch.L3A
