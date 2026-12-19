/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Open.DcTranslate
public import IsaWitness.Arch.Interface.Fetch

@[expose] public noncomputable section

/-! # User Lane L3B (`M7`): `DcScopeTransport` — `DcScope` across equal regs & mem (Row 149) -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

namespace IsaWitness.Cycle.Proof.User.Cache
set_option autoImplicit false

/-- Transport `DcScope s va acc c` to any state `t` with identical `regs` and `mem` (no tag
equality required), given regs-only determinism of `cfgAt`, `S1Enabled`, `CurrentSecurityState`,
`GenerateDebugExceptions`, and `HaltOnBreakpointOrWatchpoint`. -/
theorem dcScope_same_regs_mem {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : DcScope s va acc c) (hregs : t.regs = s.regs) (hmem : t.mem = s.mem)
    (hcfg : cfgAt t va = cfgAt s va)
    (hs1 : runVal (AArch64_S1Enabled c.regime acc.acctype) t =
      runVal (AArch64_S1Enabled c.regime acc.acctype) s)
    (hcss : runVal (CurrentSecurityState ()) t = runVal (CurrentSecurityState ()) s)
    (hgde : runVal (AArch64_GenerateDebugExceptions ()) t =
      runVal (AArch64_GenerateDebugExceptions ()) s)
    (hhalt : runVal (HaltOnBreakpointOrWatchpoint ()) t =
      runVal (HaltOnBreakpointOrWatchpoint ()) s) :
    DcScope t va acc c := by
  refine
    { cfg := hcfg.trans scope.cfg
      el0 := scope.el0
      nonsecure := scope.nonsecure
      kind := scope.kind
      plain := scope.plain
      s1on := hs1.trans scope.s1on
      execEL0 := by simpa only [hregs] using scope.execEL0
      aarch64 := by simpa only [hregs] using scope.aarch64
      aa64el0 := by simpa only [hregs] using scope.aa64el0
      noA32 := by simpa only [hregs] using scope.noA32
      curSS := hcss.trans scope.curSS
      noSPE := by simpa only [hregs] using scope.noSPE
      debugQuiet := ⟨by simpa only [hgde, hregs] using scope.debugQuiet.1,
        hhalt.trans scope.debugQuiet.2⟩
      descMem := by
        intro a ha i hi
        have hraw : memOf t = memOf s := by unfold memOf; rw [hmem]
        rw [hraw] at ha
        simpa only [hmem] using scope.descMem a ha i hi }

end IsaWitness.Cycle.Proof.User.Cache
