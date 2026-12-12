/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.Translate.Internal.SveScope
public import IsaWitness.Std.Arch.Translate.Internal.L2.Igp
import all IsaWitness.Std.Arch.Translate.Internal.L2.Igp
import all IsaWitness.Std.Arch.Translate.Defs.L2.Igp

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open IsaWitness.Std.Translate.IgpCongr

theorem _root_.IsaWitness.Std.Translate.InScopeV2.igp {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} (I : InScopeV2 s va acc c)
    (g : Bool) : InScopeV2 (igp g s) va acc c where
  cfg := (Proof.cfgAt_igp g s va).trans I.cfg
  el0 := I.el0
  nonsecure := I.nonsecure
  kind := I.kind
  plain := I.plain
  s1on := (runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_S1Enabled _ _) g s).trans I.s1on
  execEL0 := I.execEL0
  aarch64 := I.aarch64
  aa64el0 := I.aa64el0
  noA32 := I.noA32
  curSS := (runVal_igp' (IgpKeepAuto.ArmFull.Functions.CurrentSecurityState _) g s).trans I.curSS
  noSPE := I.noSPE
  debugQuiet := let ⟨⟨g', h1, h2⟩, h3⟩ := I.debugQuiet
    ⟨⟨g', (runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions _) g s).trans h1, h2⟩,
      (runVal_igp' (IgpKeepAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint _) g s).trans h3⟩
  descMem := I.descMem

theorem _root_.IsaWitness.Std.Translate.InScopeV2.regsAt {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} (I : InScopeV2 s va acc c)
    (d : BitVec 64) : InScopeV2 (regsAt acc d s) va acc c := by
  unfold Proof.regsAt; split
  · exact I.igp _
  · exact I

end IsaWitness.Std.Translate.Proof
end
