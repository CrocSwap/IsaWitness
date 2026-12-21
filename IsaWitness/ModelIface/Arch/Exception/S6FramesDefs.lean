/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import ArmFull
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Tail
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Pre
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Seg5
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Spsr
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Vo
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg4Split
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.CatchSplit
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RdFrames
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RestoreCompose
public import IsaWitness.Arch.Interface.Exception.SveRestore
public import IsaWitness.Arch.Interface.Exception.EntryFps
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Arch.Exception.Defs.EntryFps
@[expose] public section
/-!
# IsaWitness.ModelIface.Arch.Exception.Internal.S6Frames

NEW (SPRINT-90, D782, cycle-design; private to ModelIface.Arch): the six Arch exception-entry facts
the S6 proof uses that
no landed ArchFacts class states. Statements verbatim from arch/mi-p (`EntryIesbSuffix`,
`EntryCuts`, `EntrySaveFrame`, `EntryPostFrame`, `EntryBrbeFrame`, `EntryBranchReads`);
`EntrySeg2` is written out. Owner of the proofs:
Arch (runtime-arch); the closed instance comes when those modules land.
-/

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false in
/-- Facts restated from arch/mi-p `Arch.Exception.Internal.{EntryIesbSuffix, EntryCuts,
EntrySaveFrame,
EntryPostFrame,
EntryBrbeFrame, EntryBranchReads}` (verbatim statements). -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.S6Frames.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  takeException_segment : ∀ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off
    : Int)
    (s t : State) (hc : Iesb.EntryCtx el s) (hq : CatchQuiet s) (e : exception)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t),
     ∃ s2 u w : State, s2.regs = s.regs ∧ MaybeZeroSVEUppers el s2 = .ok () u ∧
      seg2 el rec ret off false false u = .error (.User e) w ∧ rmte t = rmte w
  takeException_cuts_of_segment : ∀ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off
    : Int) (s : State)
    (_hc : Iesb.EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : ∃ s2 u : State, s2.regs = s.regs ∧ MaybeZeroSVEUppers el s2 = .ok () u ∧
      seg2 el rec ret off false false u = .error (.User e) t),
     ∃ (s2 u : State) (vo : Int) (u3 : State) (spsr : BitVec 64) (u3' : State) (rec' :
        ExceptionRecord)
      (u4 u5 u6 : State),
      s2.regs = s.regs ∧ MaybeZeroSVEUppers el s2 = .ok () u ∧
      voBlock el off u = .ok vo u3 ∧ spsrBlock el rec u3 = .ok spsr u3' ∧
      rec' = entryExc el rec (featureAt u.regs .FEAT_NV2) ∧
      seg4pre el rec' ret vo u3' = .ok () u4 ∧
      head5 el rec' ret off false false vo spsr u4 = .ok () u5 ∧
      post5 el rec' ret off false false vo spsr u5 = .ok () u6 ∧
      t.regs = u6.regs ∧ t.mem = u6.mem ∧ t.tags = u6.tags
  head5_save : ∀ (el : BitVec 2) (hne : el ≠ 0#2) (rec : ExceptionRecord)
    (ret : BitVec 64) (off : Int) (from32 : Bool) (vo : Int) (spsr : BitVec 64),
     Preserves (fun s : State => (saveFootprint el).restore default s.regs)
      (head5 el rec ret off false from32 vo spsr)
  post5_post : ∀ (el : BitVec 2) (r : ExceptionRecord) (ret : BitVec 64) (off vo : Int)
    (spsr : BitVec 64),
     Preserves (fun s : State => postFootprint.restore default s.regs)
      (post5 el r ret off false false vo spsr)
  brbeEntry_frame : ∀ (rec : ExceptionRecord) (ret address : BitVec 64)
    (el : BitVec 2) (trapped : Bool),
     Preserves (fun s : State => brbeFp.restore default s.regs) (BRBEException rec ret address el
        trapped)
  vbar_regs : ∀ (el : BitVec 2), Preserves (fun s : State => s.regs) (VBAR_read el)
end IsaWitness.Std.Exception
