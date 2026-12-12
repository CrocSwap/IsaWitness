/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.DcWalkBacked
public import IsaWitness.Std.Cycle.Proof.ZeroControls
public import IsaWitness.Std.Arch.Fetch.DcScopeTransport
import IsaWitness.Std.Cycle.Proof.S3PacKeyed
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
public import IsaWitness.Std.Cycle.Proof.DcVa.DcZeroScope
public import IsaWitness.Std.UserView.Leak.Internal.Leak.TypedSingleTrace
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.Arch.Translate.Defs.L2.Loop
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Leak
set_option autoImplicit false

variable {W : Footprint} {sX s : State} {va : BitVec 64} {acc : AccessDescriptor} {size : Int}

/-- Only the caller's registers and memory matter for descriptor backing. -/
public theorem cache_no_gic {c : Cfg} (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (scope : DcScope s va acc c) (u m : State) (ad : AddressDescriptor)
    (hr : u.regs = s.regs) (hm : u.mem = s.mem)
    (hrun : AArch64_TranslateAddress va acc true size u = .ok ad m) :
    ∀ e ∈ eventDelta u m, ∀ pa n v k tag, e = .memRead pa n v k tag → pa >>> 16 ≠ GIC_BASE.toNat := by
  obtain ⟨_, _, eqn, _, _, es, _, frame, _, log, _⟩ :=
    translateAddress_cache_log (scope.same_regs_mem hr hm) size
  rw [hrun] at eqn
  cases eqn
  rw [eventDelta_of_append frame.2.2.1]
  rw [show memOf u = memOf s by unfold memOf; rw [hm]] at log
  rintro _ h pa n v k tag rfl
  have hb := cache_walk_backed ram inv scope log h 0 (by decide)
  exact beq_eq_false_iff_ne.mp (Bool.or_eq_false_iff.mp hb.2).1

/-- The actual constructor and cycle invariant supply the entire walk premise. -/
public theorem zero_noDataV3_of_desc {regval : BitVec 64} {t : State}
    (gap : GapCtx W sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (desc : DcVa.DcZeroDesc s.regs acc)
    (hrun : AArch64_DataMemZero regval va acc size s = .ok () t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧ NoSveData s t := by
  obtain ⟨_, scope, hk⟩ := DcVa.dcZero_scope gap inv va acc desc
  exact zero_noDataV3 gap inv host hk scope.el0
    (cache_no_gic (dataMemoryBacked_of_gapCtx gap) inv scope) hrun

end IsaWitness.Std.Leak

