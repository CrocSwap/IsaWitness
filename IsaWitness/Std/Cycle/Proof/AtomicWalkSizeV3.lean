/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.AtomicWalkSize
public import IsaWitness.Std.Cycle.Proof.S3TypedWalkTrace
import all IsaWitness.Std.Cycle.Proof.S3TypedWalkTrace
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteWalkTrace
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteWalkTrace
public import IsaWitness.Std.Cycle.Proof.S3TypedMem
public import IsaWitness.Std.Cycle.Proof.S3WBMap
public import IsaWitness.Std.UserView.Leak.Internal.Leak.TypedSingleTrace
public import IsaWitness.Std.UserView.Leak.Internal.Leak.TypedMemBounds
public import IsaWitness.Std.UserView.Leak.Internal.Leak.WBMapTranslate
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Translate
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.Arch.Translate.Defs.L2.Loop

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false

/-- The descriptor reads, including the optional update read, are backed.
The actual successful translation is WB and its base PA is ordinary RAM. -/
public theorem Access.walk_trace_sizeV3 {W : Footprint} {sX s : State} {va : BitVec 64}
    {size : Nat} {acc : AccessDescriptor} {write : Bool} (ha : Access va size acc write)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s) (wb : WBMap sX) (ctrl :
      (Register.__tlb_enabled.get s.regs = false ∧ featureAt s.regs .FEAT_RME = false) ∧
      Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
      _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
      _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (request : Int) (aligned : Bool) (u m : State) (ad : AddressDescriptor) (hr : u.regs = s.regs) (hm : u.mem = s.mem)
    (hrun : AArch64_TranslateAddress va acc aligned request u = .ok ad m) (hf : IsFault ad = false) :
    EventsPrefix u m ∧ dataVATraceV3 (eventDelta u m) = [] ∧
    NormalWB ad.memattrs ∧ Translate.isMMIO ad.paddress.address.toNat = false := by
  have old := ha.walk_trace_size ram inv wb ctrl request aligned u m ad hr hm hrun hf
  obtain ⟨c, hs⟩ := ha.scope ram inv
  have hmem : memOf u = memOf s := by unfold memOf; rw [hm]
  have hu : InScope u va acc c := Mem.Store.inScope_transport hs hr (by rw [hmem])
    (fun x hx => by rw [hm]; exact hx)
  obtain ⟨ad', m', he, alt, halt, evs, _, _, hframe, hlog, _⟩ :=
    translateAddress_with_classV2 hu.toV2 hu.toV2.kind aligned request
  rw [hrun] at he
  cases he
  have hts := Rel2.tscope_of_regs_eq ctrl hr
  obtain ⟨_, hng⟩ := translateAddress_walkEventV3 va acc aligned request ha.el0 u m ad
    hts.1.1 hts.1.2 hts.2.1 hts.2.2.1 hts.2.2.2 hrun
  have hev : eventDelta u m = evs := by
    apply eventDelta_of_append
    have eq := hframe.2.2.1
    have hnf : (acc.acctype == AccessType.AccessType_IFETCH) = false := ha.nonfetch aligned
    unfold leafBase at eq
    split at eq
    · simpa only [regsAt, hnf, Bool.false_eq_true, ↓reduceIte] using eq
    · exact eq
  rw [hmem] at halt hlog
  refine ⟨old.1, Sve.quiet hng ?_, old.2.2⟩
  · rw [hev]
    rintro _ h pa n v k tag rfl
    have hd := read_in_walk halt hlog h
    have hb := takenInv_walkBacked ram (takenInv_of_execInvW inv) hs.cfg
      (inv.1.1.2.2.2.2.1 va) (ha.nonfetch aligned) pa hd 0 (by decide)
    exact beq_eq_false_iff_ne.mp (Bool.or_eq_false_iff.mp hb.2).1

end IsaWitness.Std.Leak.TypedMem

