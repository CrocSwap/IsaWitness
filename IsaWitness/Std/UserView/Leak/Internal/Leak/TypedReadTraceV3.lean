module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.TypedMemDefs
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveSingleTrace
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge
import all IsaWitness.Std.Kit.Translate.Internal.SveKinds

namespace IsaWitness.Std.Leak.TypedMem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false

private theorem dataKind_of_access {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {w : Bool} (h : Access va n acc w) : Translate.DataKind acc.acctype := by
  rcases h.release.1 with h | h
  · exact .inl h
  · exact .inr (.inl h)

/-- The typed read has one V3 data event at its actual address and width. -/
public theorem single_read_traceV3 (va : BitVec 64) (size : Nat) (acc : AccessDescriptor)
    (aligned ispair : Bool) (s t : State) (v : BitVec (size * 8))
    (ha : Access va size acc false)
    (mte2Off : featureAt s.regs .FEAT_MTE2 = false)
    (tmeOff : featureAt s.regs .FEAT_TME = false)
    (speOff : Register.SPESampleInFlight.get s.regs = false)
    (walk : ∀ (u m : State) (ad : AddressDescriptor), u.regs = s.regs → u.mem = s.mem →
      AArch64_TranslateAddress va acc aligned size u = .ok ad m → IsFault ad = false →
      EventsPrefix u m ∧ dataVATraceV3 (eventDelta u m) = [] ∧
      NormalWB ad.memattrs ∧ Translate.isMMIO ad.paddress.address.toNat = false)
    (h1 : AArch64_MemSingle_read__1 va size acc aligned ispair s = .ok v t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some va.toNat, size, false)] :=
  Sve.single_read_trace va size acc aligned ispair s t v (dataKind_of_access ha)
    mte2Off tmeOff speOff walk h1

/-- The typed write has one V3 data event at its actual address and width. -/
public theorem single_write_traceV3 (va : BitVec 64) (size : Nat) (acc : AccessDescriptor)
    (aligned ispair : Bool) (v : BitVec (size * 8)) (s t : State)
    (ha : Access va size acc true)
    (mte2Off : featureAt s.regs .FEAT_MTE2 = false)
    (tmeOff : featureAt s.regs .FEAT_TME = false)
    (speOff : Register.SPESampleInFlight.get s.regs = false)
    (walk : ∀ (u m : State) (ad : AddressDescriptor), u.regs = s.regs → u.mem = s.mem →
      AArch64_TranslateAddress va acc aligned size u = .ok ad m → IsFault ad = false →
      EventsPrefix u m ∧ dataVATraceV3 (eventDelta u m) = [] ∧
      NormalWB ad.memattrs ∧ Translate.isMMIO ad.paddress.address.toNat = false)
    (h1 : AArch64_MemSingle_set__1 va size acc aligned ispair v s = .ok () t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some va.toNat, size, true)] :=
  Sve.single_write_trace va size acc aligned ispair v s t (dataKind_of_access ha)
    mte2Off tmeOff speOff walk h1

end IsaWitness.Std.Leak.TypedMem
