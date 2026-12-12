module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.NoSveTraceEq
public import IsaWitness.Std.UserView.Leak.Internal.Leak.TypedReadTraceV3
public import IsaWitness.Std.Cycle.Proof.S3TypedWalkTraceV3
import all IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
variable {W : Footprint} {sX s t : State} {va : BitVec 64} {n : Nat}
  {acc : AccessDescriptor} {aligned pair : Bool} {v : BitVec (n * 8)}

/-- Trace agreement and SVE exclusion for a successful typed single-copy read. -/
public theorem Access.read_noSve (a : Access va n acc false)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (inv : ExecInvW W sX s)
    (hr : AArch64_MemSingle_read__1 va n acc aligned pair s = .ok v t) :
    EventsPrefix s t ∧ NoSveData s t ∧ runBytesV3 s t = runBytes s t := by
  obtain ⟨_, h2⟩ := single_read_trace va n acc aligned pair s t v a
    (memPremises_of_execInvW ram inv mem).noMTE2 (noTme inv) inv.1.1.1.1.off.speIdle
    (a.walk_trace ram inv wb (controls ram inv host) aligned) hr
  obtain ⟨hp, he⟩ := single_read_traceV3 va n acc aligned pair s t v a
    (memPremises_of_execInvW ram inv mem).noMTE2 (noTme inv) inv.1.1.1.1.off.speIdle
    (a.walk_traceV3 ram inv wb (controls ram inv host) aligned) hr
  exact ⟨hp, runBytesV3_eq_iff_of_traceEq (he.trans h2.symm)⟩

/-- Trace agreement and SVE exclusion for a successful typed single-copy write. -/
public theorem Access.write_noSve (a : Access va n acc true)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (inv : ExecInvW W sX s)
    (hr : AArch64_MemSingle_set__1 va n acc aligned pair v s = .ok () t) :
    EventsPrefix s t ∧ NoSveData s t ∧ runBytesV3 s t = runBytes s t := by
  obtain ⟨_, h2⟩ := single_write_trace va n acc aligned pair v s t a
    (memPremises_of_execInvW ram inv mem).noMTE2 (noTme inv) inv.1.1.1.1.off.speIdle
    (a.walk_trace ram inv wb (controls ram inv host) aligned) hr
  obtain ⟨hp, he⟩ := single_write_traceV3 va n acc aligned pair v s t a
    (memPremises_of_execInvW ram inv mem).noMTE2 (noTme inv) inv.1.1.1.1.off.speIdle
    (a.walk_traceV3 ram inv wb (controls ram inv host) aligned) hr
  exact ⟨hp, runBytesV3_eq_iff_of_traceEq (he.trans h2.symm)⟩

end IsaWitness.Std.Leak.TypedMem
