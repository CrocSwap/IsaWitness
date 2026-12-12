module
public import IsaWitness.Std.Cycle.Proof.S3TypedWalkTraceV3
import all IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Std.UserView.Leak.Internal.Leak.TypedReadTraceV3
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1RRel2
public import IsaWitness.Std.Cycle.Proof.TypedBytesBindV3
public import IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
public import IsaWitness.Std.Cycle.Proof.S3TypedSingle
public import IsaWitness.Std.UserView.Leak.Internal.Leak.TypedMemQuantities
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge

import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1MemRel2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
public section
variable {W : Footprint} {sX : State} {acc : AccessDescriptor}
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (hel : acc.el = EL0) (rel : Rel2.isReleaseAccType acc)
include hw ha ram mem host wb hel rel

theorem v3_ms_read (data : DataLoadAcc acc)
    (va : BitVec 64) (n : Nat) (al pair : Bool)
    (width : SizeOK n) (hp : pair = true → n = 8 ∨ n = 16)
    (hq : inQuantity16 va n) (ord : (acc.acqsc || acc.acqpc || acc.relsc) = true → al = true) :
    BytesV3 W sX (VaRange false va n) (AArch64_MemSingle_read__1 va n acc al pair) := by
  intro s v t inv hr
  have a : Access va n acc false := Access.of_quantity hel rel data.read width hq
  obtain ⟨hpref, he⟩ := single_read_traceV3 va n acc al pair s t v a
    (memPremises_of_execInvW ram inv mem).noMTE2 (noTme inv) inv.1.1.1.1.off.speIdle
    (a.walk_traceV3 ram inv wb (controls ram inv host) al) hr
  refine ⟨(a.read_exec hw ha ram mem inv data hp hq ord hr).1, hpref, fun b => ?_⟩
  rw [runBytesV3, he, Rel2.tb_ab]
  exact Rel2.accBytes_one _ _ _ _

theorem v3_ms_read0 (data : DataLoadAcc acc)
    (va : BitVec 64) (n : Nat) (al : Bool)
    (width : SizeOK n) (hq : inQuantity16 va n)
    (ord : (acc.acqsc || acc.acqpc || acc.relsc) = true → al = true) :
    BytesV3 W sX (VaRange false va n) (AArch64_MemSingle_read va n acc al) := by
  unfold AArch64_MemSingle_read
  exact v3_map _ (v3_ms_read hw ha ram mem host wb hel rel data va n al false width
    (by simp) hq ord)

theorem v3_ms_write (data : DataStoreAcc acc)
    (va : BitVec 64) (n : Nat) (al pair : Bool) (v : BitVec (n * 8))
    (width : SizeOK n) (hp : pair = true → n = 8 ∨ n = 16)
    (hq : inQuantity16 va n) (ord : (acc.acqsc || acc.acqpc || acc.relsc) = true → al = true) :
    BytesV3 W sX (VaRange true va n) (AArch64_MemSingle_set__1 va n acc al pair v) := by
  intro s u t inv hr
  cases u
  have a : Access va n acc true := Access.of_quantity hel rel data.write width hq
  obtain ⟨hpref, he⟩ := single_write_traceV3 va n acc al pair v s t a
    (memPremises_of_execInvW ram inv mem).noMTE2 (noTme inv) inv.1.1.1.1.off.speIdle
    (a.walk_traceV3 ram inv wb (controls ram inv host) al) hr
  refine ⟨(a.write_exec hw ha ram mem inv data hp hq ord hr).1, hpref, fun b => ?_⟩
  rw [runBytesV3, he, Rel2.tb_ab]
  exact Rel2.accBytes_one _ _ _ _

theorem v3_ms_write0 (data : DataStoreAcc acc)
    (va : BitVec 64) (n : Nat) (al : Bool) (v : BitVec (n * 8))
    (width : SizeOK n) (hq : inQuantity16 va n)
    (ord : (acc.acqsc || acc.acqpc || acc.relsc) = true → al = true) :
    BytesV3 W sX (VaRange true va n) (AArch64_MemSingle_set va n acc al v) := by
  unfold AArch64_MemSingle_set
  exact v3_ms_write hw ha ram mem host wb hel rel data va n al false (Sail.BitVec.castWidth v) width
    (by simp) hq ord

end
end IsaWitness.Std.Leak.TypedMem
