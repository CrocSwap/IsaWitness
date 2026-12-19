/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedBytesBind
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.ReadGates
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.SingleReadNoSve

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
namespace ReadContract
variable {D : State → Prop} (o : ReadContract D)
include o
variable {W : Footprint} {sX : State} {acc : AccessDescriptor}
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (hel : acc.el = EL0) (rel : Rel2.isReleaseAccType acc)
include hw ha ram mem host wb hel rel

theorem vb_ms_read (data : DataLoadAcc acc)
    (va : BitVec 64) (n : Nat) (al pair : Bool)
    (width : SizeOK n) (hp : pair = true → n = 8 ∨ n = 16)
    (hq : inQuantity16 va n) (ord : (acc.acqsc || acc.acqpc || acc.relsc) = true → al = true) :
    Bytes W sX (VaRange false va n) (AArch64_MemSingle_read__1 va n acc al pair) := by
  intro s v t inv hr
  have a : Access va n acc false := Access.of_quantity hel rel data.read width hq
  obtain ⟨hpref, he⟩ := o.singleV2 va n acc al pair s t v a
    (o.memory ram inv mem).noMTE2 (noTme inv) inv.1.1.1.1.off.speIdle
    (o.walkV2 a ram inv wb (o.controls ram inv host) al) hr
  refine ⟨(o.readExec a hw ha ram mem inv data hp hq ord hr).1, hpref, fun b => ?_⟩
  rw [runBytes, he, traceBytes_one]

theorem vb_ms_read0 (data : DataLoadAcc acc)
    (va : BitVec 64) (n : Nat) (al : Bool)
    (width : SizeOK n) (hq : inQuantity16 va n)
    (ord : (acc.acqsc || acc.acqpc || acc.relsc) = true → al = true) :
    Bytes W sX (VaRange false va n) (AArch64_MemSingle_read va n acc al) := by
  unfold AArch64_MemSingle_read
  exact vb_map _ (vb_ms_read o hw ha ram mem host wb hel rel data va n al false width
    (by simp) hq ord)

end ReadContract

variable (o : ReadOpen)
include o
variable {W : Footprint} {sX : State} {acc : AccessDescriptor}
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (hel : acc.el = EL0) (rel : Rel2.isReleaseAccType acc)
include hw ha ram mem host wb hel rel

theorem vb_ms_read (data : DataLoadAcc acc)
    (va : BitVec 64) (n : Nat) (al pair : Bool)
    (width : SizeOK n) (hp : pair = true → n = 8 ∨ n = 16)
    (hq : inQuantity16 va n) (ord : (acc.acqsc || acc.acqpc || acc.relsc) = true → al = true) :
    Bytes W sX (VaRange false va n) (AArch64_MemSingle_read__1 va n acc al pair) :=
  ReadContract.vb_ms_read o.asContract hw ha ram mem host wb hel rel data va n al pair width hp hq
    ord

theorem vb_ms_read0 (data : DataLoadAcc acc)
    (va : BitVec 64) (n : Nat) (al : Bool)
    (width : SizeOK n) (hq : inQuantity16 va n)
    (ord : (acc.acqsc || acc.acqpc || acc.relsc) = true → al = true) :
    Bytes W sX (VaRange false va n) (AArch64_MemSingle_read va n acc al) :=
  ReadContract.vb_ms_read0 o.asContract hw ha ram mem host wb hel rel data va n al width hq ord

end IsaWitness.Std.Leak.TypedMem
