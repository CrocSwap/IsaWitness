/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6ReadExec
public import IsaWitness.ModelIface.Step.Export.L6DataCut

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false


open IsaWitness.Cycle.Proof.L6.L3A
open IsaWitness.Std.Cycle.Proof.S3V2Surge

/-- The corrected read path needs only the walk and single-read trace obligations. -/
structure ReadTraceOpen : Prop extends ReadWalkOpen, ReadSingleOpen

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
variable [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
variable [IsaWitness.ModelIface.Step.S3DcKit.Facts]
variable [IsaWitness.ModelIface.Step.S3Straddle.Facts]
variable [IsaWitness.ModelIface.Arch.S3Straddle.Facts]

theorem ReadOpenV2.corrected (o : ReadTraceOpen) : ReadContract ReadDescDisjoint where
  walkV3 := o.walkV3
  walkV2 := o.walkV2
  singleV3 := o.singleV3
  singleV2 := o.singleV2
  readExec := TypedMem.readExec
  controls := readControls
  memory := memPremises_of_execInvW'
  same := readSame
  align := readAlign
  endian := readEndian
  flat := ReadOpenV2.flatRead
  disjoint := readDisjointAtCall

variable (o : ReadTraceOpen)
include o
variable {W : Footprint} {sX : State} {acc : AccessDescriptor}
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX)
include hw ha ram mem host wb

theorem ReadOpenV2.memRead_doneCut {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {pair :
  Bool}
    {v : BitVec (n * 8)} (hR : ReadReady s va acc n pair) (hdis : ReadDescDisjoint s)
    (hrun : (Mem.Call.readP va n acc pair).run s = .ok v t ∨
      (pair = false ∧ (Mem.Call.read va n acc).run s = .ok (cast (by rfl) v) t))
    (inv : ExecInvW W sX s) :
    ExecInvW W sX t ∧ MemDoneCut s t [(false, va, n)] [] ∧
      ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (v.extractLsb' (8 * i) 8) :=
  ReadContract.memRead_doneCut (ReadOpenV2.corrected o) hw ha ram mem host wb hR hdis hrun inv

theorem ReadOpenV2.memRead_doneCutV3 {s t : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {pair :
  Bool}
    {v : BitVec (n * 8)} (hR : ReadReady s va acc n pair) (hdis : ReadDescDisjoint s)
    (hrun : (Mem.Call.readP va n acc pair).run s = .ok v t ∨
      (pair = false ∧ (Mem.Call.read va n acc).run s = .ok (cast (by rfl) v) t))
    (inv : ExecInvW W sX s) :
    ExecInvW W sX t ∧ MemFaultCutV3 s t [(false, va, n)] (accBytes [(false, va, n)]).length [] ∧
      ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (v.extractLsb' (8 * i) 8) :=
  ReadContract.memRead_doneCutV3 (ReadOpenV2.corrected o) hw ha ram mem host wb hR hdis hrun inv

theorem ReadOpenV2.memRead_descCut {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {pair :
  Bool}
    {v : BitVec (n * 8)} (hR : ReadReady s va acc n pair) (hdis : ReadDescDisjoint sX)
    (hrun : (Mem.Call.readP va n acc pair).run s = .ok v t ∨
      (pair = false ∧ (Mem.Call.read va n acc).run s = .ok (cast (by rfl) v) t))
    (inv : ExecInvW W sX s) :
    ExecInvW W sX t ∧ ReadDescDisjoint t ∧ MemDoneCut s t [(false, va, n)] [] ∧
      ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (v.extractLsb' (8 * i) 8) :=
  ReadContract.memRead_descCut (ReadOpenV2.corrected o) hw ha ram mem host wb hR hdis hrun inv

theorem ReadOpenV2.coupleReadP {H : Handler} {s t f g : State} {va : BitVec 64} {n : Nat}
    {pair : Bool} {v u : BitVec (n * 8)} {op : State → Call (BitVec (n * 8))}
    {k : BitVec (n * 8) → Prog} {bytes : Nat → BitVec 8}
    (realOp : op s = .mem (.readP va n acc pair))
    (flatOp : op f = .mem (.readP va n acc pair))
    (ready : ReadReady s va acc n pair) (dis : ReadDescDisjoint sX)
    (inv : ExecInvW W sX s)
    (real : (op s).run s = .ok v t) (flat : H (op f) f = .ok u g)
    (value : u.toNat = FlatLE.leVal bytes va.toNat n)
    (agree : ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (bytes (va.toNat + i)))
    (next : ExecInvW W sX t → ReadDescDisjoint t →
      CutCoupled H plainAccsR plainWritesR (k v) t g) :
    CutCoupled H plainAccsR plainWritesR (.call op k) s f :=
  ReadContract.coupleReadP (ReadOpenV2.corrected o) hw ha ram mem host wb
    realOp flatOp ready dis inv real flat value agree next

end IsaWitness.Std.Leak.TypedMem
