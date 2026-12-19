/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.FlatDefs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.DataVATraceV3
public import IsaWitness.Cycle.Interface.UserMemFetch
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false

/-- Unproved L4A leaves from IsaWitness/Std at v10 d2e9743798. -/
structure ReadOpen : Prop where

  /-- OPEN Cycle/Proof/S3TypedWalkTraceV3.lean:27-65 -/
  walkV3 : ∀ {W : Footprint} {sX s : State} {va : BitVec 64}
      {size : Nat} {acc : AccessDescriptor} {write : Bool} (_ : Access va size acc write)
      (_ : DataMemoryBacked sX) (_ : ExecInvW W sX s) (_ : WBMap sX) (_ :
        (Register.__tlb_enabled.get s.regs = false ∧ featureAt s.regs .FEAT_RME = false) ∧
        Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
        _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
        _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
      (aligned : Bool) (u m : State) (ad : AddressDescriptor) (_ : u.regs = s.regs) (_ : u.mem =
        s.mem)
      (_ : AArch64_TranslateAddress va acc aligned size u = .ok ad m) (_ : IsFault ad = false),
      EventsPrefix u m ∧ dataVATraceV3 (eventDelta u m) = [] ∧
      NormalWB ad.memattrs ∧ Translate.isMMIO ad.paddress.address.toNat = false

  /-- OPEN Cycle/Proof/S3TypedWalkTrace.lean:45-102 -/
  walkV2 : ∀ {W : Footprint} {sX s : State} {va : BitVec 64}
      {size : Nat} {acc : AccessDescriptor} {write : Bool} (_ : Access va size acc write)
      (_ : DataMemoryBacked sX) (_ : ExecInvW W sX s) (_ : WBMap sX) (_ :
        (Register.__tlb_enabled.get s.regs = false ∧ featureAt s.regs .FEAT_RME = false) ∧
        Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
        _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
        _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
      (aligned : Bool) (u m : State) (ad : AddressDescriptor) (_ : u.regs = s.regs) (_ : u.mem =
        s.mem)
      (_ : AArch64_TranslateAddress va acc aligned size u = .ok ad m) (_ : IsFault ad = false),
      EventsPrefix u m ∧ dataVATraceV2 (eventDelta u m) = [] ∧
      NormalWB ad.memattrs ∧ Translate.isMMIO ad.paddress.address.toNat = false

  /-- OPEN UserView/Leak/Internal/Leak/TypedReadTraceV3.lean:20-33 -/
  singleV3 : ∀ (va : BitVec 64) (size : Nat) (acc : AccessDescriptor)
      (aligned ispair : Bool) (s t : State) (v : BitVec (size * 8))
      (_ : Access va size acc false)
      (_ : featureAt s.regs .FEAT_MTE2 = false)
      (_ : featureAt s.regs .FEAT_TME = false)
      (_ : Register.SPESampleInFlight.get s.regs = false)
      (_ : ∀ (u m : State) (ad : AddressDescriptor), u.regs = s.regs → u.mem = s.mem →
        AArch64_TranslateAddress va acc aligned size u = .ok ad m → IsFault ad = false →
        EventsPrefix u m ∧ dataVATraceV3 (eventDelta u m) = [] ∧
        NormalWB ad.memattrs ∧ Translate.isMMIO ad.paddress.address.toNat = false)
      (_ : AArch64_MemSingle_read__1 va size acc aligned ispair s = .ok v t),
      EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some va.toNat, size, false)]

  /-- OPEN UserView/Leak/Internal/Leak/TypedSingleTrace.lean:22-153 -/
  singleV2 : ∀ (va : BitVec 64) (size : Nat) (acc : AccessDescriptor)
      (aligned ispair : Bool) (s t : State) (v : BitVec (size * 8))
      (_ : Access va size acc false)
      (_ : featureAt s.regs .FEAT_MTE2 = false)
      (_ : featureAt s.regs .FEAT_TME = false)
      (_ : Register.SPESampleInFlight.get s.regs = false)
      (_ : ∀ (u m : State) (ad : AddressDescriptor), u.regs = s.regs → u.mem = s.mem →
        AArch64_TranslateAddress va acc aligned size u = .ok ad m → IsFault ad = false →
        EventsPrefix u m ∧ dataVATraceV2 (eventDelta u m) = [] ∧
        NormalWB ad.memattrs ∧ Translate.isMMIO ad.paddress.address.toNat = false)
      (_ : AArch64_MemSingle_read__1 va size acc aligned ispair s = .ok v t),
      EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) = [(some va.toNat, size, false)]

  /-- OPEN Cycle/Proof/S3TypedSingle.lean:22-53 -/
  readExec : ∀ {W : Footprint} {sX s : State} {t : State} {va : BitVec 64} {n : Nat} {acc :
    AccessDescriptor}
      {aligned pair : Bool} {v : BitVec (n * 8)} (_ : Access va n acc false) (_ : WriteFpOK W)
      (_ : sX.regs.PSTATE.nRW = 0#1) (_ : DataMemoryBacked sX) (_ : MemPremises sX)
      (_ : ExecInvW W sX s) (_ : DataLoadAcc acc)
      (_ : pair = true → n = 8 ∨ n = 16) (_ : inQuantity16 va n)
      (_ : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true)
      (_ : AArch64_MemSingle_read__1 va n acc aligned pair s = .ok v t),
      ExecInvW W sX t ∧ t.tags = s.tags

  /-- OPEN Cycle/Proof/S3TypedSingleBytes.lean:18-35 -/
  controls : ∀ {W : Footprint} {sX s : State} (_ : DataMemoryBacked sX) (_ : ExecInvW W sX s)
      (_ : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20),
      (Register.__tlb_enabled.get s.regs = false ∧ featureAt s.regs .FEAT_RME = false) ∧
      Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
      _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
      _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1

  /-- OPEN Cycle/Proof/S3MemStateFacts.lean:229-234 -/
  memory : ∀ {W : Footprint} {sX u : IsaWitness.Std.State}
      (_ : DataMemoryBacked sX) (_ : ExecInvW W sX u) (_ : Mem.Store.MemPremises sX),
      Mem.Store.MemPremises u

  /-- OPEN Cycle/Kit/Step/Internal/RunOK2.lean:534-536 -/
  same : ∀ {W : Footprint} {sX s t : State} (_ : t.regs = s.regs) (_ : t.mem = s.mem)
      (_ : t.tags = s.tags) (_ : ExecInvW W sX s), ExecInvW W sX t

  /-- OPEN Cycle/Proof/TypedBytesGates.lean:25-42 -/
  align : ∀ {W : Footprint} {sX : State} {acc : AccessDescriptor} (_ : DataMemoryBacked sX) (_ :
    MemPremises sX)
      (_ : acc.el = EL0) (_ : Rel2.isReleaseAccType acc)
      (_ : DataLoadAcc acc ∨ ArchExport.Mem.Store.DataStoreAcc acc) (va : BitVec 64) (n : Nat)
        (al : Bool)
      (_ : (acc.acqsc || acc.acqpc || acc.relsc) = true → al = true)
      (s : State) (_ : ExecInvW W sX s),
      Runs (if !al then AArch64_UnalignedAccessFaults acc va n else pure false) s
        (fun b t => b = false ∧ Frame s t)

  /-- OPEN Cycle/Proof/TypedBytesGates.lean:44-53 -/
  endian : ∀ {W : Footprint} {sX : State} {acc : AccessDescriptor} (_ : DataMemoryBacked sX) (_
    : Rel2.isReleaseAccType acc)
      (s : State) (_ : ExecInvW W sX s),
      Runs (BigEndian acc.acctype) s (fun b t => b = false ∧ Frame s t)

  /-- OPEN UserView/Leak/Internal/Leak/Flat/FlatRead.lean:57-108
  SUSPECT-FALSE (D1172, Alias.lean). A read-only mapping can expose another leaf's AF byte.
  See ReadOpenV2.flatRead for the version with read-address separation. -/
  flat : ∀ {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool}
      {v : BitVec (n * 8)} (_ : ReadReady s va acc n pair) (_ : DescDisjoint s)
      (_ : (Mem.Call.readP va n acc pair).run s = .ok v t ∨
        (pair = false ∧ (Mem.Call.read va n acc).run s = .ok (cast (by rfl) v) t)),
      (∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (v.extractLsb' (8 * i) 8)) ∧
      (∀ x : BitVec 64, x.getLsbD 55 = false → el0ReadByte? t x = el0ReadByte? s x)

  /-- OPEN Cycle/Proof/FlatDescRead.lean:16-18 -/
  disjoint : ∀ {W : Footprint} {sX s : State} (_ : DescDisjoint sX)
      (_ : ExecInvW W sX s), DescDisjoint s

end IsaWitness.Std.Leak.TypedMem
