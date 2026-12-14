/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6ReadGates

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false

structure ReadWalkOpen : Prop where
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

structure ReadSingleOpen : Prop where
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

structure ReadExecOpen : Prop where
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

structure ReadLegacyMapOpen : Prop where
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

/-- The gate-free obligations, grouped so the remaining proofs can be supplied independently. -/
structure ReadOpenV3 : Prop extends
    ReadWalkOpen, ReadSingleOpen, ReadExecOpen, ReadLegacyMapOpen

theorem ReadOpenV3.toReadOpenV2
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [mr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MemReadPair.Facts]
    [su : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [be : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
    [sp : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    (o : ReadOpenV3) : ReadOpenV2 where
  walkV3 := o.walkV3
  walkV2 := o.walkV2
  singleV3 := o.singleV3
  singleV2 := o.singleV2
  readExec := o.readExec
  align := readAlign
  endian := readEndian
  flat := o.flat
  disjoint := o.disjoint

end IsaWitness.Std.Leak.TypedMem
