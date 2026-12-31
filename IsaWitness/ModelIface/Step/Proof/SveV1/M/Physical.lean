/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Tools.ReadKind
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.Arch.Interface.SveV1.MLog
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.ReadWalkVA

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Leak.TypedMem IsaWitness.Std.Translate
namespace IsaWitness.Std.SveV1
set_option autoImplicit false

def byteAt (ad : AddressDescriptor) (acc : AccessDescriptor) (b : BitVec 8)
    (write : Bool) : ByteAccess :=
  ⟨ad.vaddress, ad.paddress.address.toNat, b, write, acc.streamingsve, false, IsaWitness.ReadKind.nt acc⟩

variable [IsaWitness.ModelIface.Step.StepFacts] (ad : AddressDescriptor)
  (acc : AccessDescriptor) (ti : Option TranslationInfo) (s : State) (v : BitVec 8)
  (kind : acc.acctype = .AccessType_SVE) (ram : isMMIO ad.paddress.address.toNat = false)
include kind ram

theorem physicalLoad (backed : s.mem.get? ad.paddress.address.toNat = some v) :
    PhysMemRead ad 1 acc ti s = .ok (CreatePhysMemRetStatus .Fault_None, v)
      { s with events := s.events.push (byteAt ad acc v false).logged } := by
  obtain ⟨hG, hU⟩ := readDataPage ram
  have hG' : (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb ad.paddress.address (Int.toNatChecked (↑(BitVec.length
        ad.paddress.address) - 1)) 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false := by
    have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
    rw [this]; exact hG
  have hU' : (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb ad.paddress.address (Int.toNatChecked (↑(BitVec.length
        ad.paddress.address) - 1)) 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false := by
    have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
    rw [this]; exact hU
  have hPM (n : Nat) : PhysMemRead ad n acc ti =
      (do
        let w__1 ← ConcurrencyInterfaceV1.sail_mem_read
          (read_request acc ti n ad.vaddress ad.paddress.address)
        pure (match w__1 with
          | Sail.Result.Ok (value, _) => (CreatePhysMemRetStatus Fault.Fault_None, value)
          | Sail.Result.Err statuscode =>
            (CreatePhysMemRetStatus statuscode,
              BitVec.castWidth (BitVec.zero (Int.toNatChecked (8 * ↑n)))))) := by
    rw [PhysMemRead.eq_def]; dsimp only
    split
    · next hc =>
      rw [Bool.and_eq_true] at hc
      exact absurd (hG'.symm.trans hc.2) Bool.false_ne_true
    · split
      · next hc => exact absurd (hU'.symm.trans hc) Bool.false_ne_true
      · rfl
  rw [hPM]
  let mkReq := fun k =>
    ({ access_kind := k, va := some ad.vaddress,
       pa := ad.paddress.address, translation := ti, size := 1,
       tag := false } :
      Mem_read_request 1 64 (BitVec 56) (Option TranslationInfo) arm_acc_type)
  have reqEq : read_request acc ti 1 ad.vaddress ad.paddress.address =
      mkReq (byteAt ad acc v false).kind :=
    congrArg mkReq (IsaWitness.ReadKind.sve acc kind)
  rw [reqEq]
  dsimp only [mkReq]
  simp only [PreSail.sail_mem_read, PreSail.logEvent, PreSail.readBytes, PreSail.readByte,
    bind, EStateM.bind, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get, backed]
  <;> rfl

theorem physicalStore :
    PhysMemWrite ad 1 acc ti v s = .ok (CreatePhysMemRetStatus .Fault_None)
      { s with
        events := s.events.push (byteAt ad acc v true).logged
        mem := s.mem.insert ad.paddress.address.toNat v } := by
  obtain ⟨hG, hU⟩ := readDataPage ram
  have hG' : (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb ad.paddress.address (Int.toNatChecked (↑(BitVec.length
        ad.paddress.address) - 1)) 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false := by
    have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
    rw [this]; exact hG
  have hU' : (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb ad.paddress.address (Int.toNatChecked (↑(BitVec.length
        ad.paddress.address) - 1)) 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false := by
    have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
    rw [this]; exact hU
  have hPM : PhysMemWrite ad 1 acc ti v =
      (do
        let w__1 ← ConcurrencyInterfaceV1.sail_mem_write
          (write_request acc ti 1 ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v))
        pure (match w__1 with
          | Sail.Result.Ok _ => CreatePhysMemRetStatus Fault.Fault_None
          | Sail.Result.Err statuscode => CreatePhysMemRetStatus statuscode)) := by
    rw [PhysMemWrite.eq_def]; dsimp only
    split
    · next hc =>
      rw [Bool.and_eq_true] at hc
      exact absurd (hG'.symm.trans hc.2) Bool.false_ne_true
    · split
      · next hc => exact absurd (hU'.symm.trans hc) Bool.false_ne_true
      · rfl
  rw [hPM]
  let mkReq := fun k =>
    ({ access_kind := k, va := some ad.vaddress,
       pa := ad.paddress.address, translation := ti, size := 1,
       value := some (Sail.BitVec.castWidth v), tag := none } :
      Mem_write_request 1 64 (BitVec 56) (Option TranslationInfo) arm_acc_type)
  have reqEq : write_request acc ti 1 ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v) =
      mkReq (byteAt ad acc v true).kind :=
    congrArg mkReq (IsaWitness.ReadKind.sve acc kind)
  rw [reqEq]
  dsimp only [mkReq]
  have one : v.extractLsb' 0 8 = v := by simp
  simp [PreSail.sail_mem_write, PreSail.logEvent, PreSail.writeBytes, PreSail.writeByte,
    bind, EStateM.bind, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    pure, EStateM.pure, List.ofFn_succ, one]
  <;> rfl

end IsaWitness.Std.SveV1
