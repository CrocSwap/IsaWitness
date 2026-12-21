/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0049
public import ArmFull.Fn.M0119
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.SveDataEvent
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.ZeroEventKind

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.UserZeroEvent
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem accKind_dcZero_not_sve :
    ∀ {acc : ArmFull.AccessDescriptor},
      @Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_DCZero →
        ∀ (b : Bool),
          @Ne.{1} (Sail.ConcurrencyInterfaceV1.Access_kind ArmFull.arm_acc_type)
            (ArmFull.Functions.AccessDescriptor_to_Access_kind acc)
            (@Sail.ConcurrencyInterfaceV1.Access_kind.AK_arch ArmFull.arm_acc_type
              (ArmFull.arm_acc_type.SAcc_SVE b)) :=
  @_root_.IsaWitness.Std.Leak.accKind_dcZero_not_sve

theorem sveDataEvent_dcZero_write :
    ∀ {acc : ArmFull.AccessDescriptor},
      @Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_DCZero →
        ∀ (pa n : Nat) (va : Option.{0} Nat)
          (v :
            Option.{0}
              (BitVec
                (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                  (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) n)))
          (tag : Bool),
          @Eq.{1} Bool
            (IsaWitness.Std.Leak.sveDataEvent
              (@Sail.ConcurrencyInterfaceV1.Event.memWrite ArmFull.instArch_armFull pa n va
                (ArmFull.Functions.AccessDescriptor_to_Access_kind acc) v
                (@Option.some.{0} Bool tag)))
            Bool.false :=
  @_root_.IsaWitness.Std.Leak.sveDataEvent_dcZero_write

theorem sveDataEvent_dcZero_read :
    ∀ {acc : ArmFull.AccessDescriptor},
      @Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_DCZero →
        ∀ (pa n : Nat) (va : Option.{0} Nat) (tag : Bool),
          @Eq.{1} Bool
            (IsaWitness.Std.Leak.sveDataEvent
              (@Sail.ConcurrencyInterfaceV1.Event.memRead ArmFull.instArch_armFull pa n va
                (ArmFull.Functions.AccessDescriptor_to_Access_kind acc) tag))
            Bool.false :=
  @_root_.IsaWitness.Std.Leak.sveDataEvent_dcZero_read

theorem sveDataEvent_dcZero_request :
    ∀ {acc : ArmFull.AccessDescriptor},
      @Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_DCZero →
        ∀ {n : Nat} (ti : Option.{0} ArmFull.TranslationInfo)
          (va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
          (pa : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 56) (instOfNatNat (nat_lit 56))))
          (v :
            BitVec
              (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) n)),
          have req := ArmFull.Functions.write_request acc ti n va pa v;
          @Eq.{1} Bool
            (IsaWitness.Std.Leak.sveDataEvent
              (@Sail.ConcurrencyInterfaceV1.Event.memWrite ArmFull.instArch_armFull
                (@BitVec.toNat (@OfNat.ofNat.{0} Nat (nat_lit 56) (instOfNatNat (nat_lit 56)))
                  (@Sail.ConcurrencyInterfaceV1.Mem_write_request.pa n
                    (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 56) (instOfNatNat (nat_lit 56))))
                    (Option.{0} ArmFull.TranslationInfo) ArmFull.arm_acc_type req))
                n
                (@Option.map.{0, 0}
                  (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat
                  (fun
                      (x :
                        BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) =>
                    @BitVec.toNat (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      x)
                  (@Sail.ConcurrencyInterfaceV1.Mem_write_request.va n
                    (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 56) (instOfNatNat (nat_lit 56))))
                    (Option.{0} ArmFull.TranslationInfo) ArmFull.arm_acc_type req))
                (@Sail.ConcurrencyInterfaceV1.Mem_write_request.access_kind n
                  (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                  (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 56) (instOfNatNat (nat_lit 56))))
                  (Option.{0} ArmFull.TranslationInfo) ArmFull.arm_acc_type req)
                (@Sail.ConcurrencyInterfaceV1.Mem_write_request.value n
                  (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                  (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 56) (instOfNatNat (nat_lit 56))))
                  (Option.{0} ArmFull.TranslationInfo) ArmFull.arm_acc_type req)
                (@Sail.ConcurrencyInterfaceV1.Mem_write_request.tag n
                  (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                  (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 56) (instOfNatNat (nat_lit 56))))
                  (Option.{0} ArmFull.TranslationInfo) ArmFull.arm_acc_type req)))
            Bool.false :=
  @_root_.IsaWitness.Std.Leak.sveDataEvent_dcZero_request

end IsaWitness.ModelIface.Step.Export.UserZeroEvent
