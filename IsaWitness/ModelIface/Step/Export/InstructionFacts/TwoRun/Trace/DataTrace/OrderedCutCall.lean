/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import IsaWitness.Base.Interface.ByteLog
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.ProjStep.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.CallLogs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.CutCoupled
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.FaultCutDefs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutCall.Defs
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.OrderedCutCall

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.OrderedCutCall
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem call_abort :
    ∀ {H : IsaWitness.Std.UserView.Handler} {A : IsaWitness.Std.Leak.AccFnR}
      {W : IsaWitness.Std.Leak.WriteFnR} {α : Type}
      {c : IsaWitness.Std.State → IsaWitness.Std.Call α} {k : α → IsaWitness.Std.Prog}
      {s f t g : IsaWitness.Std.State} {v : α} {i : Nat}
      {wr :
        List.{0}
          (Prod.{0, 0} (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))},
      @Eq.{1}
          (EStateM.Result.{0} (Sail.Error ArmFull.exception)
            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
            α)
          (@H α (c f) f)
          (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
            α v g) →
        @Eq.{1}
            (EStateM.Result.{0} (Sail.Error ArmFull.exception)
              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
              α)
            (@IsaWitness.Std.Call.run α (c s) s)
            (@EStateM.Result.error.{0} (Sail.Error ArmFull.exception)
              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
              α
              (@Sail.Error.User ArmFull.exception
                (ArmFull.exception.Error_ExceptionTaken Unit.unit))
              t) →
          IsaWitness.Std.Leak.MemAbortCut s t
              (@A α
                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull f)
                (c f) v)
              i wr →
            @List.IsPrefix.{0}
                (Prod.{0, 0}
                  (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                  (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                wr
                (@W α
                  (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull f)
                  (c f) v) →
              IsaWitness.Std.Leak.CutCoupled (fun {α : Type} => @H α) (fun {α : Type} => @A α)
                (fun {α : Type} => @W α) (@IsaWitness.Std.Prog.call α c k) s f :=
  @_root_.IsaWitness.Std.Leak.CutCoupled.call_abort

theorem call_ok :
    ∀ {H : IsaWitness.Std.UserView.Handler} {A : IsaWitness.Std.Leak.AccFnR}
      {W : IsaWitness.Std.Leak.WriteFnR} {α : Type}
      {c : IsaWitness.Std.State → IsaWitness.Std.Call α} {k : α → IsaWitness.Std.Prog}
      {s f t g : IsaWitness.Std.State} {v : α},
      @Eq.{1}
          (EStateM.Result.{0} (Sail.Error ArmFull.exception)
            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
            α)
          (@H α (c f) f)
          (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
            α v g) →
        @Eq.{1}
            (EStateM.Result.{0} (Sail.Error ArmFull.exception)
              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
              α)
            (@IsaWitness.Std.Call.run α (c s) s)
            (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
              α v t) →
          IsaWitness.Std.Leak.MemDoneCut s t
              (@A α
                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull f)
                (c f) v)
              (@W α
                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull f)
                (c f) v) →
            IsaWitness.Std.Leak.CutCoupled (fun {α : Type} => @H α) (fun {α : Type} => @A α)
                (fun {α : Type} => @W α) (k v) t g →
              IsaWitness.Std.Leak.CutCoupled (fun {α : Type} => @H α) (fun {α : Type} => @A α)
                (fun {α : Type} => @W α) (@IsaWitness.Std.Prog.call α c k) s f :=
  @_root_.IsaWitness.Std.Leak.CutCoupled.call_ok

theorem store_abort :
    ∀ {H : IsaWitness.Std.UserView.Handler} {s f t g : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))} {n i : Nat}
      {a : ArmFull.AccessDescriptor}
      {w :
        BitVec
          (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
            (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))}
      {op : IsaWitness.Std.State → IsaWitness.Std.Call Unit} {cont : Unit → IsaWitness.Std.Prog},
      Or
          (@Eq.{2} (IsaWitness.Std.Call Unit) (op f)
            (@IsaWitness.Std.Call.mem Unit (IsaWitness.Std.Mem.Call.write va n a w)))
          (Or
            (@Exists.{1} Bool fun (p : Bool) =>
              @Eq.{2} (IsaWitness.Std.Call Unit) (op f)
                (@IsaWitness.Std.Call.mem Unit (IsaWitness.Std.Mem.Call.writeP va n a p w)))
            (@Exists.{1} Bool fun (p : Bool) =>
              @Exists.{1} Bool fun (hi : Bool) =>
                @Eq.{2} (IsaWitness.Std.Call Unit) (op f)
                  (@IsaWitness.Std.Call.mem Unit
                    (IsaWitness.Std.Mem.Call.writePO va n a p hi w)))) →
        @Eq.{1}
            (EStateM.Result.{0} (Sail.Error ArmFull.exception)
              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
              Unit)
            (@H Unit (op f) f)
            (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
              Unit Unit.unit g) →
          @Eq.{1}
              (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                Unit)
              (@IsaWitness.Std.Call.run Unit (op s) s)
              (@EStateM.Result.error.{0} (Sail.Error ArmFull.exception)
                (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                Unit
                (@Sail.Error.User ArmFull.exception
                  (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                t) →
            IsaWitness.Std.Leak.MemAbortCut s t
                (@List.cons.{0}
                  (Prod.{0, 0} Bool
                    (Prod.{0, 0}
                      (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      Nat))
                  (@Prod.mk.{0, 0} Bool
                    (Prod.{0, 0}
                      (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat)
                    Bool.true
                    (@Prod.mk.{0, 0}
                      (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat
                      va n))
                  (@List.nil.{0}
                    (Prod.{0, 0} Bool
                      (Prod.{0, 0}
                        (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        Nat))))
                i
                (@IsaWitness.Std.ByteLog.byteWrites
                  (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                    (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) n)
                  va
                  (@BitVec.cast
                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
                      (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                      (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) n)
                    (Nat.mul_comm n (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                    w)
                  i) →
              @LE.le.{0} Nat instLENat i n →
                IsaWitness.Std.Leak.CutCoupled (fun {α : Type} => @H α)
                  (fun {α : Type} => @IsaWitness.Std.Leak.plainAccsR α)
                  (fun {α : Type} => @IsaWitness.Std.Leak.plainWritesR α)
                  (@IsaWitness.Std.Prog.call Unit op cont) s f :=
  @_root_.IsaWitness.Std.Leak.CutCoupled.store_abort

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.OrderedCutCall
