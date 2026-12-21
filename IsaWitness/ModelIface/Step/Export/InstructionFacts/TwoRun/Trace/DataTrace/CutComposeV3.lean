/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutV3Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TraceBytes
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CutComposeV3

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.CutComposeV3
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem after_done :
    ∀ {s t z : IsaWitness.Std.State}
      {L K :
        List.{0}
          (Prod.{0, 0} Bool
            (Prod.{0, 0} (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              Nat))}
      {k : Nat}
      {W V :
        List.{0}
          (Prod.{0, 0} (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))},
      IsaWitness.Std.Leak.MemFaultCutV3 s t L
          (@List.length.{0} IsaWitness.Std.Leak.VByte (IsaWitness.Std.Leak.accBytes L)) W →
        IsaWitness.Std.Leak.MemFaultCutV3 t z K k V →
          IsaWitness.Std.Leak.MemFaultCutV3 s z
            (@HAppend.hAppend.{0, 0, 0}
              (List.{0}
                (Prod.{0, 0} Bool
                  (Prod.{0, 0}
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat)))
              (List.{0}
                (Prod.{0, 0} Bool
                  (Prod.{0, 0}
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat)))
              (List.{0}
                (Prod.{0, 0} Bool
                  (Prod.{0, 0}
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat)))
              (@instHAppendOfAppend.{0}
                (List.{0}
                  (Prod.{0, 0} Bool
                    (Prod.{0, 0}
                      (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      Nat)))
                (@List.instAppend.{0}
                  (Prod.{0, 0} Bool
                    (Prod.{0, 0}
                      (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      Nat))))
              L K)
            (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
              (@List.length.{0} IsaWitness.Std.Leak.VByte (IsaWitness.Std.Leak.accBytes L)) k)
            (@HAppend.hAppend.{0, 0, 0}
              (List.{0}
                (Prod.{0, 0}
                  (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                  (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))
              (List.{0}
                (Prod.{0, 0}
                  (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                  (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))
              (List.{0}
                (Prod.{0, 0}
                  (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                  (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))
              (@instHAppendOfAppend.{0}
                (List.{0}
                  (Prod.{0, 0}
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))
                (@List.instAppend.{0}
                  (Prod.{0, 0}
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))))
              W V) :=
  @_root_.IsaWitness.Std.Leak.MemFaultCutV3.after_done

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.CutComposeV3
