/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.DefsP.T1
public import IsaWitness.Base.Interface.ByteLog
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.AtomicWriteLog.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutCall.Defs
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.AtomicWriteLog

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.AtomicWriteLog
set_option autoImplicit false

theorem atomic_log :
    ∀ {n : Nat} (r : ArmFull.Regs) (va : BitVec (64 : Nat)) (acc : ArmFull.AccessDescriptor)
      (cmp op old : BitVec (HMul.hMul.{0, 0, 0} (8 : Nat) n)),
      have c := IsaWitness.Std.Call.mem (IsaWitness.Std.Mem.Call.atomic va cmp op acc);
      have res := IsaWitness.Std.Mem.Store.Atomic.result acc.modop old cmp op;
      Eq.{1}
        (Prod.mk.{0, 0} (IsaWitness.Std.Leak.plainAccsR r c old)
          (IsaWitness.Std.Leak.atomicWritesR r c old))
        (ite.{1} (Eq.{1} (Prod.fst.{0, 0} res) Bool.true)
          (Prod.mk.{0, 0}
            (List.cons.{0} (Prod.mk.{0, 0} Bool.false (Prod.mk.{0, 0} va n)) List.nil.{0})
            List.nil.{0})
          (Prod.mk.{0, 0}
            (List.cons.{0} (Prod.mk.{0, 0} Bool.false (Prod.mk.{0, 0} va n))
              (List.cons.{0} (Prod.mk.{0, 0} Bool.true (Prod.mk.{0, 0} va n)) List.nil.{0}))
            (IsaWitness.Std.ByteLog.byteWrites va (Prod.snd.{0, 0} res) n))) :=
  @_root_.IsaWitness.Std.Leak.atomic_log

theorem else_eq.{u} :
    ∀ {motive : (a : Type) → IsaWitness.Std.Call a → Sort u} {a : Type} (t : IsaWitness.Std.Call a)
      (mem : {α : Type} → (c : IsaWitness.Std.Mem.Call α) → motive α (IsaWitness.Std.Call.mem c))
      («else» : Nat.hasNotBit (nat_lit 1) t.ctorIdx → motive a t)
      (h : Nat.hasNotBit (nat_lit 1) t.ctorIdx),
      Eq.{u} (IsaWitness.Std.Leak.plainAccsR._sparseCasesOn_1.{u} t mem «else») («else» h) :=
  @_root_.IsaWitness.Std.Leak.plainAccsR._sparseCasesOn_1.else_eq.{u}

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.AtomicWriteLog
