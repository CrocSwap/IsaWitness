/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M1138
public import ArmFull.Fn.M1197
public import IsaWitness.ModelIface.Arch.Memory.CallFootprintOk.Ok15BaseDefs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.MemWriteOk15

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.CallFootprintOk.MemWriteOk15
set_option autoImplicit false

theorem memWritePO_ok15_agree :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] (va : BitVec (64 : Nat)) (sz : Nat)
      (acc : ArmFull.AccessDescriptor) (ispair hi : Bool)
      (v : BitVec (HMul.hMul.{0, 0, 0} sz (8 : Nat))) (s t : IsaWitness.Std.State) (u : Unit),
      Ne.{1} (s.regs.bank_Int ArmFull.Bank_Int.NUM_BREAKPOINTS) (-1 : Int) →
        Ne.{1} (s.regs.bank_Int ArmFull.Bank_Int.NUM_WATCHPOINTS) (-1 : Int) →
          Ne.{1} (s.regs.bank_Int ArmFull.Bank_Int.__num_ctx_breakpoints) (-1 : Int) →
            Eq.{1} (ArmFull.Functions.Mem_set__2 va sz acc ispair hi v s)
                (EStateM.Result.ok.{0} u t) →
              ∀ (l : IsaWitness.Std.Loc),
                (∀ (x : IsaWitness.Std.Loc),
                    Membership.mem.{0, 0} IsaWitness.Std.Mem.CallFootprintOk.memReadOkWrites15 x →
                      Eq.{1} (x.overlaps l) Bool.false) →
                  IsaWitness.Std.Agree (List.cons.{0} l List.nil.{0}) s.regs t.regs :=
  @_root_.IsaWitness.Std.Mem.CallFootprintOk.memWritePO_ok15_agree

theorem memWriteP_ok15_agree :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] (va : BitVec (64 : Nat)) (sz : Nat)
      (acc : ArmFull.AccessDescriptor) (ispair : Bool)
      (v : BitVec (HMul.hMul.{0, 0, 0} sz (8 : Nat))) (s t : IsaWitness.Std.State) (u : Unit),
      Ne.{1} (s.regs.bank_Int ArmFull.Bank_Int.NUM_BREAKPOINTS) (-1 : Int) →
        Ne.{1} (s.regs.bank_Int ArmFull.Bank_Int.NUM_WATCHPOINTS) (-1 : Int) →
          Ne.{1} (s.regs.bank_Int ArmFull.Bank_Int.__num_ctx_breakpoints) (-1 : Int) →
            Eq.{1} (ArmFull.Functions.Mem_set__1 va sz acc ispair v s)
                (EStateM.Result.ok.{0} u t) →
              ∀ (l : IsaWitness.Std.Loc),
                (∀ (x : IsaWitness.Std.Loc),
                    Membership.mem.{0, 0} IsaWitness.Std.Mem.CallFootprintOk.memReadOkWrites15 x →
                      Eq.{1} (x.overlaps l) Bool.false) →
                  IsaWitness.Std.Agree (List.cons.{0} l List.nil.{0}) s.regs t.regs :=
  @_root_.IsaWitness.Std.Mem.CallFootprintOk.memWriteP_ok15_agree

theorem memWrite_ok15_agree :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] (va : BitVec (64 : Nat)) (sz : Nat)
      (acc : ArmFull.AccessDescriptor) (v : BitVec (HMul.hMul.{0, 0, 0} sz (8 : Nat)))
      (s t : IsaWitness.Std.State) (u : Unit),
      Ne.{1} (s.regs.bank_Int ArmFull.Bank_Int.NUM_BREAKPOINTS) (-1 : Int) →
        Ne.{1} (s.regs.bank_Int ArmFull.Bank_Int.NUM_WATCHPOINTS) (-1 : Int) →
          Ne.{1} (s.regs.bank_Int ArmFull.Bank_Int.__num_ctx_breakpoints) (-1 : Int) →
            Eq.{1} (ArmFull.Functions.Mem_set va sz acc v s) (EStateM.Result.ok.{0} u t) →
              ∀ (l : IsaWitness.Std.Loc),
                (∀ (x : IsaWitness.Std.Loc),
                    Membership.mem.{0, 0} IsaWitness.Std.Mem.CallFootprintOk.memReadOkWrites15 x →
                      Eq.{1} (x.overlaps l) Bool.false) →
                  IsaWitness.Std.Agree (List.cons.{0} l List.nil.{0}) s.regs t.regs :=
  @_root_.IsaWitness.Std.Mem.CallFootprintOk.memWrite_ok15_agree

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.CallFootprintOk.MemWriteOk15
