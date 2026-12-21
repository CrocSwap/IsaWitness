/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreUnaligned
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Arch.Fetch.Internal.L3A.AsyncScope

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.AsyncScope
set_option autoImplicit false

theorem memPremises_of_regs :
    ∀ [inst : IsaWitness.ModelIface.ModelFacts.ForArch]
      [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
      [h : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
      {s t : IsaWitness.Std.State},
      IsaWitness.Std.Mem.Store.MemPremises s →
        Eq.{1} s.regs.PSTATE.EL (BitVec.ofNat (2 : Nat) (0 : Nat)) →
          Eq.{1} t.regs s.regs → IsaWitness.Std.Mem.Store.MemPremises t :=
  @_root_.IsaWitness.ModelIface.Arch.L3A.memPremises_of_regs

theorem scope_of_walk :
    ∀ [IsaWitness.ModelIface.ModelFacts.ForArch]
      [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] {s t : IsaWitness.Std.State}
      {va : BitVec (64 : Nat)} {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        Eq.{1} t.regs s.regs →
          Eq.{1}
              (IsaWitness.Std.Translate.translate c (IsaWitness.Std.Translate.memOf t)
                (IsaWitness.Std.Translate.accessOf acc Bool.true) va)
              (IsaWitness.Std.Translate.translate c (IsaWitness.Std.Translate.memOf s)
                (IsaWitness.Std.Translate.accessOf acc Bool.true) va) →
            (∀ (a : Nat),
                Membership.mem.{0, 0}
                    (IsaWitness.Std.Translate.translate c (IsaWitness.Std.Translate.memOf s)
                        (IsaWitness.Std.Translate.accessOf acc Bool.true) va).reads
                    a →
                  ∀ (i : Nat),
                    LT.lt.{0} i (8 : Nat) →
                      Eq.{1} (Std.ExtHashMap.get?.{0, 0} t.mem (HAdd.hAdd.{0, 0, 0} a i))
                        (Std.ExtHashMap.get?.{0, 0} s.mem (HAdd.hAdd.{0, 0, 0} a i))) →
              IsaWitness.Std.Translate.InScope t va acc c :=
  @_root_.IsaWitness.ModelIface.Arch.L3A.scope_of_walk

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.AsyncScope
