/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0214
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Arch.Exception.Internal.VectorBits81

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.VectorBits81
set_option autoImplicit false

theorem branchBits81 :
    ∀ {a pc : BitVec (64 : Nat)} {el : BitVec (2 : Nat)} {s t : IsaWitness.Std.State},
      Eq.{1} (ArmFull.Functions.AArch64_BranchAddr a el s) (EStateM.Result.ok.{0} pc t) →
        Eq.{1} (BitVec.extractLsb' (7 : Nat) (2 : Nat) pc)
          (BitVec.extractLsb' (7 : Nat) (2 : Nat) a) :=
  @_root_.IsaWitness.Std.Exception.branchBits81

theorem receiptBits81 :
    ∀ {s t : IsaWitness.Std.State} {el : BitVec (2 : Nat)} {rec : ArmFull.ExceptionRecord}
      {ret : BitVec (64 : Nat)} {off : Int} {sub : IsaWitness.Std.Exception.SubFootprints},
      IsaWitness.Std.Exception.Iesb.Receipt sub el rec ret off s t →
        Or (Eq.{1} off (128 : Int)) (Or (Eq.{1} off (256 : Int)) (Eq.{1} off (384 : Int))) →
          Eq.{1} (BitVec.extractLsb' (7 : Nat) (2 : Nat) t.regs._PC)
            (BitVec.extractLsb' (7 : Nat) (2 : Nat) (BitVec.ofInt (11 : Nat) off)) :=
  @_root_.IsaWitness.Std.Exception.receiptBits81

theorem receiptSyncLow :
    ∀ {s t : IsaWitness.Std.State} {el : BitVec (2 : Nat)} {rec : ArmFull.ExceptionRecord}
      {ret : BitVec (64 : Nat)} {sub : IsaWitness.Std.Exception.SubFootprints},
      IsaWitness.Std.Exception.Iesb.Receipt sub el rec ret (0 : Int) s t →
        Eq.{1} (BitVec.extractLsb' (0 : Nat) (9 : Nat) t.regs._PC)
          (BitVec.ofNat (9 : Nat) (0 : Nat)) :=
  @_root_.IsaWitness.Std.Exception.receiptSyncLow

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.VectorBits81
