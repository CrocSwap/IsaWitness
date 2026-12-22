/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0152
public import ArmFull.Fn.M0215
public import ArmFull.Fn.M0216
public import ArmFull.Fn.M1122
public import ArmFull.Fn.M1137
public import ArmFull.Fn.M1138
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Decode.Memory.MemoryCrossTerminalDefs
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryCrossTerminal

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.ReadCrossBytes
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
set_option autoImplicit false

/-- A crossing read either takes the exception at a lane after a completed prefix, or returns
the whole value. The faulting lane contributes no byte. Only the low bytes of a fault prefix
are specified. On success the little-endian projection uses the original state's endianness. -/
theorem memRead2_byteCross_indexed [IsaWitness.ModelIface.Step.StepFacts]
    {terminal : Nat → State → Prop} {s : State}
    {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (scope : IsaWitness.Std.Translate.InScope s va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises s)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t
      (fun b u => b = false ∧ Frame t u))
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
     = false) (crosses : ¬ inQuantity16 va n)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (Valid : Nat → Regs → Std.ExtHashMap Nat (BitVec 8) → Prop)
    (initial : Valid 0 s.regs s.mem)
    (Byte : Nat → BitVec 8 → Prop)
    (lane : ∀ i < n, ∀ (aligned : Bool) (t : State), t.regs = s.regs →
      Valid i t.regs t.mem →
      NormalOrTakenWith (terminal i) (AArch64_MemSingle_read (va + BitVec.ofNat 64 i) 1 acc aligned) t
        (fun x u => u.regs = s.regs ∧ Valid (i + 1) u.regs u.mem ∧ Byte i x)) :
    NormalOrTakenWith (fun u => ∃ i < n, terminal i u ∧ ∃ bytes : BitVec (n * 8),
        ∀ j < i, Byte j (bytes.extractLsb' (8 * j) 8))
      (Mem_read__2 va n acc pair false) s
      (fun x t => t.regs = s.regs ∧ Valid n t.regs t.mem ∧
        (runVal (BigEndian acc.acctype) s = some false →
          ∀ j < n, Byte j (x.extractLsb' (8 * j) 8))) :=
  IsaWitness.Std.Translate.Proof.memRead2_byteCross_indexed scope data memory guard width pair
    misaligned crosses noHalves Valid initial Byte lane

end IsaWitness.ModelIface.Step.Export.ReadCrossBytes
end
