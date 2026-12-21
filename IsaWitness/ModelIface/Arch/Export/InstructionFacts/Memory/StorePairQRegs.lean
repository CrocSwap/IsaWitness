/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0152
public import ArmFull.Fn.M0215
public import ArmFull.Fn.M1138
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Tail
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Arch.Memory.Internal.StorePairQRegs
public import IsaWitness.ModelIface.Arch.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Memory.Defs.MemPlanStmt

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem IsaWitness.Std.Mem.Store
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.StorePairQRegs
set_option autoImplicit false

theorem storePairQ_regs [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (hi : Bool)
    (v : BitVec (n * 8)) (c : Cfg) (plan : List (Nat × Option LeafUpdate))
    (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn8 : n = 8 ∨ n = 16) (hal2 : isAligned va (n / 2) = true) (hq : inQuantity16 va n)
    (hplan : writePlan s va n = some plan)
    (hmmio : ∀ p ∈ plan, isMMIO p.1 = false) (hwrapP : ∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56)
    (hdesc : ∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
      ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
        ∀ p ∈ plan, p.1 ≠ a + j)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
        assumption) :
    ∃ s', Mem_set__2 va n acc true hi v s = .ok () s' ∧ s'.regs = s.regs ∧
      s'.mem = (plan.zipIdx).foldl (fun m (p, i) =>
        let m := applyUpdate c.ee m p.2
        m.insert p.1 ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8)) s.mem ∧
      ∀ i < plan.length, ∀ k < plan.length, plan[i]!.1 = plan[k]!.1 → i = k :=
  IsaWitness.Std.Mem.Store.storePairQ_regs s va acc n hi v c plan I A M hn8 hal2 hq hplan
    hmmio hwrapP hdesc hle hv

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.StorePairQRegs
