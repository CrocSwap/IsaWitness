/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.StepExports
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0215
public import ArmFull.Fn.M1138
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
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
public import IsaWitness.ModelIface.Arch.Memory.Defs.CallFootprintFrames.Shared
public import IsaWitness.ModelIface.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Arch.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Arch.Memory.Internal.MemSet2
import IsaWitness.ModelIface.Arch.Memory.Internal.MemSet2D

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.MemSet2D
set_option autoImplicit false

theorem memSet2_plan_plain [IsaWitness.ModelIface.ModelFacts.ForArch]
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
    (s : IsaWitness.Std.State) (va : BitVec 64) (acc : ArmFull.AccessDescriptor) (n : Nat)
    (ispair hi : Bool) (v : BitVec (n * 8)) (c : IsaWitness.Std.Translate.Cfg)
    (plan : List (Nat × Option IsaWitness.Std.Translate.LeafUpdate))
    (I : IsaWitness.Std.Translate.InScope s va acc c) (A : IsaWitness.Std.Mem.Store.StoreAcc acc)
    (M : IsaWitness.Std.Mem.Store.MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hp : ispair = true → (n = 8 ∨ n = 16) ∧ hi = false)
    (hsame : ∀ i < n, IsaWitness.Std.Translate.InScope s (va + BitVec.ofNat 64 i) acc c)
    (hplan : IsaWitness.Std.Mem.Store.writePlan s va n = some plan)
    (hok : IsaWitness.Std.Mem.Store.PlanOk s va acc n plan)
    (hle : IsaWitness.Std.Translate.runVal (ArmFull.Functions.BigEndian acc.acctype) s = some false) :
    ∃ s', ArmFull.Functions.Mem_set__2 va n acc ispair hi v s = .ok () s' ∧
      (∀ l : { l : IsaWitness.Std.Loc // ∀ w ∈ IsaWitness.Std.Mem.CallFootprintFrames.memCallWrites, w.overlaps l = false },
        IsaWitness.Std.Mem.CallFootprintFrames.memOutside s' l = IsaWitness.Std.Mem.CallFootprintFrames.memOutside s l) ∧
      s'.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, IsaWitness.Std.Translate.cfgAt s' x = IsaWitness.Std.Translate.cfgAt s x) ∧
      s'.mem = (plan.zipIdx).foldl (fun m (p, i) =>
        let m := IsaWitness.Std.Translate.applyUpdate c.ee m p.2
        m.insert p.1 ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8)) s.mem ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput :=
  IsaWitness.Std.Mem.Store.memSet2_plan_plain s va acc n ispair hi v c plan I A M hn hp hsame
    hplan hok hle

theorem storeAcc_of_data :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
      [hTranslateInternalL2TopAddr :
        IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
      [hTranslateInternalL2TopFull :
        IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
      [hTranslateInternalL2TopFrame :
        IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
      [hTranslateInternalWpDet :
        IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
      [hTranslateInternalL2Loop :
        IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
      [hTranslateInternalL2Pre :
        IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
      [hTranslateInternalL2AFDB :
        IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
      [hTranslateInternalL2Igp :
        IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
      [hTranslateInternalL2S1Top :
        IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
      [hTranslateInternalL2Tail :
        IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
      [hFetchFetchTransport : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
      [hFetchFetchControl : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
      [hFetchFetchWord : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
      {acc : ArmFull.AccessDescriptor},
      IsaWitness.Std.Mem.Store.DataStoreAcc acc →
        Eq.{1} ((acc.acqsc.or acc.acqpc).or acc.relsc) Bool.false →
          IsaWitness.Std.Mem.Store.StoreAcc acc :=
  @_root_.IsaWitness.Std.Mem.Store.storeAcc_of_data

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.MemSet2D
