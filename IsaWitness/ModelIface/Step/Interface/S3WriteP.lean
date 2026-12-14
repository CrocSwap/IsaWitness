/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.StepExports
public import IsaWitness.Arch.Interface.Exception.EntryLiveness
public import IsaWitness.ModelIface.Step.Interface.Ready

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Exception
open IsaWitness.Std.UserView

namespace IsaWitness.ModelIface.Step.S3WriteP
set_option autoImplicit false

/-- [F] (D903): `Mem_set__1` preserves `State.tags` on normal return for a GPR pair store
inside one 16-byte quantity. -/
class Facts : Prop where
  memSet1Pair_tags : ∀ {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg},
    CycleExecReady s → EntryLivenessConfig s.regs →
    featureAt s.regs .FEAT_TME = false → featureAt s.regs .FEAT_NV2 = false →
    s.regs.«__ThisInstrEnc» ≠ .__T16 →
    Translate.InScope s va acc c → Mem.Store.StoreAcc acc →
    acc.acctype = .AccessType_GPR → Mem.Store.MemPremises s →
    (n = 8 ∨ n = 16) → Mem.Store.inQuantity16 va n →
    Translate.runVal (BigEndian acc.acctype) s = some false →
    ∀ (v : BitVec (n * 8)),
    (∀ alt ∈ (Translate.translate c (Translate.memOf s)
      (Translate.accessOf acc (Mem.Store.isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) →
    ∀ t, Mem_set__1 va n acc true v s = .ok () t → t.tags = s.tags

end IsaWitness.ModelIface.Step.S3WriteP
