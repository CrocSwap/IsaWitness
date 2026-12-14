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
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Exception

namespace IsaWitness.ModelIface.Step.S3MemSet
set_option autoImplicit false

/-- [F] (D903): Unified `Mem_set` normal-or-taken-exception contract for `S3V2`.
Covers all 7 cases (plain in-quantity, exclusive, ordered, byte-crossing, plain SIMD halves,
SIMD release halves, and straddling) in one Step lemma. -/
class Facts : Prop where
  memSet_normal_or_taken :
    ∀ {Inv Done : State → Prop} {s : State} {va : BitVec 64} {n : Nat}
      {acc : AccessDescriptor} {c : Translate.Cfg} (v : BitVec (n * 8)),
      Inv s →
      (∀ t u, Inv t → t.regs = u.regs → t.mem = u.mem → t.tags = u.tags → Inv u) →
      (∀ t, Inv t → t.regs = s.regs) →
      Translate.InScope s va acc c →
      (acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) →
      acc.write = true → acc.rcw = false → acc.ls64 = false → acc.transactional = false →
      Mem.Store.MemPremises s →
      featureAt s.regs .FEAT_TME = false →
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) →
      Translate.runVal (BigEndian acc.acctype) s = some false →
      -- Single-chunk invariant preservation (for any `k ∈ {1,2,4,8,16}`, `inQuantity16 addr k`):
      (∀ (t : State) (addr : BitVec 64) (k : Nat) (aligned : Bool),
        Inv t →
        (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16) →
        inQuantity16 addr k →
        (addr = va ∨
          (acc.acctype = .AccessType_ASIMD ∧ n = 16 ∧ va.toNat % 8 = 0 ∧
            addr = BitVec.addInt va 8 ∧ k = 8) ∨
          (¬ inQuantity16 va n ∧ k = 1 ∧ ∃ j < n, addr = BitVec.addInt va (j : Int))) →
        ∃ c' : Translate.Cfg,
          Translate.InScope t addr acc c' ∧
          (∀ alt ∈ (Translate.translate c' (Translate.memOf t)
              (Translate.accessOf acc aligned) addr).alts,
            Inv { t with mem := Translate.applyUpdate c'.ee t.mem alt.update } ∧
            ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
              (∀ i < k, Translate.isMMIO (pa + i) = false) ∧ pa + k ≤ 2 ^ 56 ∧
              (∀ i < k, (pa + i) / 4096 = pa / 4096) ∧
              ∀ (m' : Std.ExtHashMap Nat (BitVec 8)),
                (∀ a, m'.get? a ≠ (Translate.applyUpdate c'.ee t.mem alt.update).get? a →
                  a / 4096 = pa / 4096) →
                (∀ a, ((Translate.applyUpdate c'.ee t.mem alt.update).get? a).isSome →
                  (m'.get? a).isSome) →
                Inv { t with mem := m' })) →
      -- Data abort continuation at any state satisfying `Inv`:
      (∀ (addr : BitVec 64) (fault : FaultRecord) (before : State),
        Inv before → TranslationFaultShape fault →
        (fault.access.acctype == .AccessType_IFETCH) = false →
        ∃ tE, AArch64_Abort addr fault before =
          .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) →
      -- Alignment abort continuation at any state satisfying `Inv`:
      (∀ (addr : BitVec 64) (before : State),
        Inv before →
        ∃ tE, (do let f ← AlignmentFault acc; AArch64_Abort addr f) before =
          .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) →
      (∃ t, Mem_set va n acc v s = .ok () t ∧ Inv t) ∨
        (∃ tE, Mem_set va n acc v s = .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE)

end IsaWitness.ModelIface.Step.S3MemSet
