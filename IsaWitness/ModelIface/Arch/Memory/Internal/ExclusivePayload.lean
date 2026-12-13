/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreOrd

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std.Mem.Store
open Sail ArmFull ArmFull.Functions IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

set_option autoImplicit false

/-- Payload effects of a naturally aligned GPR load, including the payload
calls emitted by exclusive single and pair instructions. -/
theorem alignedGprReadCall {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (I : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR) (M : MemPremises s)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (aligned : isAligned va n = true) (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (chunks : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp ∧ (∀ i < n, isMMIO (pa + i) = false) ∧
        ∀ i < n, ∃ b, (applyUpdate c.ee s.mem alt.update).get? (pa + i) = some b) :
    Runs (Mem.Call.read va n acc).run s
      (ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee n) :=
  memRead_run I gpr M width quantity aligned little chunks

/-- Payload effects of a naturally aligned GPR store, including the payload
call after a successful exclusive monitor check. -/
theorem alignedGprWriteCall {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n :
    Nat}
    (v : BitVec (n * 8)) (I : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR)
    (notAtomic : acc.atomicop = false) (M : MemPremises s)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (aligned : isAligned va n = true) (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (chunks : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp ∧
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) :
    Runs (Mem.Call.write va n acc v).run s
      (fun _ t => StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee n
        (BitVec.cast (Nat.mul_comm _ _) v) t) := by
  change Runs (Mem_set va n acc v) s _
  simpa only [Mem_set, Sail.BitVec.castWidth_eq] using
    memSet2_alignedTransfer_run false false v I (Or.inl gpr) notAtomic M width aligned quantity
      (by simp) little chunks (by rw [gpr]; rfl)


end IsaWitness.Std.Mem.Store
