/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
public import IsaWitness.Std.Arch.Memory.Internal.StoreProof
public import IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt

/-!
# Tag-free statements E and S (decision 12, option A)

`ExclReadHyps`, `SimdHalvesReadHyps` and their obligations (`S3ReadExclSimdStmt`) without the tags conjuncts:
`ReadPost` now records unchanged tags (AMENDMENT (signed by Doug 2026-12-10): read-side tags). Proved in
`S3ReadTagFree`; satisfiability witnesses in `S3ReadTagFreeSat` (faulting walk) and the chip's
`S3ReadTagFreeOkSat` (mapped state, completed read).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-! ## E. Exclusive reads -/

/-- The hypothesis set of the exclusive read obligation (everything left of `RunOK2`), without a tags premise. -/
def ExclReadHypsNT (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (c : Translate.Cfg) : Prop :=
  WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧
  InScope u va acc c ∧ acc.acctype = .AccessType_GPR ∧ acc.exclusive = true ∧ acc.rcw = false ∧
  MemPremises u ∧ runVal (BigEndian acc.acctype) u = some false ∧
  (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
  (inQuantity16 va n → ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
    ∀ pa a g p, alt.outcome = .ok pa a g p →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ReadBacked n pa {u with mem := applyUpdate c.ee u.mem alt.update})

/-- **E. The exclusive read call obligation.** -/
def ExclReadObligationNT : Prop :=
  ∀ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
    ExclReadHypsNT W sX u va n acc c →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read va n acc u)

/-- Satisfiability target for E: the full hypothesis set is inhabited. -/
def ExclReadHypsNT_sat : Prop :=
  ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
    ExclReadHypsNT W sX u va n acc c

/-! ## S. AdvSIMD 16-byte reads in two halves -/

/-- The hypothesis set of the two-half AdvSIMD read obligation, for `Mem_read__1 va 16 acc pair`
(`Mem_read va 16 acc` is the `pair = false` case). -/
def SimdHalvesReadHypsNT (W : Footprint) (sX u : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Translate.Cfg)
    (pair : Bool) : Prop :=
  WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧
  InScope u va acc c ∧ DataLoadAcc acc ∧ acc.acctype = .AccessType_ASIMD ∧ MemPremises u ∧
  va.toNat % 8 = 0 ∧ runVal (BigEndian acc.acctype) u = some false ∧
  ((acc.acqsc || acc.acqpc || acc.relsc) = true → IsAligned__1 va (if pair then 8 else 16) = true) ∧
  (∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va).alts,
    ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
        ReadBacked 8 pa {u with mem := applyUpdate c.ee u.mem alt.update}) ∧
  (∀ low t, ReadPost u (translate c (memOf u) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va)
      c.ee 8 low t →
    InScope t (BitVec.addInt va 8) acc c ∧
      ∀ alt ∈ (translate c (memOf t) (accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
        (BitVec.addInt va 8)).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
            ReadBacked 8 pa {t with mem := applyUpdate c.ee t.mem alt.update})

/-- **S. The 16-byte AdvSIMD two-half read call obligation**, pair-capable form (LDP/LDNP Q). -/
def SimdHalvesReadPObligationNT : Prop :=
  ∀ (W : Footprint) (sX u : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Translate.Cfg) (pair : Bool),
    SimdHalvesReadHypsNT W sX u va acc c pair →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read__1 va 16 acc pair u)

/-- **S. The 16-byte AdvSIMD two-half read call obligation**, single form (LDR/LDUR/LDAPUR Q). -/
def SimdHalvesReadObligationNT : Prop :=
  ∀ (W : Footprint) (sX u : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Translate.Cfg),
    SimdHalvesReadHypsNT W sX u va acc c false →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read va 16 acc u)

/-- Satisfiability target for S, unordered access. -/
def SimdHalvesReadHypsNT_sat : Prop :=
  ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Translate.Cfg),
    (acc.acqsc || acc.acqpc || acc.relsc) = false ∧ SimdHalvesReadHypsNT W sX u va acc c false

/-- Satisfiability target for S, ordered (`acqpc`, LDAPUR Q) access, so `orderedAligned` is used. -/
def SimdHalvesReadHypsOrderedNT_sat : Prop :=
  ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Translate.Cfg),
    acc.acqpc = true ∧ SimdHalvesReadHypsNT W sX u va acc c false

end

end IsaWitness.Std.Cycle.Proof
