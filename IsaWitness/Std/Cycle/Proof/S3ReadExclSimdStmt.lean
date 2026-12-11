/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
public import IsaWitness.Std.Arch.Memory.Internal.StoreProof
public import IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt

/-!
# S3 (taken-exception part): exclusive reads and 16-byte AdvSIMD two-half reads at a call state

Statements only (Phase 0). Two read call obligations in the shape of `S3ReadOrdered.memRead_ordered_runOK2` and
`S3StoreSimd.memSet2SimdHalves_runOK2`: at a call state `u` of the instruction started at `sX` (`ExecInvW W sX u`),
the read either completes keeping `ExecInvW W sX` or takes a data abort into `ReadAbortDone W sX`.

* **E (exclusive reads, `acc.exclusive = true`, GPR).** `Mem_read va n acc` as issued by LDXR/LDAXR (B/H/W/X) and
  by LDXP/LDAXP (one 8-byte read for the 32-bit pair, two 8-byte reads for the 64-bit pair). The existing
  `exclusiveMemRead_normal_or_fault_with_terminal` gives only `regs` unchanged on the normal path; this obligation
  needs the read's `ReadPost` (memory = the walk's access-flag update, choice/cycle/output unchanged) so that
  `execInvW_readPost` applies. Outside one 16-byte quantity the model takes an alignment abort.
* **S (AdvSIMD 16-byte reads at an 8-byte boundary).** `Mem_read va 16 acc` (LDR Q, LDUR Q, LDAPUR Q) and
  `Mem_read__1 va 16 acc pair` (LDP/LDNP Q): the model splits into two 8-byte half reads. Each half's `ReadPost`
  keeps `ExecInvW`; the second half's scope and backing are premises over the first half's `ReadPost`, as in
  `memRead2_simdHalves_normal_or_fault_regs_with_terminal` and `memSet2SimdHalves_runOK2`. Each half read's tags
  are a premise (`halfTags`), as `chunkTags` for the SIMD store, stated only at the states the halves start from
  (a frame of `u` for the first half, the first half's `ReadPost` for the second). Ordered (`acqpc`, LDAPUR Q) reads are covered when
  aligned at the model's alignment size (`orderedAligned`, as in `S3ReadOrdered`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-! ## E. Exclusive reads -/

/-- The hypothesis set of the exclusive read obligation (everything left of `RunOK2`). -/
def ExclReadHyps (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (c : Translate.Cfg) : Prop :=
  WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧
  InScope u va acc c ∧ acc.acctype = .AccessType_GPR ∧ acc.exclusive = true ∧ acc.rcw = false ∧
  MemPremises u ∧ runVal (BigEndian acc.acctype) u = some false ∧
  (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
  (inQuantity16 va n → ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
    ∀ pa a g p, alt.outcome = .ok pa a g p →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ReadBacked n pa {u with mem := applyUpdate c.ee u.mem alt.update}) ∧
  (∀ v t, Mem_read va n acc u = .ok v t → t.tags = u.tags)

/-- **E. The exclusive read call obligation.** -/
def ExclReadObligation : Prop :=
  ∀ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
    ExclReadHyps W sX u va n acc c →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read va n acc u)

/-- Satisfiability target for E: the full hypothesis set is inhabited. -/
def ExclReadHyps_sat : Prop :=
  ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
    ExclReadHyps W sX u va n acc c

/-! ## S. AdvSIMD 16-byte reads in two halves -/

/-- The hypothesis set of the two-half AdvSIMD read obligation, for `Mem_read__1 va 16 acc pair`
(`Mem_read va 16 acc` is the `pair = false` case). -/
def SimdHalvesReadHyps (W : Footprint) (sX u : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Translate.Cfg)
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
            ReadBacked 8 pa {t with mem := applyUpdate c.ee t.mem alt.update}) ∧
  (∀ (v : BitVec (8 * 8)) (t t' : State), Translate.Proof.Frame u t →
    AArch64_MemSingle_read__1 va 8 acc (IsAligned__1 va (if pair then 8 else 16)) pair t = .ok v t' →
      t'.tags = t.tags) ∧
  (∀ (low v : BitVec (8 * 8)) (t t' : State),
    ReadPost u (translate c (memOf u) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va) c.ee 8 low t →
    AArch64_MemSingle_read__1 (BitVec.addInt va 8) 8 acc (IsAligned__1 va (if pair then 8 else 16)) pair t =
      .ok v t' → t'.tags = t.tags)

/-- **S. The 16-byte AdvSIMD two-half read call obligation**, pair-capable form (LDP/LDNP Q). -/
def SimdHalvesReadPObligation : Prop :=
  ∀ (W : Footprint) (sX u : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Translate.Cfg) (pair : Bool),
    SimdHalvesReadHyps W sX u va acc c pair →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read__1 va 16 acc pair u)

/-- **S. The 16-byte AdvSIMD two-half read call obligation**, single form (LDR/LDUR/LDAPUR Q). -/
def SimdHalvesReadObligation : Prop :=
  ∀ (W : Footprint) (sX u : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Translate.Cfg),
    SimdHalvesReadHyps W sX u va acc c false →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read va 16 acc u)

/-- Satisfiability target for S, unordered access. -/
def SimdHalvesReadHyps_sat : Prop :=
  ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Translate.Cfg),
    (acc.acqsc || acc.acqpc || acc.relsc) = false ∧ SimdHalvesReadHyps W sX u va acc c false

/-- Satisfiability target for S, ordered (`acqpc`, LDAPUR Q) access, so `orderedAligned` is used. -/
def SimdHalvesReadHypsOrdered_sat : Prop :=
  ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Translate.Cfg),
    acc.acqpc = true ∧ SimdHalvesReadHyps W sX u va acc c false

end

end IsaWitness.Std.Cycle.Proof
