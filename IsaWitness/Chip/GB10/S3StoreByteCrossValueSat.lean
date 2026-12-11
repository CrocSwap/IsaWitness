/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3StoreByteCrossValue
public import IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
public import IsaWitness.Chip.GB10.S3StoreOkSat
public import IsaWitness.Chip.GB10.S3StoreCallsSat
import all IsaWitness.Std.Cycle.Proof.S3StoreByteCrossValue
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3StoreCallsSat
import all IsaWitness.Chip.GB10.S3ReadCrossValueSat
import all IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
public import IsaWitness.Chip.GB10.S3ReadCrossValueSat
import all IsaWitness.Chip.GB10.S3OorWitness
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import IsaWitness.Std.Arch.Translate.Internal.PropsWalk

/-!
# Satisfiability of the crossing store with walk-value agreement (`S3StoreByteCrossValue`)

Completed-walk witness: a 2-byte EL0 GPR store at VA `0xF` on the writable GB10 mapped state
(`S3StoreOkSat.MappedRW`), crossing the 16-byte quantity into VA `0x10`. Both lanes' walks succeed, to the page bytes
`0x2000F` and `0x20010`, without descriptor updates. Every memory reached by the lanes' own steps (`StoreWalked`)
differs from the call memory only inside the page, so it agrees on every descriptor below `0x20000`; by read-set
locality (`readSetLocal`) each lane's walk there is the call state's, and the backing premise is exercised by real
alternatives. Faulting-walk witness: `S3StoreCallsSat`'s (out-of-range VA).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10

namespace IsaWitness.Chip.GB10.S3StoreCallsSat
set_option autoImplicit false

open IsaWitness.Chip.GB10.CycleL2Sat

/-! Faulting-walk witness of the retired crossing store (moved from `S3StoreCallsSat`). -/

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memSet2DataByteCross_runOK2`: a 2-byte plain store at `B + 15`. -/
private theorem memSet2DataByteCross_runOK2_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg)
      (pair : Bool),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked sX ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (∀ i < n, InScope u (va + BitVec.ofNat 64 i) acc c) ∧ StoreAcc acc ∧ MemPremises u ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
      IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false ∧
      ¬ inQuantity16 va n ∧ runVal (BigEndian acc.acctype) u = some false ∧
      (∀ i < n, ∀ aligned (t : State), t.regs = u.regs → CrossingReadMemory u c acc va n t.mem →
        ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
            ∀ j < n, ∀ a ∈ (translate c (memOf u) (accessOf acc true) (va + BitVec.ofNat 64 j)).reads,
              ∀ k < 8, pa ≠ a + k) ∧
      (∀ i < n, ∀ (aligned : Bool) (byte : BitVec 8) (t t' : State), t.regs = u.regs →
        AArch64_MemSingle_set (va + BitVec.ofNat 64 i) 1 acc aligned byte t = .ok () t' → t'.tags = t.tags) := by
  refine ⟨[], s0, s0, B + BitVec.ofNat 64 15, 2, dacc .AccessType_GPR false, c0, false, witFp, s0_urc.aarch64,
    Mapped.dataBacked, s0_inv, witScope 15 (by decide) gprData false, fun i hi => ?_, witStoreAcc, s0_memory, rfl,
    Or.inl rfl, by decide +kernel, crosses15, little _, fun i hi al t _ _ alt hm pa a g p hok => ?_,
    fun i hi al byte t t' regs h => ?_⟩
  · rw [lane15 i hi]; exact witScope (15 + i) (by omega) gprData false
  · rw [lane15 i hi] at hm
    first | done | exact (noOk_oor _ (oorAt (15 + i) (by omega) gprData false al) alt hm pa a g p hok).elim
  · rw [lane15 i hi] at h
    first
      | done
      | (unfold AArch64_MemSingle_set at h
         exact (set1_error regs (15 + i) (by omega) gprData false al false (n := 1) _ (by decide) (lanesQ i hi) t'
           h).elim)

end IsaWitness.Chip.GB10.S3StoreCallsSat

namespace IsaWitness.Chip.GB10.S3StoreByteCrossValueSat
set_option autoImplicit false

open IsaWitness.Chip.GB10.S3StoreOkSat

private noncomputable abbrev L : PhysMem := fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem scopeAt (va : BitVec 64) (hc : cfgAt s1 va = some c1)
    (hr : readsOk (translate c1 L (accessOf dacc true) va).reads = true) : InScope s1 va dacc c1 where
  cfg := hc
  el0 := by decide +kernel
  nonsecure := MappedRW.accNS
  kind := Or.inl rfl
  plain := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  s1on := by decide +kernel
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := by decide +kernel
  noA32 := by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
  curSS := MappedRW.curSS
  noSPE := by decide +kernel
  debugQuiet := ⟨by
    rcases MappedRW.genDbg with h | h
    · exact ⟨true, h, Or.inr MappedRW.mde0⟩
    · exact ⟨false, h, Or.inr MappedRW.mde0⟩, MappedRW.noHaltBW⟩
  descMem := by
    intro a ha i hi
    rw [MappedRW.memOf_st] at ha
    have h := List.all_eq_true.mp hr a ha
    have h2 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h2
    obtain ⟨⟨h1, h2⟩, h3⟩ := h2
    exact ⟨by rw [MappedRW.get?_st]; exact h1, h2, h3⟩

set_option maxHeartbeats 2000000 in
private theorem readsF : readsOk (translate c1 L (accessOf dacc true) 0xF#64).reads = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem reads10 : readsOk (translate c1 L (accessOf dacc true) 0x10#64).reads = true := by decide +kernel

/-- The lanes' walk reads lie below the page. -/
private def lowReads (rs : List Nat) : Bool := rs.all fun a => decide (a + 8 ≤ 0x20000)

/-- A lane's walk: every alternative ok at the lane's page byte, without update; the reads below the page. -/
private def laneGood (q : Nat) (r : Result) : Bool :=
  lowReads r.reads && r.alts.all fun alt => S3ReadTagFreeOkSat.okAtP q alt && alt.update.isNone

set_option maxHeartbeats 4000000 in
private theorem goodF (al : Bool) : laneGood 0x2000F (translate c1 L (accessOf dacc al) 0xF#64) = true := by
  cases al <;> decide +kernel
set_option maxHeartbeats 4000000 in
private theorem good10 (al : Bool) : laneGood 0x20010 (translate c1 L (accessOf dacc al) 0x10#64) = true := by
  cases al <;> decide +kernel

private theorem good (al : Bool) (i : Nat) (hi : i < 2) :
    laneGood (0x2000F + i) (translate c1 L (accessOf dacc al) (0xF#64 + BitVec.ofNat 64 i)) = true := by
  rcases S3ReadCrossValueSat.lane i hi with ⟨hv, rfl⟩ | ⟨hv, rfl⟩ <;> rw [hv]
  · exact goodF al
  · exact good10 al

/-- Memories agreeing with the call memory below the page. -/
private def Low (m : Std.ExtHashMap Nat (BitVec 8)) : Prop := ∀ a, a < 0x20000 → m.getD a 0 = s1.mem.getD a 0

/-- On such a memory every lane walk is the call state's. -/
private theorem walk_eq {m : Std.ExtHashMap Nat (BitVec 8)} (hm : Low m) (al : Bool) (i : Nat) (hi : i < 2) :
    translate c1 (fun a => m.getD a 0) (accessOf dacc al) (0xF#64 + BitVec.ofNat 64 i) =
      translate c1 L (accessOf dacc al) (0xF#64 + BitVec.ofNat 64 i) := by
  apply readSetLocal
  intro a ha k hk
  have g := good al i hi
  unfold laneGood lowReads at g
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at g
  have low := g.1 a ha
  have e := hm (a + k) (by omega)
  show L (a + k) = m.getD (a + k) 0
  rw [e]
  exact (congrFun (MappedRW.memOf_st (u := false)) (a + k)).symm

/-- Every alternative of a lane's walk at the call memory: ok at the lane's page byte, no update. -/
private theorem laneAlt {al : Bool} {i : Nat} (hi : i < 2) {alt : Translate.Alt}
    (h : alt ∈ (translate c1 L (accessOf dacc al) (0xF#64 + BitVec.ofNat 64 i)).alts) :
    (∃ a g p, alt.outcome = .ok (0x2000F + i) a g p) ∧ alt.update = none := by
  have g := good al i hi
  unfold laneGood at g
  simp only [Bool.and_eq_true, List.all_eq_true] at g
  have hk := g.2 alt h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hk
  obtain ⟨hk, hu⟩ := hk
  refine ⟨?_, hu⟩
  unfold S3ReadTagFreeOkSat.okAtP at hk
  revert hk
  cases alt.outcome with
  | ok pa a g p => intro hk; simp only [beq_iff_eq] at hk; subst hk; exact ⟨a, g, p, rfl⟩
  | fault k l => intro hk; cases hk

private theorem storeBytes1_getD (m : Std.ExtHashMap Nat (BitVec 8)) (pa a : Nat) (b : BitVec (8 * 1))
    (h : a ≠ pa) : (storeBytes m pa b).getD a 0 = m.getD a 0 := by
  unfold storeBytes
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil, Std.ExtHashMap.getD_insert]
  split
  · rename_i e; simp only [beq_iff_eq] at e; omega
  · rfl

/-- **Every memory reached by the lanes' own steps agrees with the call memory below the page.** -/
private theorem walked_low {m : Std.ExtHashMap Nat (BitVec 8)}
    (h : StoreWalked c1 dacc 0xF#64 2 s1.mem m) : Low m := by
  refine h Low (fun _ _ => rfl) ?_
  rintro m y ih ⟨al, j, hj, alt, member, pa, attrs, ng, gp, ok, byte, rfl⟩
  rw [walk_eq ih al j hj] at member
  obtain ⟨⟨a, g, p, ho⟩, hu⟩ := laneAlt hj member
  rw [ho] at ok
  cases ok
  rw [hu]
  intro x hx
  rw [storeBytes1_getD _ _ _ _ (by omega)]
  exact ih x hx

private theorem pageReg (i : Nat) (hi : i < 4096) : isMMIO (0x20000 + i) = false := by
  unfold isMMIO
  have : (0x20000 + i) >>> 16 = 2 := by rw [Nat.shiftRight_eq_div_pow]; omega
  rw [this]; decide

/-- The lane backing premise with walk-value agreement, on the mapped crossing store. -/
private theorem ram : ∀ i < 2, ∀ aligned (t : State), t.regs = s1.regs →
    CrossingReadMemory s1 c1 dacc 0xF#64 2 t.mem → StoreWalked c1 dacc 0xF#64 2 s1.mem t.mem →
    ∀ alt ∈ (translate c1 (memOf t) (accessOf dacc aligned) (0xF#64 + BitVec.ofNat 64 i)).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
        ∀ j < 2, ∀ a ∈ (translate c1 (memOf s1) (accessOf dacc true) (0xF#64 + BitVec.ofNat 64 j)).reads,
          ∀ k < 8, pa ≠ a + k := by
  intro i hi al t _ _ walked alt h pa attrs ng gp hok
  have e := walk_eq (walked_low walked) al i hi
  change alt ∈ (translate c1 (fun a => t.mem.getD a 0) _ _).alts at h
  rw [e] at h
  obtain ⟨⟨a, g, p, ho⟩, -⟩ := laneAlt hi h
  rw [ho] at hok
  cases hok
  refine ⟨by rw [show 0x2000F + i = 0x20000 + (15 + i) by omega]; exact pageReg _ (by omega), by omega, ?_⟩
  intro j hj x hx k hk
  rw [MappedRW.memOf_st] at hx
  have g := good true j hj
  unfold laneGood lowReads at g
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at g
  have := g.1 x hx
  omega

private theorem scopes : ∀ i < 2, InScope s1 (0xF#64 + BitVec.ofNat 64 i) dacc c1 := by
  intro i hi
  rcases S3ReadCrossValueSat.lane i hi with ⟨hv, -⟩ | ⟨hv, -⟩ <;> rw [hv]
  · exact scopeAt _ (S3ReadCrossValueSat.cfgLow _ (by decide)) readsF
  · exact scopeAt _ (S3ReadCrossValueSat.cfgLow _ (by decide)) reads10

private theorem lanesOk : ∀ i < 2, ∀ alt ∈ (translate c1 (memOf s1) (accessOf dacc true) (0xF#64 + BitVec.ofNat 64 i)).alts,
    ∃ pa a g p, alt.outcome = .ok pa a g p := by
  intro i hi alt h
  rw [MappedRW.memOf_st] at h
  obtain ⟨⟨a, g, p, ho⟩, -⟩ := laneAlt hi h
  exact ⟨_, a, g, p, ho⟩

private theorem little : runVal (BigEndian dacc.acctype) s1 = some false := by
  show runVal (BigEndian .AccessType_GPR) s1 = some false
  decide +kernel

private theorem crossesF : ¬ inQuantity16 0xF#64 2 := by unfold inQuantity16; decide +kernel

public section

set_option maxRecDepth 100000 in
/-- **Satisfiability of the hypotheses of `memSet2DataByteCross_runOK2V`, successful walks**: a 2-byte EL0 GPR
store at VA `0xF` on the writable mapped state, crossing into VA `0x10`; both lanes' walks are successes. -/
theorem memSet2DataByteCross_runOK2V_okSat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg)
      (pair : Bool),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked sX ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (∀ i < n, InScope u (va + BitVec.ofNat 64 i) acc c) ∧ StoreAcc acc ∧ MemPremises u ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
      IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false ∧
      ¬ inQuantity16 va n ∧ runVal (BigEndian acc.acctype) u = some false ∧
      (∀ i < n, ∀ aligned (t : State), t.regs = u.regs → CrossingReadMemory u c acc va n t.mem →
        StoreWalked c acc va n u.mem t.mem →
        ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
            ∀ j < n, ∀ a ∈ (translate c (memOf u) (accessOf acc true) (va + BitVec.ofNat 64 j)).reads,
              ∀ k < 8, pa ≠ a + k) ∧
      ∀ i < n, ∀ alt ∈ (translate c (memOf u) (accessOf acc true) (va + BitVec.ofNat 64 i)).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p := by
  refine ⟨[], s1, s1, 0xF#64, 2, dacc, c1, false, witFp, rfl, MappedRW.dataBacked, s1_inv,
    scopeAt _ (S3ReadCrossValueSat.cfgLow _ (by decide)) readsF, scopes, store, MappedRW.memPremises, rfl,
    Or.inl rfl, by decide +kernel, crossesF, little, ram, lanesOk⟩

set_option maxRecDepth 100000 in
/-- **Faulting-walk witness of `memSet2DataByteCross_runOK2V`** (`S3StoreCallsSat`'s out-of-range store). -/
theorem memSet2DataByteCross_runOK2V_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg)
      (pair : Bool),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked sX ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (∀ i < n, InScope u (va + BitVec.ofNat 64 i) acc c) ∧ StoreAcc acc ∧ MemPremises u ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
      IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false ∧
      ¬ inQuantity16 va n ∧ runVal (BigEndian acc.acctype) u = some false ∧
      (∀ i < n, ∀ aligned (t : State), t.regs = u.regs → CrossingReadMemory u c acc va n t.mem →
        StoreWalked c acc va n u.mem t.mem →
        ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
            ∀ j < n, ∀ a ∈ (translate c (memOf u) (accessOf acc true) (va + BitVec.ofNat 64 j)).reads,
              ∀ k < 8, pa ≠ a + k) := by
  obtain ⟨W, sX, u, va, n, acc, c, pair, hW, ha, hB, hI, hs, hss, hst, hm, hh, hw, hmis, hc, hl, hr, -⟩ :=
    S3StoreCallsSat.memSet2DataByteCross_runOK2_sat
  exact ⟨W, sX, u, va, n, acc, c, pair, hW, ha, hB, hI, hs, hss, hst, hm, hh, hw, hmis, hc, hl,
    fun i hi al t r cr _ => hr i hi al t r cr⟩

set_option maxRecDepth 100000 in
/-- **Satisfiability of `MemWritePremise` disjunct 4 and `memSet_byteCross_runOK2V`** (decision 123): the 2-byte
plain store at VA `0xF` on the writable mapped state, crossing into `0x10`, at pair = false. -/
theorem memSet_byteCross_runOK2V_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked sX ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (∀ i < n, InScope u (va + BitVec.ofNat 64 i) acc c) ∧ StoreAcc acc ∧ MemPremises u ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ IsAligned__1 va (n : Int) = false ∧
      ¬ inQuantity16 va n ∧ runVal (BigEndian acc.acctype) u = some false ∧
      (∀ i < n, ∀ aligned (t : State), t.regs = u.regs → CrossingReadMemory u c acc va n t.mem →
        StoreWalked c acc va n u.mem t.mem →
        ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
            ∀ j < n, ∀ a ∈ (translate c (memOf u) (accessOf acc true) (va + BitVec.ofNat 64 j)).reads,
              ∀ k < 8, pa ≠ a + k) ∧
      ∀ v : BitVec (n * 8), MemWritePremise u va n acc v := by
  have hS := scopeAt _ (S3ReadCrossValueSat.cfgLow _ (by decide)) readsF
  have hMis : IsAligned__1 0xF#64 ((2 : Nat) : Int) = false := by decide +kernel
  refine ⟨[], s1, s1, 0xF#64, 2, dacc, c1, witFp, rfl, MappedRW.dataBacked, s1_inv, hS, scopes, store,
    MappedRW.memPremises, rfl, Or.inl rfl, hMis, crossesF, little, ram, fun v => ?_⟩
  unfold MemWritePremise
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, hS, scopes, store, MappedRW.memPremises, rfl, Or.inl rfl, hMis, crossesF,
    little, ram⟩)))

/-- The witnesses are genuine instances. -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, pair, hW, ha, hB, hI, hs, hss, hst, hm, hh, hw, hmis, hc, hl, hr, -⟩ :=
    memSet2DataByteCross_runOK2V_okSat
  have _ := memSet2DataByteCross_runOK2V hW ha hB hI hs hss hst hm hh 0 hw pair hmis hc hl hr
  obtain ⟨W, sX, u, va, n, acc, c, pair, hW, ha, hB, hI, hs, hss, hst, hm, hh, hw, hmis, hc, hl, hr⟩ :=
    memSet2DataByteCross_runOK2V_sat
  have _ := memSet2DataByteCross_runOK2V hW ha hB hI hs hss hst hm hh 0 hw pair hmis hc hl hr
  trivial

end


end IsaWitness.Chip.GB10.S3StoreByteCrossValueSat
