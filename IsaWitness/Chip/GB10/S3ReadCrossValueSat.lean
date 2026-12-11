/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
public import IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3StoreCallsSat
import all IsaWitness.Chip.GB10.S3ReadCrossSat
import all IsaWitness.Chip.GB10.S3OorWitness
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFreeSat
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import IsaWitness.Std.Arch.Fetch.FetchWord

/-!
# Satisfiability of the crossing reads with walk-value agreement (`S3ReadCrossValue`)

Completed-walk witnesses: a 2-byte EL0 GPR read at VA `0xF` on the GB10 mapped state (`S3StoreOkSat.MappedRW`),
crossing the 16-byte quantity into VA `0x10`. Both lanes walk successfully to the page `0x20000` (bytes `0x2000F` and
`0x20010`), and the walks update no descriptor (the page descriptor's access flag is already set), so the only memory
reached by the lanes' own walk updates is the call state's (`walkUpdated_eq`) and the lane backing premise is
exercised by real alternatives. Faulting-walk witnesses: `S3ReadCrossSat`'s (burn-5's out-of-range VA).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Chip.GB10.S3ReadCrossValueSat
set_option autoImplicit false

open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3ReadTagFreeOkSat

private noncomputable abbrev L : PhysMem := fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
/-- The plain GPR read descriptor is in scope at any VA of the low half whose walk reads are backed tables. -/
private theorem scopeAt (va : BitVec 64) (hc : cfgAt s1 va = some c1)
    (hr : readsOk (translate c1 L (accessOf r0 true) va).reads = true) : InScope s1 va r0 c1 where
  cfg := hc
  el0 := wEl
  nonsecure := MappedRW.accNS
  kind := Or.inl rfl
  plain := wPlain
  s1on := by
    show runVal (AArch64_S1Enabled c1.regime .AccessType_GPR) s1 = some true
    decide +kernel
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

private theorem cfgLow (va : BitVec 64) (h : va.getLsbD 55 = false) : cfgAt s1 va = some c1 :=
  (cfgAt_sameVARange _ _ _ (by rw [h]; decide)).trans MappedRW.cfg_eq

set_option maxHeartbeats 2000000 in
private theorem readsF : readsOk (translate c1 L (accessOf r0 true) 0xF#64).reads = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem reads10 : readsOk (translate c1 L (accessOf r0 true) 0x10#64).reads = true := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem okF (al : Bool) : (translate c1 L (accessOf r0 al) 0xF#64).alts.all
    (fun alt => okAtP 0x2000F alt && alt.update.isNone) = true := by
  cases al <;> decide +kernel
set_option maxHeartbeats 2000000 in
private theorem ok10 (al : Bool) : (translate c1 L (accessOf r0 al) 0x10#64).alts.all
    (fun alt => okAtP 0x20010 alt && alt.update.isNone) = true := by
  cases al <;> decide +kernel

/-- The two lanes of the crossing read at `0xF`. -/
private theorem lane (i : Nat) (hi : i < 2) :
    (0xF#64 + BitVec.ofNat 64 i = 0xF#64 ∧ i = 0) ∨ (0xF#64 + BitVec.ofNat 64 i = 0x10#64 ∧ i = 1) := by
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · exact Or.inl ⟨by decide, rfl⟩
  · exact Or.inr ⟨by decide, rfl⟩

/-- Every alternative of either lane's walk is ok at the lane's byte of the page and updates no descriptor. -/
private theorem laneAlt {al : Bool} {i : Nat} (hi : i < 2) {alt : Translate.Alt}
    (h : alt ∈ (translate c1 L (accessOf r0 al) (0xF#64 + BitVec.ofNat 64 i)).alts) :
    (∃ a g p, alt.outcome = .ok (0x2000F + i) a g p) ∧ alt.update = none := by
  have pick : ∀ (q : Nat) (alt : Translate.Alt), (okAtP q alt && alt.update.isNone) = true →
      (∃ a g p, alt.outcome = .ok q a g p) ∧ alt.update = none := by
    intro q alt hk
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hk
    obtain ⟨hk, hu⟩ := hk
    refine ⟨?_, hu⟩
    unfold okAtP at hk
    revert hk
    cases alt.outcome with
    | ok pa a g p => intro hk; simp only [beq_iff_eq] at hk; subst hk; exact ⟨a, g, p, rfl⟩
    | fault k l => intro hk; cases hk
  rcases lane i hi with ⟨hv, rfl⟩ | ⟨hv, rfl⟩ <;> rw [hv] at h
  · exact pick _ alt (List.all_eq_true.mp (okF al) alt h)
  · exact pick _ alt (List.all_eq_true.mp (ok10 al) alt h)

/-- **The only memory reached by the lanes' own walk updates is the call state's.** -/
private theorem walkUpdated_eq {m : Std.ExtHashMap Nat (BitVec 8)}
    (h : WalkUpdated c1 r0 0xF#64 2 s1.mem m) : m = s1.mem := by
  refine h (· = s1.mem) rfl ?_
  rintro x y rfl ⟨al, j, hj, alt, member, rfl⟩
  change _ ∈ (translate c1 (memOf s1) _ _).alts at member
  rw [MappedRW.memOf_st] at member
  rw [(laneAlt hj member).2]
  rfl

private theorem pageReg (i : Nat) (hi : i < 4096) : isMMIO (0x20000 + i) = false := by
  unfold isMMIO
  have : (0x20000 + i) >>> 16 = 2 := by rw [Nat.shiftRight_eq_div_pow]; omega
  rw [this]; decide

private theorem pageHas (i : Nat) (hi : i < 4096) : (s1.mem.get? (0x20000 + i)).isSome :=
  (MappedRW.backed (u := false) (0x20000 + i) (Or.inr ⟨by omega, by omega⟩)).1

/-- The lane backing premise with walk-value agreement, on the mapped crossing read. -/
private theorem backing : ∀ i < 2, ∀ aligned (t : State), t.regs = s1.regs →
    CrossingReadMemory s1 c1 r0 0xF#64 2 t.mem → WalkUpdated c1 r0 0xF#64 2 s1.mem t.mem →
    ∀ alt ∈ (translate c1 (memOf t) (accessOf r0 aligned) (0xF#64 + BitVec.ofNat 64 i)).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
          ReadBacked 1 pa {t with mem := applyUpdate c1.ee t.mem alt.update} := by
  intro i hi al t _ _ walked alt h pa attrs ng gp hok
  have tm := walkUpdated_eq walked
  have sameMem : memOf t = memOf s1 := by unfold memOf; rw [tm]
  rw [sameMem, MappedRW.memOf_st] at h
  obtain ⟨⟨a, g, p, ho⟩, hu⟩ := laneAlt hi h
  rw [ho] at hok
  cases hok
  refine ⟨fun k hk => by rw [show 0x2000F + i + k = 0x20000 + (15 + i + k) by omega]; exact pageReg _ (by omega),
    by omega, ?_⟩
  unfold ReadBacked
  intro k hk
  rw [tm, hu]
  exact Option.isSome_iff_exists.mp
    (by rw [show 0x2000F + i + k = 0x20000 + (15 + i + k) by omega]; exact pageHas _ (by omega))

private theorem scopes : ∀ i < 2, InScope s1 (0xF#64 + BitVec.ofNat 64 i) r0 c1 := by
  intro i hi
  rcases lane i hi with ⟨hv, -⟩ | ⟨hv, -⟩ <;> rw [hv]
  · exact scopeAt _ (cfgLow _ (by decide)) readsF
  · exact scopeAt _ (cfgLow _ (by decide)) reads10

private theorem lanesOk : ∀ i < 2, ∀ alt ∈ (translate c1 (memOf s1) (accessOf r0 true) (0xF#64 + BitVec.ofNat 64 i)).alts,
    ∃ pa a g p, alt.outcome = .ok pa a g p := by
  intro i hi alt h
  rw [MappedRW.memOf_st] at h
  obtain ⟨⟨a, g, p, ho⟩, -⟩ := laneAlt hi h
  exact ⟨_, a, g, p, ho⟩

private theorem r0Data : DataLoadAcc r0 := rdData .AccessType_GPR false (.inl rfl)
private theorem r0NotOrd : (r0.acqsc || r0.acqpc || r0.relsc) = false := by decide +kernel
private theorem crossesF : ¬ inQuantity16 0xF#64 2 := by unfold inQuantity16; decide +kernel

public section

set_option maxRecDepth 100000 in
/-- **Satisfiability of the hypotheses of `memRead_byteCross_runOK2V`, successful walks**: a 2-byte EL0 GPR read at
VA `0xF` on the mapped state, crossing into VA `0x10`; both lanes' walks are successes. -/
theorem memRead_byteCross_runOK2V_okSat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (∀ i < n, InScope u (va + BitVec.ofNat 64 i) acc c) ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      DataLoadAcc acc ∧ MemPremises u ∧ (acc.acqsc || acc.acqpc || acc.relsc) = false ∧
      (n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
      IsAligned__1 va (n : Int) = false ∧
      ¬ inQuantity16 va n ∧
      (∀ i < n, ∀ aligned (t : State), t.regs = u.regs → CrossingReadMemory u c acc va n t.mem →
        WalkUpdated c acc va n u.mem t.mem →
        ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
            ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update}) ∧
      ∀ i < n, ∀ alt ∈ (translate c (memOf u) (accessOf acc true) (va + BitVec.ofNat 64 i)).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p := by
  refine ⟨[], s1, s1, 0xF#64, 2, r0, c1, witFp, s1_nRW, s1_inv, scopeAt _ (cfgLow _ (by decide)) readsF, scopes, rfl,
    r0Data, MappedRW.memPremises, r0NotOrd, Or.inl rfl, by decide +kernel, crossesF, backing, lanesOk⟩

set_option maxRecDepth 100000 in
/-- **Satisfiability of the hypotheses of `memReadP_byteCross_runOK2V`, successful walks**: the same read through
`readP` (`pair = false`). -/
theorem memReadP_byteCross_runOK2V_okSat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg)
      (pair : Bool),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (∀ i < n, InScope u (va + BitVec.ofNat 64 i) acc c) ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      DataLoadAcc acc ∧ MemPremises u ∧ (acc.acqsc || acc.acqpc || acc.relsc) = false ∧
      (n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
      IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false ∧
      ¬ inQuantity16 va n ∧
      (∀ i < n, ∀ aligned (t : State), t.regs = u.regs → CrossingReadMemory u c acc va n t.mem →
        WalkUpdated c acc va n u.mem t.mem →
        ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
            ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update}) ∧
      ∀ i < n, ∀ alt ∈ (translate c (memOf u) (accessOf acc true) (va + BitVec.ofNat 64 i)).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p := by
  refine ⟨[], s1, s1, 0xF#64, 2, r0, c1, false, witFp, s1_nRW, s1_inv, scopeAt _ (cfgLow _ (by decide)) readsF,
    scopes, rfl, r0Data, MappedRW.memPremises, r0NotOrd, Or.inl rfl, by decide +kernel, crossesF, backing, lanesOk⟩

/-- **Faulting-walk witness of `memRead_byteCross_runOK2V`** (`S3ReadCrossSat`'s). -/
theorem memRead_byteCross_runOK2V_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (∀ i < n, InScope u (va + BitVec.ofNat 64 i) acc c) ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      DataLoadAcc acc ∧ MemPremises u ∧ (acc.acqsc || acc.acqpc || acc.relsc) = false ∧
      (n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
      IsAligned__1 va (n : Int) = false ∧
      ¬ inQuantity16 va n ∧
      (∀ i < n, ∀ aligned (t : State), t.regs = u.regs → CrossingReadMemory u c acc va n t.mem →
        WalkUpdated c acc va n u.mem t.mem →
        ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
            ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update}) := by
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, hss, hh, hd, hm, ho, hw, hmis, hc, hb⟩ := memRead_byteCross_runOK2NT_sat
  exact ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, hss, hh, hd, hm, ho, hw, hmis, hc,
    fun i hi al t r cr _ => hb i hi al t r cr⟩

/-- **Faulting-walk witness of `memReadP_byteCross_runOK2V`** (`S3ReadCrossSat`'s). -/
theorem memReadP_byteCross_runOK2V_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg)
      (pair : Bool),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (∀ i < n, InScope u (va + BitVec.ofNat 64 i) acc c) ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      DataLoadAcc acc ∧ MemPremises u ∧ (acc.acqsc || acc.acqpc || acc.relsc) = false ∧
      (n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
      IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false ∧
      ¬ inQuantity16 va n ∧
      (∀ i < n, ∀ aligned (t : State), t.regs = u.regs → CrossingReadMemory u c acc va n t.mem →
        WalkUpdated c acc va n u.mem t.mem →
        ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
            ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update}) := by
  obtain ⟨W, sX, u, va, n, acc, c, pair, hW, ha, hI, hs, hss, hh, hd, hm, ho, hw, hmis, hc, hb⟩ :=
    memReadP_byteCross_runOK2NT_sat
  exact ⟨W, sX, u, va, n, acc, c, pair, hW, ha, hI, hs, hss, hh, hd, hm, ho, hw, hmis, hc,
    fun i hi al t r cr _ => hb i hi al t r cr⟩

/-- The witnesses are genuine instances. -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, hss, hh, hd, hm, ho, hw, hmis, hc, hb, -⟩ :=
    memRead_byteCross_runOK2V_okSat
  have _ := memRead_byteCross_runOK2V hW ha hI hs hss hh hd hm ho hw hmis hc hb
  obtain ⟨W, sX, u, va, n, acc, c, pair, hW, ha, hI, hs, hss, hh, hd, hm, ho, hw, hmis, hc, hb, -⟩ :=
    memReadP_byteCross_runOK2V_okSat
  have _ := memReadP_byteCross_runOK2V hW ha hI hs hss hh hd hm ho hw pair hmis hc hb
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, hss, hh, hd, hm, ho, hw, hmis, hc, hb⟩ :=
    memRead_byteCross_runOK2V_sat
  have _ := memRead_byteCross_runOK2V hW ha hI hs hss hh hd hm ho hw hmis hc hb
  obtain ⟨W, sX, u, va, n, acc, c, pair, hW, ha, hI, hs, hss, hh, hd, hm, ho, hw, hmis, hc, hb⟩ :=
    memReadP_byteCross_runOK2V_sat
  have _ := memReadP_byteCross_runOK2V hW ha hI hs hss hh hd hm ho hw pair hmis hc hb
  trivial

end


end IsaWitness.Chip.GB10.S3ReadCrossValueSat
