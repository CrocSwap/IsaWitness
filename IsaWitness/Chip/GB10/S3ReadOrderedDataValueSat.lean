/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ReadOrderedDataValue
public import IsaWitness.Chip.GB10.S3ReadCrossValueSat
import all IsaWitness.Std.Cycle.Proof.S3ReadOrderedDataValue
import all IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Chip.GB10.S3ReadCrossValueSat
import all IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3StoreCallsSat
import all IsaWitness.Chip.GB10.S3OorWitness
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFreeSat

/-!
# Satisfiability of the ordered data read with walk-value agreement (`S3ReadOrderedDataValue`)

Crossing, successful walks: a 2-byte ordered read at VA `0xF` on the GB10 mapped state (`S3StoreOkSat.MappedRW`),
crossing the 16-byte quantity into VA `0x10`, once as an acquire GPR read (`LDAR`-style, `acqsc`) and once as an
`acqpc` AdvSIMD read (`LDAPUR H`). Both descriptors walk like the plain GPR read of `S3ReadCrossValueSat`, whose lanes
succeed at `0x2000F` / `0x20010` without descriptor updates, so the memories reached by the lanes' own walk updates
are the call state's alone. In one quantity: the completed acquire read of VA 0 of `S3ReadTagFreeOkSat`. Faulting
walks: the out-of-range witness of `S3ReadTagFreeSat`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Chip.GB10.S3ReadOrderedDataValueSat
set_option autoImplicit false

open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3ReadTagFreeOkSat

public section

/-- The full hypothesis set of `memRead_orderedData_runOK2V`. -/
def OrderedDataHypsV (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (c : Translate.Cfg) : Prop :=
  WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
    (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
    DataLoadAcc acc ∧ (acc.acqsc || acc.acqpc || acc.relsc) = true ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ MemPremises u ∧
    runVal (BigEndian acc.acctype) u = some false ∧
    (inQuantity16 va n →
      ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
            ReadBacked n pa {u with mem := applyUpdate c.ee u.mem alt.update}) ∧
    (¬ inQuantity16 va n → ∀ i < n, InScope u (va + BitVec.ofNat 64 i) acc c) ∧
    (¬ inQuantity16 va n → ∀ i < n, ∀ aligned (t : State), t.regs = u.regs →
      CrossingReadMemory u c acc va n t.mem → WalkUpdated c acc va n u.mem t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
            ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update})

/-- For a descriptor walking like the plain read, the only memory reached by the crossing lanes' own walk updates is
the call state's. -/
private theorem walkedEq {acc : AccessDescriptor} (hA : ∀ al, accessOf acc al = accessOf r0 al)
    {m : Std.ExtHashMap Nat (BitVec 8)} (h : WalkUpdated c1 acc 0xF#64 2 s1.mem m) : m = s1.mem := by
  refine h (· = s1.mem) rfl ?_
  rintro x y rfl ⟨al, j, hj, alt, member, rfl⟩
  change _ ∈ (translate c1 (memOf s1) _ _).alts at member
  rw [MappedRW.memOf_st, hA al] at member
  rw [(S3ReadCrossValueSat.laneAlt hj member).2]
  rfl

/-- The generic crossing witness: any ordered data descriptor in scope at both lanes and walking like the plain
read. -/
private theorem crossHyps (acc : AccessDescriptor) (hA : ∀ al, accessOf acc al = accessOf r0 al)
    (S : ∀ va, InScope s1 va r0 c1 → InScope s1 va acc c1) (D : DataLoadAcc acc)
    (O : (acc.acqsc || acc.acqpc || acc.relsc) = true) (Lt : runVal (BigEndian acc.acctype) s1 = some false) :
    OrderedDataHypsV [] s1 s1 0xF#64 2 acc c1 ∧
      ∀ i < 2, ∀ alt ∈ (translate c1 (memOf s1) (accessOf acc true) (0xF#64 + BitVec.ofNat 64 i)).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p := by
  refine ⟨⟨witFp, s1_nRW, s1_inv, S _ (S3ReadCrossValueSat.scopes 0 (by decide)), by simp, D, O,
    Or.inr (Or.inl rfl), MappedRW.memPremises, Lt, fun q => (S3ReadCrossValueSat.crossesF q).elim,
    fun _ i hi => S _ (S3ReadCrossValueSat.scopes i hi), ?_⟩, ?_⟩
  · intro _ i hi al t _ _ walked alt h pa attrs ng gp hok
    have tm := walkedEq hA walked
    have sameMem : memOf t = memOf s1 := by unfold memOf; rw [tm]
    rw [sameMem, MappedRW.memOf_st, hA al] at h
    obtain ⟨⟨a, g, p, ho⟩, hu⟩ := S3ReadCrossValueSat.laneAlt hi h
    rw [ho] at hok
    cases hok
    refine ⟨fun k hk => by
        rw [show 0x2000F + i + k = 0x20000 + (15 + i + k) by omega]; exact S3ReadCrossValueSat.pageReg _ (by omega),
      by omega, ?_⟩
    unfold ReadBacked
    intro k hk
    rw [tm, hu]
    exact Option.isSome_iff_exists.mp
      (by rw [show 0x2000F + i + k = 0x20000 + (15 + i + k) by omega]; exact S3ReadCrossValueSat.pageHas _ (by omega))
  · intro i hi alt h
    rw [hA true] at h
    exact S3ReadCrossValueSat.lanesOk i hi alt h

/-- The acquire GPR read descriptor (`acqsc`). -/
private noncomputable abbrev ra : AccessDescriptor := rd .AccessType_GPR true false

set_option maxRecDepth 100000 in
private theorem scopeRa {va : BitVec 64} (S : InScope s1 va r0 c1) : InScope s1 va ra c1 :=
  ⟨S.cfg, S.el0, S.nonsecure, S.kind, S.plain, S.s1on, S.execEL0, S.aarch64, S.aa64el0, S.noA32, S.curSS,
    S.noSPE, S.debugQuiet, S.descMem⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem scopeSimd {va : BitVec 64} (S : InScope s1 va r0 c1) :
    InScope s1 va (rd .AccessType_ASIMD false false) c1 where
  cfg := S.cfg
  el0 := S.el0
  nonsecure := S.nonsecure
  kind := Or.inr (Or.inr rfl)
  plain := S.plain
  s1on := by
    show runVal (AArch64_S1Enabled c1.regime .AccessType_ASIMD) s1 = some true
    decide +kernel
  execEL0 := S.execEL0
  aarch64 := S.aarch64
  aa64el0 := S.aa64el0
  noA32 := S.noA32
  curSS := S.curSS
  noSPE := S.noSPE
  debugQuiet := S.debugQuiet
  descMem := S.descMem

set_option maxRecDepth 100000 in
private theorem rdpcData : DataLoadAcc rdpc where
  data := .inr rfl
  write := rfl
  read := rfl
  plain := ⟨rfl, wAtomic⟩

set_option maxRecDepth 100000 in
/-- **Satisfiability of the hypotheses of `memRead_orderedData_runOK2V`, crossing, successful walks, GPR**: a 2-byte
acquire GPR read at VA `0xF` on the mapped state, crossing into VA `0x10`; both lanes' walks are successes. -/
theorem memRead_orderedData_runOK2V_crossGprOkSat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      OrderedDataHypsV W sX u va n acc c ∧ ¬ inQuantity16 va n ∧ acc.acctype = .AccessType_GPR ∧
      ∀ i < n, ∀ alt ∈ (translate c (memOf u) (accessOf acc true) (va + BitVec.ofNat 64 i)).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p := by
  obtain ⟨hyps, walk⟩ := crossHyps ra (fun al => accessOf_rd _ true false al (.inl rfl)) (fun _ S => scopeRa S)
    (rdData .AccessType_GPR true (.inl rfl)) (by decide +kernel) (rdLittle .AccessType_GPR true false (.inl rfl))
  exact ⟨[], s1, s1, 0xF#64, 2, ra, c1, hyps, S3ReadCrossValueSat.crossesF, rfl, walk⟩

set_option maxRecDepth 100000 in
/-- **Satisfiability of the hypotheses of `memRead_orderedData_runOK2V`, crossing, successful walks, AdvSIMD**: a
2-byte `acqpc` AdvSIMD read (`LDAPUR H`) at VA `0xF` on the mapped state, crossing into VA `0x10`; both lanes' walks
are successes. -/
theorem memRead_orderedData_runOK2V_crossSimdOkSat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      OrderedDataHypsV W sX u va n acc c ∧ ¬ inQuantity16 va n ∧ acc.acctype = .AccessType_ASIMD ∧
      ∀ i < n, ∀ alt ∈ (translate c (memOf u) (accessOf acc true) (va + BitVec.ofNat 64 i)).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p := by
  obtain ⟨hyps, walk⟩ := crossHyps rdpc accessOf_rdpc (fun _ S => scopePC (scopeSimd S)) rdpcData
    (by decide +kernel) (rdLittle .AccessType_ASIMD false false (.inr rfl))
  exact ⟨[], s1, s1, 0xF#64, 2, rdpc, c1, hyps, S3ReadCrossValueSat.crossesF, rfl, walk⟩

/-- **Satisfiability of the hypotheses of `memRead_orderedData_runOK2V`, one quantity, completed**: the acquire GPR
read of VA 0 of `S3ReadTagFreeOkSat`, run to completion. -/
theorem memRead_orderedData_runOK2V_okSat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      OrderedDataHypsV W sX u va n acc c ∧ ∃ v t, Mem_read va n acc u = .ok v t ∧ ExecInvW W sX t := by
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, hg, hd, ho, hw, hm, hl, hb, hn, hy, done⟩ :=
    memRead_orderedAny_runOK2NT_okSat
  exact ⟨W, sX, u, va, n, acc, c, ⟨hW, ha, hI, hs, by rw [hg]; rfl, hd, ho, hw, hm, hl, hb, hn,
    fun q i hi al t r cr _ => hy q i hi al t r cr⟩, done⟩

/-- **Faulting-walk witness of `memRead_orderedData_runOK2V`** (`S3ReadTagFreeSat`'s out-of-range one). -/
theorem memRead_orderedData_runOK2V_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      OrderedDataHypsV W sX u va n acc c := by
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, hg, hd, ho, hw, hm, hl, hb, hn, hy⟩ :=
    memRead_orderedAny_runOK2NT_sat
  exact ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, by rw [hg]; rfl, hd, ho, hw, hm, hl, hb, hn,
    fun q i hi al t r cr _ => hy q i hi al t r cr⟩

/-- The witnesses are genuine instances. -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, ⟨hW, ha, hI, hs, hh, hd, ho, hw, hm, hl, hb, hn, hy⟩, -⟩ :=
    memRead_orderedData_runOK2V_crossGprOkSat
  have _ := memRead_orderedData_runOK2V hW ha hI hs hh hd ho hw hm hl hb hn hy
  obtain ⟨W, sX, u, va, n, acc, c, ⟨hW, ha, hI, hs, hh, hd, ho, hw, hm, hl, hb, hn, hy⟩, -⟩ :=
    memRead_orderedData_runOK2V_crossSimdOkSat
  have _ := memRead_orderedData_runOK2V hW ha hI hs hh hd ho hw hm hl hb hn hy
  obtain ⟨W, sX, u, va, n, acc, c, ⟨hW, ha, hI, hs, hh, hd, ho, hw, hm, hl, hb, hn, hy⟩, -⟩ :=
    memRead_orderedData_runOK2V_okSat
  have _ := memRead_orderedData_runOK2V hW ha hI hs hh hd ho hw hm hl hb hn hy
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, hh, hd, ho, hw, hm, hl, hb, hn, hy⟩ :=
    memRead_orderedData_runOK2V_sat
  have _ := memRead_orderedData_runOK2V hW ha hI hs hh hd ho hw hm hl hb hn hy
  trivial

end


end IsaWitness.Chip.GB10.S3ReadOrderedDataValueSat
