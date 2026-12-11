/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ReadTagFree
public import IsaWitness.Std.Cycle.Proof.S3ReadTagFreeSat
public import IsaWitness.Chip.GB10.S3StoreOkSat
public import IsaWitness.Chip.GB10.S3ReadCrossSat
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFreeStmt
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3StoreCallsSat
import all IsaWitness.Chip.GB10.S3ReadCrossSat
import all IsaWitness.Chip.GB10.S3OorWitness
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import IsaWitness.Std.Arch.Memory.Internal.LoadRead2
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Cycle.RangeMem
import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal

/-!
# Satisfiability of the tag-free read obligations on a mapped state (decision 12, option A)

The completed-read witnesses. The state is the writable GB10 mapped state of `S3StoreOkSat` (`MappedRW`: four-level
tables at physical `[0, 0x4000)` mapping VA 0 to the page `0x20000`, EL0 read-write), so a data read of VA 0 walks
successfully to `0x20000` and every backing premise is exercised by a real alternative. Each plain-quantity witness
also runs the read to completion (`Mem_read … = .ok`) and keeps `ExecInvW`, with the post state's tags from
`ReadPost` (AMENDMENT (signed by Doug 2026-12-10): read-side tags).

The crossing byte-by-byte obligations' faulting-walk witnesses (`S3ReadCrossSat`'s, without the tags premise) are
here too, since that witness lives in the chip.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Chip.GB10.S3ReadCrossSat
set_option autoImplicit false

open IsaWitness.Chip.GB10.CycleL2Sat IsaWitness.Chip.GB10.S3StoreCallsSat

/-! Faulting-walk witnesses of the retired crossing reads (moved from `S3ReadCrossSat`), the source of the
tag-free and value-agreed ones. -/

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memReadP_byteCross_runOK2`: a 2-byte plain load at `B + 15`. -/
private theorem memReadP_byteCross_runOK2_sat :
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
        ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
            ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update}) ∧
      (∀ i < n, ∀ (aligned : Bool) (t t' : State) (v : BitVec (1 * 8)), t.regs = u.regs →
        AArch64_MemSingle_read (va + BitVec.ofNat 64 i) 1 acc aligned t = .ok v t' → t'.tags = t.tags) := by
  refine ⟨[], s0, s0, B + BitVec.ofNat 64 15, 2, racc, c0, false, witFp, s0_urc.aarch64, s0_inv,
    raccScope 15 (by decide), fun i hi => ?_, rfl, raccData, s0_memory, raccNotOrdered, Or.inl rfl,
    by decide +kernel, crosses15, fun i hi al t _ _ alt hm pa a g p hok => ?_,
    fun i hi al t t' v regs h => ?_⟩
  · rw [lane15 i hi]; exact raccScope (15 + i) (by omega)
  · rw [lane15 i hi] at hm
    first | done | exact (noOk_oor _ (raccOor (15 + i) (by omega) al) alt hm pa a g p hok).elim
  · rw [lane15 i hi] at h
    first | done | exact (read1_error regs (15 + i) (by omega) al v t' h).elim

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memRead_byteCross_runOK2`: a 2-byte plain load at `B + 15`. -/
private theorem memRead_byteCross_runOK2_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (∀ i < n, InScope u (va + BitVec.ofNat 64 i) acc c) ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      DataLoadAcc acc ∧ MemPremises u ∧ (acc.acqsc || acc.acqpc || acc.relsc) = false ∧
      (n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
      IsAligned__1 va (n : Int) = false ∧
      ¬ inQuantity16 va n ∧
      (∀ i < n, ∀ aligned (t : State), t.regs = u.regs → CrossingReadMemory u c acc va n t.mem →
        ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
            ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update}) ∧
      (∀ i < n, ∀ (aligned : Bool) (t t' : State) (v : BitVec (1 * 8)), t.regs = u.regs →
        AArch64_MemSingle_read (va + BitVec.ofNat 64 i) 1 acc aligned t = .ok v t' → t'.tags = t.tags) := by
  refine ⟨[], s0, s0, B + BitVec.ofNat 64 15, 2, racc, c0, witFp, s0_urc.aarch64, s0_inv,
    raccScope 15 (by decide), fun i hi => ?_, rfl, raccData, s0_memory, raccNotOrdered, Or.inl rfl,
    by decide +kernel, crosses15, fun i hi al t _ _ alt hm pa a g p hok => ?_,
    fun i hi al t t' v regs h => ?_⟩
  · rw [lane15 i hi]; exact raccScope (15 + i) (by omega)
  · rw [lane15 i hi] at hm
    first | done | exact (noOk_oor _ (raccOor (15 + i) (by omega) al) alt hm pa a g p hok).elim
  · rw [lane15 i hi] at h
    first | done | exact (read1_error regs (15 + i) (by omega) al v t' h).elim

end IsaWitness.Chip.GB10.S3ReadCrossSat

namespace IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
set_option autoImplicit false

open IsaWitness.Chip.GB10.S3StoreOkSat

/-! ## Data-read descriptors of the mapped state -/

/-- A plain EL0 GPR data-read descriptor, from the mapped state's fetch descriptor. -/
private noncomputable def rd (k : AccessType) (acq exc : Bool) : AccessDescriptor :=
  { MappedRW.wAcc with
    acctype := k
    read := true
    write := false
    relsc := false
    acqsc := acq
    acqpc := false
    exclusive := exc }

private noncomputable abbrev r0 : AccessDescriptor := rd .AccessType_GPR false false

private def okAtP (q : Nat) (alt : Translate.Alt) : Bool :=
  match alt.outcome with
  | .ok pa _ _ _ => pa == q
  | _ => false

set_option maxHeartbeats 4000000 in
-- Every concrete fact of the mapped state used here, in one kernel check.
private theorem rtfFacts :
    (MappedRW.wAcc.transactional = false ∧ MappedRW.wAcc.nonfault = false ∧ MappedRW.wAcc.firstfault = false ∧ MappedRW.wAcc.ls64 = false ∧ MappedRW.wAcc.tagaccess = false ∧ MappedRW.wAcc.a32lsmd = false) ∧
    (MappedRW.wAcc.el = EL0) ∧
    (MappedRW.wAcc.atomicop = false ∧ MappedRW.wAcc.rcw = false) ∧
    (runVal (AArch64_S1Enabled c1.regime .AccessType_GPR) s1 = some true) ∧
    (runVal (AArch64_S1Enabled c1.regime .AccessType_ASIMD) s1 = some true) ∧
    (featureAt s1.regs .FEAT_AA64EL0 = true) ∧
    (featureAt s1.regs .FEAT_AA32EL1 = false ∧ featureAt s1.regs .FEAT_AA32EL2 = false ∧ featureAt s1.regs .FEAT_AA32EL3 = false) ∧
    (Register.SPESampleInFlight.get s1.regs = false) ∧
    (runVal (BigEndian .AccessType_GPR) s1 = some false) ∧
    (runVal (BigEndian .AccessType_ASIMD) s1 = some false) ∧
    (readsOk (translate c1 (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf (rd .AccessType_GPR false false) true) 0#64).reads = true) ∧
    ((translate c1 (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf (rd .AccessType_GPR false false) true) 0#64).alts.all okAt = true) ∧
    ((translate c1 (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf (rd .AccessType_GPR false false) false) 0#64).alts.all okAt = true) ∧
    (readsOk (translate c1 (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf r0 true) 8#64).reads = true) ∧
    ((translate c1 (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf r0 true) 8#64).alts.all (okAtP 0x20008) = true) ∧
    ((translate c1 (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf r0 false) 8#64).alts.all (okAtP 0x20008) = true) ∧
    ((translate c1 (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf r0 true) 0#64).alts.all (fun alt => alt.update.isNone) = true) ∧
    ((translate c1 (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf r0 false) 0#64).alts.all (fun alt => alt.update.isNone) = true) := by
  decide +kernel
private theorem wPlain : MappedRW.wAcc.transactional = false ∧ MappedRW.wAcc.nonfault = false ∧ MappedRW.wAcc.firstfault = false ∧ MappedRW.wAcc.ls64 = false ∧ MappedRW.wAcc.tagaccess = false ∧ MappedRW.wAcc.a32lsmd = false := rtfFacts.1
private theorem wEl : MappedRW.wAcc.el = EL0 := rtfFacts.2.1
private theorem wAtomic : MappedRW.wAcc.atomicop = false ∧ MappedRW.wAcc.rcw = false := rtfFacts.2.2.1
private theorem r_s1onG : runVal (AArch64_S1Enabled c1.regime .AccessType_GPR) s1 = some true := rtfFacts.2.2.2.1
private theorem r_s1onA : runVal (AArch64_S1Enabled c1.regime .AccessType_ASIMD) s1 = some true := rtfFacts.2.2.2.2.1
private theorem r_aa64 : featureAt s1.regs .FEAT_AA64EL0 = true := rtfFacts.2.2.2.2.2.1
private theorem r_noA32 : featureAt s1.regs .FEAT_AA32EL1 = false ∧ featureAt s1.regs .FEAT_AA32EL2 = false ∧ featureAt s1.regs .FEAT_AA32EL3 = false := rtfFacts.2.2.2.2.2.2.1
private theorem r_noSPE : Register.SPESampleInFlight.get s1.regs = false := rtfFacts.2.2.2.2.2.2.2.1
private theorem r_bigG : runVal (BigEndian .AccessType_GPR) s1 = some false := rtfFacts.2.2.2.2.2.2.2.2.1
private theorem r_bigA : runVal (BigEndian .AccessType_ASIMD) s1 = some false := rtfFacts.2.2.2.2.2.2.2.2.2.1
private theorem readsGood : readsOk (translate c1 (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf (rd .AccessType_GPR false false) true) 0#64).reads = true := rtfFacts.2.2.2.2.2.2.2.2.2.2.1
private theorem allOkRT : (translate c1 (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf (rd .AccessType_GPR false false) true) 0#64).alts.all okAt = true := rtfFacts.2.2.2.2.2.2.2.2.2.2.2.1
private theorem allOkRF : (translate c1 (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf (rd .AccessType_GPR false false) false) 0#64).alts.all okAt = true := rtfFacts.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem readsGood8 : readsOk (translate c1 (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf r0 true) 8#64).reads = true := rtfFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem allOk8T : (translate c1 (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf r0 true) 8#64).alts.all (okAtP 0x20008) = true := rtfFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem allOk8F : (translate c1 (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf r0 false) 8#64).alts.all (okAtP 0x20008) = true := rtfFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem allNone0T : (translate c1 (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf r0 true) 0#64).alts.all (fun alt => alt.update.isNone) = true := rtfFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem allNone0F : (translate c1 (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf r0 false) 0#64).alts.all (fun alt => alt.update.isNone) = true := rtfFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Every data-read descriptor here walks like the plain GPR one. -/
private theorem accessOf_rd (k : AccessType) (acq exc al : Bool) (hk : k = .AccessType_GPR ∨ k = .AccessType_ASIMD) :
    accessOf (rd k acq exc) al = accessOf (rd .AccessType_GPR false false) al := by
  rcases hk with rfl | rfl <;> rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem scope (k : AccessType) (acq exc : Bool) (hk : k = .AccessType_GPR ∨ k = .AccessType_ASIMD) :
    InScope s1 0#64 (rd k acq exc) c1 where
  cfg := MappedRW.cfg_eq
  el0 := wEl
  nonsecure := MappedRW.accNS
  kind := by rcases hk with rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inr rfl)
  plain := wPlain
  s1on := by
    rcases hk with rfl | rfl
    · exact r_s1onG
    · exact r_s1onA
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := r_aa64
  noA32 := r_noA32
  curSS := MappedRW.curSS
  noSPE := r_noSPE
  debugQuiet := ⟨by
    rcases MappedRW.genDbg with h | h
    · exact ⟨true, h, Or.inr MappedRW.mde0⟩
    · exact ⟨false, h, Or.inr MappedRW.mde0⟩, MappedRW.noHaltBW⟩
  descMem := by
    intro a ha i hi
    rw [MappedRW.memOf_st, accessOf_rd k acq exc true hk] at ha
    have h := List.all_eq_true.mp readsGood a ha
    have h2 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h2
    obtain ⟨⟨h1, h2⟩, h3⟩ := h2
    exact ⟨by rw [MappedRW.get?_st]; exact h1, h2, h3⟩

set_option maxHeartbeats 2000000 in
private theorem allOkR (al : Bool) :
    (translate c1 (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0)
      (accessOf (rd .AccessType_GPR false false) al) 0#64).alts.all okAt = true := by
  cases al
  · exact allOkRF
  · exact allOkRT

/-- Every alternative of a data read of VA 0 is ok, at the page `0x20000`. -/
private theorem okAltR (k : AccessType) (acq exc : Bool) (hk : k = .AccessType_GPR ∨ k = .AccessType_ASIMD)
    {al : Bool} {alt : Translate.Alt} (h : alt ∈ (translate c1 (memOf s1) (accessOf (rd k acq exc) al) 0#64).alts) :
    ∃ a g p, alt.outcome = .ok 0x20000 a g p := by
  rw [MappedRW.memOf_st, accessOf_rd k acq exc al hk] at h
  have hk := List.all_eq_true.mp (allOkR al) alt h
  unfold okAt at hk
  revert hk
  cases alt.outcome with
  | ok pa a g p => intro hk; simp only [beq_iff_eq] at hk; subst hk; exact ⟨a, g, p, rfl⟩
  | fault k l => intro hk; cases hk

/-- The page `0x20000` is backed RAM, also after the walk's own update. -/
private theorem pageSome (u : Option LeafUpdate) (ee : Bool) (i : Nat) (hi : i < 16) :
    ((applyUpdate ee s1.mem u).get? (0x20000 + i)).isSome := by
  apply applyUpdate_isSome
  exact (MappedRW.backed (u := false) (0x20000 + i) (Or.inr ⟨by omega, by omega⟩)).1

private theorem pageRegular (i : Nat) (hi : i < 16) : isMMIO (0x20000 + i) = false := by
  unfold isMMIO
  have : (0x20000 + i) >>> 16 = 2 := by rw [Nat.shiftRight_eq_div_pow]; omega
  rw [this]; decide

/-- The backing premise of an `n ≤ 16`-byte data read of VA 0, in its `isSome` form. -/
private theorem backedSome (k : AccessType) (acq exc al : Bool) (hk : k = .AccessType_GPR ∨ k = .AccessType_ASIMD)
    (n : Nat) (hn : n ≤ 16) :
    ∀ alt ∈ (translate c1 (memOf s1) (accessOf (rd k acq exc) al) 0#64).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ∀ i < n, ((applyUpdate c1.ee s1.mem alt.update).get? (pa + i)).isSome := by
  intro alt h pa attrs ng gp hok
  obtain ⟨a, g, p, ho⟩ := okAltR k acq exc hk h
  rw [ho] at hok
  cases hok
  exact ⟨fun i hi => pageRegular i (by omega), by omega, fun i hi => pageSome _ _ i (by omega)⟩

/-- The backing premise of an `n ≤ 16`-byte data read of VA 0, in its `ReadBacked` form. -/
private theorem backedRam (k : AccessType) (acq exc al : Bool) (hk : k = .AccessType_GPR ∨ k = .AccessType_ASIMD)
    (n : Nat) (hn : n ≤ 16) :
    ∀ alt ∈ (translate c1 (memOf s1) (accessOf (rd k acq exc) al) 0#64).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ReadBacked n pa {s1 with mem := applyUpdate c1.ee s1.mem alt.update} := by
  intro alt h pa attrs ng gp hok
  obtain ⟨regular, bound, some⟩ := backedSome k acq exc al hk n hn alt h pa attrs ng gp hok
  refine ⟨regular, bound, ?_⟩
  unfold ReadBacked
  intro i hi
  exact Option.isSome_iff_exists.mp (some i hi)

set_option maxRecDepth 100000 in
private theorem rdData (k : AccessType) (acq : Bool) (hk : k = .AccessType_GPR ∨ k = .AccessType_ASIMD) :
    DataLoadAcc (rd k acq false) where
  data := hk
  write := rfl
  read := rfl
  plain := ⟨rfl, wAtomic⟩

set_option maxRecDepth 100000 in
private theorem rdLittle (k : AccessType) (acq exc : Bool) (hk : k = .AccessType_GPR ∨ k = .AccessType_ASIMD) :
    runVal (BigEndian (rd k acq exc).acctype) s1 = some false := by
  rcases hk with rfl | rfl
  · exact r_bigG
  · exact r_bigA

private theorem s1_nRW : s1.regs.PSTATE.nRW = 0#1 := rfl

private theorem q0 (n : Nat) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) : inQuantity16 0#64 n := by
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> unfold inQuantity16 <;> decide +kernel

/-! ## The second 8-byte half of a 16-byte read of VA 0 -/

/-- An ordered (`acqpc`, LDAPUR) AdvSIMD data-read descriptor. -/
private noncomputable def rdpc : AccessDescriptor := { rd .AccessType_ASIMD false false with acqpc := true }

private theorem accessOf_rdpc (al : Bool) : accessOf rdpc al = accessOf r0 al := rfl

set_option maxHeartbeats 2000000 in
private theorem allOk8 (al : Bool) :
    (translate c1 (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf r0 al) 8#64).alts.all
      (okAtP 0x20008) = true := by
  cases al
  · exact allOk8F
  · exact allOk8T

set_option maxHeartbeats 2000000 in
/-- The walk of VA 0 updates no descriptor (the page descriptor's access flag is already set). -/
private theorem allNone0 (al : Bool) :
    (translate c1 (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf r0 al) 0#64).alts.all
      (fun alt => alt.update.isNone) = true := by
  cases al
  · exact allNone0F
  · exact allNone0T

private theorem cfg8 : cfgAt s1 8#64 = some c1 :=
  (cfgAt_sameVARange _ _ _ (by decide)).trans MappedRW.cfg_eq

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem scope8 (k : AccessType) (hk : k = .AccessType_GPR ∨ k = .AccessType_ASIMD) :
    InScope s1 8#64 (rd k false false) c1 where
  cfg := cfg8
  el0 := wEl
  nonsecure := MappedRW.accNS
  kind := by rcases hk with rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inr rfl)
  plain := wPlain
  s1on := by
    rcases hk with rfl | rfl
    · exact r_s1onG
    · exact r_s1onA
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := r_aa64
  noA32 := r_noA32
  curSS := MappedRW.curSS
  noSPE := r_noSPE
  debugQuiet := ⟨by
    rcases MappedRW.genDbg with h | h
    · exact ⟨true, h, Or.inr MappedRW.mde0⟩
    · exact ⟨false, h, Or.inr MappedRW.mde0⟩, MappedRW.noHaltBW⟩
  descMem := by
    intro a ha i hi
    rw [MappedRW.memOf_st, accessOf_rd k false false true hk] at ha
    have h := List.all_eq_true.mp readsGood8 a ha
    have h2 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h2
    obtain ⟨⟨h1, h2⟩, h3⟩ := h2
    exact ⟨by rw [MappedRW.get?_st]; exact h1, h2, h3⟩

set_option maxRecDepth 100000 in
/-- `rdpc` is in scope wherever the unordered AdvSIMD descriptor is (`acqpc` is not an `InScope` field). -/
private theorem scopePC {va : BitVec 64} (S : InScope s1 va (rd .AccessType_ASIMD false false) c1) :
    InScope s1 va rdpc c1 :=
  ⟨S.cfg, S.el0, S.nonsecure, S.kind, S.plain, S.s1on, S.execEL0, S.aarch64, S.aa64el0, S.noA32, S.curSS,
    S.noSPE, S.debugQuiet, S.descMem⟩

private theorem va8 : BitVec.addInt 0#64 8 = 8#64 := by decide +kernel

/-- The full tag-free hypothesis set of the two-half AdvSIMD read of VA 0 (`pair = false`), from the per-descriptor
facts; every alternative of the first half's walk is a success. -/
private theorem simdHyps (acc : AccessDescriptor) (hA : ∀ al, accessOf acc al = accessOf r0 al)
    (S0 : InScope s1 0#64 acc c1) (S8 : InScope s1 8#64 acc c1) (D : DataLoadAcc acc)
    (simd : acc.acctype = .AccessType_ASIMD) (L : runVal (BigEndian acc.acctype) s1 = some false)
    (OA : (acc.acqsc || acc.acqpc || acc.relsc) = true → IsAligned__1 0#64 (if false then 8 else 16) = true) :
    SimdHalvesReadHypsNT [] s1 s1 0#64 acc c1 false ∧
      ∀ alt ∈ (translate c1 (memOf s1) (accessOf acc (IsAligned__1 0#64 (if false then 8 else 16))) 0#64).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p := by
  have okAt0 : ∀ {al : Bool} {alt : Translate.Alt}, alt ∈ (translate c1 (memOf s1) (accessOf acc al) 0#64).alts →
      ∃ a g p, alt.outcome = .ok 0x20000 a g p := by
    intro al alt h
    rw [hA] at h
    exact okAltR .AccessType_GPR false false (.inl rfl) h
  refine ⟨⟨witFp, s1_nRW, s1_inv, S0, D, simd, MappedRW.memPremises, rfl, L, OA, ?_, ?_⟩, ?_⟩
  · intro alt h pa attrs ng gp hok
    obtain ⟨a, g, p, ho⟩ := okAt0 h
    rw [ho] at hok
    cases hok
    refine ⟨fun i hi => pageRegular i (by omega), by omega, ?_⟩
    unfold ReadBacked
    intro i hi
    exact Option.isSome_iff_exists.mp (pageSome _ _ i (by omega))
  · intro low t post
    obtain ⟨alt0, mem0, pa0, a0, g0, p0, ok0, regs, mem, -⟩ := post
    rw [MappedRW.memOf_st, hA] at mem0
    have none0 := List.all_eq_true.mp (allNone0 _) alt0 mem0
    have tm : t.mem = s1.mem := by
      rw [mem]
      cases h : alt0.update with
      | none => rfl
      | some _ => rw [h] at none0; cases none0
    have sameMem : memOf t = memOf s1 := by unfold memOf; rw [tm]
    rw [va8]
    refine ⟨inScope_same_regs_mem S8 regs tm, ?_⟩
    intro alt h pa attrs ng gp hok
    rw [sameMem, MappedRW.memOf_st, hA] at h
    have hk := List.all_eq_true.mp (allOk8 _) alt h
    unfold okAtP at hk
    rw [hok] at hk
    simp only [beq_iff_eq] at hk
    subst hk
    refine ⟨fun i hi => by rw [show 0x20008 + i = 0x20000 + (8 + i) by omega]; exact pageRegular (8 + i) (by omega),
      by omega, ?_⟩
    unfold ReadBacked
    intro i hi
    rw [tm]
    rw [show 0x20008 + i = 0x20000 + (8 + i) by omega]
    exact Option.isSome_iff_exists.mp (pageSome alt.update c1.ee (8 + i) (by omega))
  · intro alt h
    obtain ⟨a, g, p, ho⟩ := okAt0 h
    exact ⟨0x20000, a, g, p, ho⟩

public section

set_option maxRecDepth 100000 in
/-- **Satisfiability of the hypotheses of `memRead_runOK2NT`, completed read**: an 8-byte EL0 GPR read of VA 0 on
the mapped state, whose walk succeeds; the read runs to completion and keeps `ExecInvW`. -/
theorem memRead_runOK2NT_okSat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ DataLoadAcc acc ∧
      (acc.acqsc || acc.acqpc || acc.relsc) = false ∧ inQuantity16 va n ∧ MemPremises u ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome) ∧
      ∃ v t, Mem_read va n acc u = .ok v t ∧ ExecInvW W sX t := by
  have hw : (8 = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16) := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hq := q0 8 hw
  have sc := scope .AccessType_GPR false false (.inl rfl)
  have hd := rdData .AccessType_GPR false (.inl rfl)
  have hl := rdLittle .AccessType_GPR false false (.inl rfl)
  have back := backedSome .AccessType_GPR false false (IsAligned__1 0#64 8) (.inl rfl) 8 (by decide)
  have notOrd : ((rd .AccessType_GPR false false).acqsc || (rd .AccessType_GPR false false).acqpc ||
      (rd .AccessType_GPR false false).relsc) = false := by decide +kernel
  have noH : ((rd .AccessType_GPR false false).acctype == .AccessType_ASIMD && 8 == 16 && IsAligned__1 0#64 8) =
      false := rfl
  have ready : ∀ alt ∈ (translate c1 (memOf s1) (accessOf (rd .AccessType_GPR false false)
      (IsAligned__1 0#64 (8 : Nat))) 0#64).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
        ∀ i < 8, ((applyUpdate c1.ee s1.mem alt.update).get? (pa + i)).isSome := by
    intro alt h
    obtain ⟨a, g, p, ho⟩ := okAltR .AccessType_GPR false false (.inl rfl) h
    exact ⟨0x20000, a, g, p, ho, back alt h _ _ _ _ ho⟩
  obtain ⟨value, final, completed, post⟩ := memRead2_quantitySingle_run false sc hd MappedRW.memPremises hw hq noH hl
    (fun o => by rw [notOrd] at o; cases o) ready
  have hrun : Mem_read 0#64 8 (rd .AccessType_GPR false false) s1 = .ok value final := by
    unfold Mem_read
    simp only [show (8 == 1 || 8 == 2 || 8 == 4 || 8 == 8 || 8 == 16) = true from rfl, ArmFull.assert,
      PreSail.assert, ite_true, pure_bind, Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]
  exact ⟨[], s1, s1, 0#64, 8, rd .AccessType_GPR false false, c1, witFp, s1_nRW, s1_inv, sc, noH, hw, hd, notOrd,
    hq, MappedRW.memPremises, hl, back, value, final, hrun, execInvW_readPostNT s1_inv sc.cfg post⟩

/-- The witness is a genuine instance of `memRead_runOK2NT`. -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, hh, hw, hd, ho, hq, hm, hl, hb, -⟩ := memRead_runOK2NT_okSat
  have _ := memRead_runOK2NT hW ha hI hs hh hw hd ho hq hm hl hb
  trivial

set_option maxRecDepth 100000 in
/-- **Satisfiability of the hypotheses of `memReadP_runOK2NT`, completed read**: a 16-byte EL0 GPR pair read (`readP`,
two 8-byte halves) of VA 0 on the mapped state; the read runs to completion and keeps `ExecInvW`. -/
theorem memReadP_runOK2NT_okSat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg)
      (pair : Bool),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ (pair = true → n = 8 ∨ n = 16) ∧ DataLoadAcc acc ∧
      (acc.acqsc || acc.acqpc || acc.relsc) = false ∧ inQuantity16 va n ∧ MemPremises u ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (isAligned va (if pair then n / 2 else n))) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome) ∧
      ∃ v t, Mem_read__1 va n acc pair u = .ok v t ∧ ExecInvW W sX t := by
  have hw : (16 = 1 ∨ 16 = 2 ∨ 16 = 4 ∨ 16 = 8 ∨ 16 = 16) := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hq := q0 16 hw
  have sc := scope .AccessType_GPR false false (.inl rfl)
  have hd := rdData .AccessType_GPR false (.inl rfl)
  have hl := rdLittle .AccessType_GPR false false (.inl rfl)
  have back := backedSome .AccessType_GPR false false (isAligned 0#64 (if true then 16 / 2 else 16)) (.inl rfl) 16
    (by decide)
  have notOrd : ((rd .AccessType_GPR false false).acqsc || (rd .AccessType_GPR false false).acqpc ||
      (rd .AccessType_GPR false false).relsc) = false := by decide +kernel
  have noH : ((rd .AccessType_GPR false false).acctype == .AccessType_ASIMD && 16 == 16 && IsAligned__1 0#64 8) =
      false := rfl
  have ready : ∀ alt ∈ (translate c1 (memOf s1) (accessOf (rd .AccessType_GPR false false)
      (isAligned 0#64 (if true then 16 / 2 else 16))) 0#64).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < 16, isMMIO (pa + i) = false) ∧ pa + 16 ≤ 2 ^ 56 ∧
        ∀ i < 16, ((applyUpdate c1.ee s1.mem alt.update).get? (pa + i)).isSome := by
    intro alt h
    obtain ⟨a, g, p, ho⟩ := okAltR .AccessType_GPR false false (.inl rfl) h
    exact ⟨0x20000, a, g, p, ho, back alt h _ _ _ _ ho⟩
  obtain ⟨value, final, completed, post⟩ :=
    Mem.Store.memRead2_quantity_run (hi := false) (pair := true) (aligned := isAligned 0#64 (if true then 16 / 2 else 16))
      sc hd MappedRW.memPremises hw (fun _ => Or.inr rfl) hq rfl noH hl ready (fun o => by rw [notOrd] at o; cases o)
  have hrun : Mem_read__1 0#64 16 (rd .AccessType_GPR false false) true s1 =
      .ok (Sail.BitVec.castWidth value) final := by
    unfold Mem_read__1
    simp only [show (16 == 1 || 16 == 2 || 16 == 4 || 16 == 8 || 16 == 16) = true from rfl, ArmFull.assert,
      PreSail.assert, ite_true, pure_bind, Functor.map, EStateM.map, completed, bind, EStateM.bind, pure,
      EStateM.pure]
  exact ⟨[], s1, s1, 0#64, 16, rd .AccessType_GPR false false, c1, true, witFp, s1_nRW, s1_inv, sc, noH, hw,
    fun _ => Or.inr rfl, hd, notOrd, hq, MappedRW.memPremises, hl, back, _, final, hrun,
    execInvW_readPostNT s1_inv sc.cfg post⟩

set_option maxRecDepth 100000 in
/-- **Satisfiability of the hypotheses of `memRead_ordered_runOK2NT`, completed read**: an aligned 8-byte EL0 acquire
GPR read of VA 0 on the mapped state (so `orderedAligned` is used); the read runs to completion. -/
theorem memRead_ordered_runOK2NT_okSat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ DataLoadAcc acc ∧
      (acc.acqsc || acc.acqpc || acc.relsc) = true ∧
      ((acc.acqsc || acc.acqpc || acc.relsc) = true → IsAligned__1 va n = true) ∧
      inQuantity16 va n ∧ MemPremises u ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome) ∧
      ∃ v t, Mem_read va n acc u = .ok v t ∧ ExecInvW W sX t := by
  have hw : (8 = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16) := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hq := q0 8 hw
  have sc := scope .AccessType_GPR true false (.inl rfl)
  have hd := rdData .AccessType_GPR true (.inl rfl)
  have hl := rdLittle .AccessType_GPR true false (.inl rfl)
  have back := backedSome .AccessType_GPR true false (IsAligned__1 0#64 8) (.inl rfl) 8 (by decide)
  have ord : ((rd .AccessType_GPR true false).acqsc || (rd .AccessType_GPR true false).acqpc ||
      (rd .AccessType_GPR true false).relsc) = true := rfl
  have al8 : IsAligned__1 0#64 (8 : Nat) = true := by decide +kernel
  have noH : ((rd .AccessType_GPR true false).acctype == .AccessType_ASIMD && 8 == 16 && IsAligned__1 0#64 8) =
      false := rfl
  have ready : ∀ alt ∈ (translate c1 (memOf s1) (accessOf (rd .AccessType_GPR true false)
      (IsAligned__1 0#64 (8 : Nat))) 0#64).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
        ∀ i < 8, ((applyUpdate c1.ee s1.mem alt.update).get? (pa + i)).isSome := by
    intro alt h
    obtain ⟨a, g, p, ho⟩ := okAltR .AccessType_GPR true false (.inl rfl) h
    exact ⟨0x20000, a, g, p, ho, back alt h _ _ _ _ ho⟩
  obtain ⟨value, final, completed, post⟩ := memRead2_quantitySingle_run false sc hd MappedRW.memPremises hw hq noH hl
    (fun _ => al8) ready
  have hrun : Mem_read 0#64 8 (rd .AccessType_GPR true false) s1 = .ok value final := by
    unfold Mem_read
    simp only [show (8 == 1 || 8 == 2 || 8 == 4 || 8 == 8 || 8 == 16) = true from rfl, ArmFull.assert,
      PreSail.assert, ite_true, pure_bind, Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]
  exact ⟨[], s1, s1, 0#64, 8, rd .AccessType_GPR true false, c1, witFp, s1_nRW, s1_inv, sc, noH, hw, hd, ord,
    fun _ => al8, hq, MappedRW.memPremises, hl, back, value, final, hrun, execInvW_readPostNT s1_inv sc.cfg post⟩

set_option maxRecDepth 100000 in
/-- **Satisfiability of the hypotheses of `memRead_orderedAny_runOK2NT`, completed read**: an aligned 8-byte EL0
acquire GPR read of VA 0 on the mapped state (in one quantity, so the lane premises are vacuous); the read runs to
completion. -/
private theorem memRead_orderedAny_runOK2NT_okSat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      acc.acctype = .AccessType_GPR ∧ DataLoadAcc acc ∧ (acc.acqsc || acc.acqpc || acc.relsc) = true ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ MemPremises u ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (inQuantity16 va n →
        ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p →
            (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
              ReadBacked n pa {u with mem := applyUpdate c.ee u.mem alt.update}) ∧
      (¬ inQuantity16 va n → ∀ i < n, InScope u (va + BitVec.ofNat 64 i) acc c) ∧
      (¬ inQuantity16 va n → ∀ i < n, ∀ aligned (t : State), t.regs = u.regs →
        Translate.Proof.CrossingReadMemory u c acc va n t.mem →
        ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p →
            (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
              ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update}) ∧
      ∃ v t, Mem_read va n acc u = .ok v t ∧ ExecInvW W sX t := by
  have hw : (8 = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16) := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hq := q0 8 hw
  have sc := scope .AccessType_GPR true false (.inl rfl)
  have hd := rdData .AccessType_GPR true (.inl rfl)
  have hl := rdLittle .AccessType_GPR true false (.inl rfl)
  have back := backedSome .AccessType_GPR true false (IsAligned__1 0#64 8) (.inl rfl) 8 (by decide)
  have al8 : IsAligned__1 0#64 (8 : Nat) = true := by decide +kernel
  have noH : ((rd .AccessType_GPR true false).acctype == .AccessType_ASIMD && 8 == 16 && IsAligned__1 0#64 8) =
      false := rfl
  have ready : ∀ alt ∈ (translate c1 (memOf s1) (accessOf (rd .AccessType_GPR true false)
      (IsAligned__1 0#64 (8 : Nat))) 0#64).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
        ∀ i < 8, ((applyUpdate c1.ee s1.mem alt.update).get? (pa + i)).isSome := by
    intro alt h
    obtain ⟨a, g, p, ho⟩ := okAltR .AccessType_GPR true false (.inl rfl) h
    exact ⟨0x20000, a, g, p, ho, back alt h _ _ _ _ ho⟩
  obtain ⟨value, final, completed, post⟩ := memRead2_quantitySingle_run false sc hd MappedRW.memPremises hw hq noH hl
    (fun _ => al8) ready
  have hrun : Mem_read 0#64 8 (rd .AccessType_GPR true false) s1 = .ok value final := by
    unfold Mem_read
    simp only [show (8 == 1 || 8 == 2 || 8 == 4 || 8 == 8 || 8 == 16) = true from rfl, ArmFull.assert,
      PreSail.assert, ite_true, pure_bind, Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]
  exact ⟨[], s1, s1, 0#64, 8, rd .AccessType_GPR true false, c1, witFp, s1_nRW, s1_inv, sc, rfl, hd, rfl, hw,
    MappedRW.memPremises, hl, fun _ => backedRam .AccessType_GPR true false (IsAligned__1 0#64 8) (.inl rfl) 8
      (by decide), fun h => absurd hq h, fun h => absurd hq h, value, final, hrun,
    execInvW_readPostNT s1_inv sc.cfg post⟩

set_option maxRecDepth 100000 in
/-- **Satisfiability of statement E without the tags premise, successful walk**: an 8-byte EL0 exclusive GPR read
(LDXR) of VA 0 on the mapped state; every alternative of its walk is a success, so the backing premise is exercised
by a real alternative. -/
theorem exclReadHypsNT_okSat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      ExclReadHypsNT W sX u va n acc c ∧
      ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts, ∃ pa a g p,
        alt.outcome = .ok pa a g p := by
  refine ⟨[], s1, s1, 0#64, 8, rd .AccessType_GPR false true, c1,
    ⟨witFp, s1_nRW, s1_inv, scope .AccessType_GPR false true (.inl rfl), rfl, rfl, wAtomic.2,
      MappedRW.memPremises, rdLittle .AccessType_GPR false true (.inl rfl), Or.inr (Or.inr (Or.inr (Or.inl rfl))),
      fun _ => backedRam .AccessType_GPR false true (IsAligned__1 0#64 8) (.inl rfl) 8 (by decide)⟩,
    fun alt h => ?_⟩
  obtain ⟨a, g, p, ho⟩ := okAltR .AccessType_GPR false true (.inl rfl) h
  exact ⟨0x20000, a, g, p, ho⟩

/-- The witnesses are genuine instances. -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, pair, hW, ha, hI, hs, hh, hw, hp, hd, ho, hq, hm, hl, hb, -⟩ :=
    memReadP_runOK2NT_okSat
  have _ := memReadP_runOK2NT hW ha hI pair hs hh hw hp hd ho hq hm hl hb
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, hh, hw, hd, _, ho, hq, hm, hl, hb, -⟩ :=
    memRead_ordered_runOK2NT_okSat
  have _ := memRead_ordered_runOK2NT hW ha hI hs hh hw hd ho hq hm hl hb
  obtain ⟨W, sX, u, va, n, acc, c, hyps, -⟩ := exclReadHypsNT_okSat
  have _ := exclReadObligationNT W sX u va n acc c hyps
  trivial

end

public section

set_option maxRecDepth 100000 in
/-- **Satisfiability of statement S without the tags premises, successful walks**: a 16-byte EL0 AdvSIMD read (LDR Q)
of VA 0 on the mapped state, in two 8-byte halves; every alternative of the first half's walk is a success, and the
second half (VA 8) is in scope and backed after it. -/
theorem simdHalvesReadHypsNT_okSat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Translate.Cfg),
      (acc.acqsc || acc.acqpc || acc.relsc) = false ∧ SimdHalvesReadHypsNT W sX u va acc c false ∧
      ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va (if false then 8 else 16))) va).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p := by
  have notOrd : ((rd .AccessType_ASIMD false false).acqsc || (rd .AccessType_ASIMD false false).acqpc ||
      (rd .AccessType_ASIMD false false).relsc) = false := by decide +kernel
  obtain ⟨hyps, walk⟩ := simdHyps (rd .AccessType_ASIMD false false)
    (fun al => accessOf_rd .AccessType_ASIMD false false al (.inr rfl))
    (scope .AccessType_ASIMD false false (.inr rfl)) (scope8 .AccessType_ASIMD (.inr rfl))
    (rdData .AccessType_ASIMD false (.inr rfl)) rfl (rdLittle .AccessType_ASIMD false false (.inr rfl))
    (fun o => by rw [notOrd] at o; cases o)
  exact ⟨[], s1, s1, 0#64, rd .AccessType_ASIMD false false, c1, notOrd, hyps, walk⟩

set_option maxRecDepth 100000 in
/-- **Satisfiability of statement S without the tags premises, ordered, successful walks**: a 16-byte EL0 ordered
(`acqpc`, LDAPUR Q) AdvSIMD read of VA 0 on the mapped state; `orderedAligned` holds (VA 0 is 16-byte aligned). -/
theorem simdHalvesReadHypsOrderedNT_okSat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Translate.Cfg),
      acc.acqpc = true ∧ SimdHalvesReadHypsNT W sX u va acc c false ∧
      ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va (if false then 8 else 16))) va).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p := by
  have D := rdData .AccessType_ASIMD false (.inr rfl)
  obtain ⟨hyps, walk⟩ := simdHyps rdpc accessOf_rdpc
    (scopePC (scope .AccessType_ASIMD false false (.inr rfl))) (scopePC (scope8 .AccessType_ASIMD (.inr rfl)))
    ⟨D.data, D.write, D.read, D.plain⟩ rfl (rdLittle .AccessType_ASIMD false false (.inr rfl))
    (fun _ => by decide +kernel)
  exact ⟨[], s1, s1, 0#64, rdpc, c1, rfl, hyps, walk⟩

set_option maxRecDepth 100000 in
/-- **Satisfiability of the hypotheses of `memReadP_ordered_runOK2NT`, completed read**: a 16-byte EL0 acquire GPR
pair read (two 8-byte halves, aligned at 8) of VA 0 on the mapped state; the read runs to completion. -/
theorem memReadP_ordered_runOK2NT_okSat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg)
      (pair : Bool),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ (pair = true → n = 8 ∨ n = 16) ∧ DataLoadAcc acc ∧
      (acc.acqsc || acc.acqpc || acc.relsc) = true ∧
      ((acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va (if pair then n / 2 else n) = true) ∧
      inQuantity16 va n ∧ MemPremises u ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (isAligned va (if pair then n / 2 else n))) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome) ∧
      ∃ v t, Mem_read__1 va n acc pair u = .ok v t ∧ ExecInvW W sX t := by
  have hw : (16 = 1 ∨ 16 = 2 ∨ 16 = 4 ∨ 16 = 8 ∨ 16 = 16) := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hq := q0 16 hw
  have sc := scope .AccessType_GPR true false (.inl rfl)
  have hd := rdData .AccessType_GPR true (.inl rfl)
  have hl := rdLittle .AccessType_GPR true false (.inl rfl)
  have back := backedSome .AccessType_GPR true false (isAligned 0#64 (if true then 16 / 2 else 16)) (.inl rfl) 16
    (by decide)
  have al : isAligned 0#64 (if true then 16 / 2 else 16) = true := by decide +kernel
  have noH : ((rd .AccessType_GPR true false).acctype == .AccessType_ASIMD && 16 == 16 && IsAligned__1 0#64 8) =
      false := rfl
  have ready : ∀ alt ∈ (translate c1 (memOf s1) (accessOf (rd .AccessType_GPR true false)
      (isAligned 0#64 (if true then 16 / 2 else 16))) 0#64).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < 16, isMMIO (pa + i) = false) ∧ pa + 16 ≤ 2 ^ 56 ∧
        ∀ i < 16, ((applyUpdate c1.ee s1.mem alt.update).get? (pa + i)).isSome := by
    intro alt h
    obtain ⟨a, g, p, ho⟩ := okAltR .AccessType_GPR true false (.inl rfl) h
    exact ⟨0x20000, a, g, p, ho, back alt h _ _ _ _ ho⟩
  obtain ⟨value, final, completed, post⟩ :=
    Mem.Store.memRead2_quantity_run (hi := false) (pair := true) (aligned := isAligned 0#64 (if true then 16 / 2 else 16))
      sc hd MappedRW.memPremises hw (fun _ => Or.inr rfl) hq rfl noH hl ready (fun _ => al)
  have hrun : Mem_read__1 0#64 16 (rd .AccessType_GPR true false) true s1 =
      .ok (Sail.BitVec.castWidth value) final := by
    unfold Mem_read__1
    simp only [show (16 == 1 || 16 == 2 || 16 == 4 || 16 == 8 || 16 == 16) = true from rfl, ArmFull.assert,
      PreSail.assert, ite_true, pure_bind, Functor.map, EStateM.map, completed, bind, EStateM.bind, pure,
      EStateM.pure]
  exact ⟨[], s1, s1, 0#64, 16, rd .AccessType_GPR true false, c1, true, witFp, s1_nRW, s1_inv, sc, noH, hw,
    fun _ => Or.inr rfl, hd, rfl, fun _ => al, hq, MappedRW.memPremises, hl, back, _, final, hrun,
    execInvW_readPostNT s1_inv sc.cfg post⟩

/-- The witness is a genuine instance. -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, pair, hW, ha, hI, hs, hh, hw, hp, hd, _, ho, hq, hm, hl, hb, -⟩ :=
    memReadP_ordered_runOK2NT_okSat
  have _ := memReadP_ordered_runOK2NT hW ha hI pair hs hh hw hp hd ho hq hm hl hb
  trivial

/-! ## Crossing byte-by-byte reads: the faulting-walk witnesses without the tags premise -/

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memReadP_byteCross_runOK2NT`: the witness of `memReadP_byteCross_runOK2_sat` (faulting walk; burn-5's out-of-range-VA state), without its tags premise. -/
private theorem memReadP_byteCross_runOK2NT_sat :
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
        ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
            ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update}) := by
  obtain ⟨W, sX, u, va, n, acc, c, pair, hW, ha, hI, hs, hss, hh, hd, hm, ho, hw, hmis, hc, hb, -⟩ := S3ReadCrossSat.memReadP_byteCross_runOK2_sat
  exact ⟨W, sX, u, va, n, acc, c, pair, hW, ha, hI, hs, hss, hh, hd, hm, ho, hw, hmis, hc, hb⟩

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memRead_byteCross_runOK2NT`: the witness of `memRead_byteCross_runOK2_sat` (faulting walk; burn-5's out-of-range-VA state), without its tags premise. -/
private theorem memRead_byteCross_runOK2NT_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (∀ i < n, InScope u (va + BitVec.ofNat 64 i) acc c) ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      DataLoadAcc acc ∧ MemPremises u ∧ (acc.acqsc || acc.acqpc || acc.relsc) = false ∧
      (n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
      IsAligned__1 va (n : Int) = false ∧
      ¬ inQuantity16 va n ∧
      (∀ i < n, ∀ aligned (t : State), t.regs = u.regs → CrossingReadMemory u c acc va n t.mem →
        ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
            ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update}) := by
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, hss, hh, hd, hm, ho, hw, hmis, hc, hb, -⟩ := S3ReadCrossSat.memRead_byteCross_runOK2_sat
  exact ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, hss, hh, hd, hm, ho, hw, hmis, hc, hb⟩

/-- The S witnesses are genuine instances. -/
example : True := by
  obtain ⟨W, sX, u, va, acc, c, _, hyps, -⟩ := simdHalvesReadHypsNT_okSat
  have _ := simdHalvesReadObligationNT W sX u va acc c hyps
  have _ := simdHalvesReadPObligationNT W sX u va acc c false hyps
  obtain ⟨W, sX, u, va, acc, c, _, hyps, -⟩ := simdHalvesReadHypsOrderedNT_okSat
  have _ := simdHalvesReadObligationNT W sX u va acc c hyps
  trivial

end


end IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
