/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Defs
public import IsaWitness.Std.Arch.Fetch.FetchStmt
public import IsaWitness.Std.Arch.Memory.Defs.StoreStmt
public import IsaWitness.Chip.GB10.OffWitness
public import IsaWitness.Std.Cycle.Proof.S3StoreCall
public import IsaWitness.Std.Cycle.Proof.S3WriteStore
import IsaWitness.Std.Arch.Translate.ArchFactsProof.Basic
import IsaWitness.Std.Cycle.RangeMem
import IsaWitness.Std.Cycle.ChainWalk
import IsaWitness.Std.Cycle.DataMemory
import IsaWitness.Std.Arch.Fetch.FetchWord
import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import all IsaWitness.Chip.GB10.S3StoreCallsSat

/-!
# Satisfiability of the successful-store lemmas on a writable GB10 mapped state

`MappedRW` is a copy of launch-1's `CycleL2Sat.Mapped` (the GB10 mapped state: four-level tables at physical
`[0, 0x4000)` mapping VA 0 to the page `0x20000`) whose page descriptor is EL0 read-write (`AP[2:1] = 01`) instead
of read-only, so an EL0 store to VA 0 translates successfully. Its data-memory backing is re-proved the same way
(`dataMemoryBacked_of_chain`): the writable page is not a table page, so `tablesProtected` is exercised by a real
EL0-writable page. Only the data-side facts are copied; the fetch facts are not needed.

On it, an 8-byte (and a 16-byte pair) EL0 GPR store to VA 0 runs to completion (`storeSingle_run`,
`storePair_run`), which witnesses the hypotheses of `execInvW_storePost` and `execInvW_pairPost`. The post state is
the run's, with its tags set to the call state's (neither `StorePost` nor `PairPost` constrains tags; the tags
premise is the placeholder pending the `StorePost` amendment).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Chip.GB10.S3StoreOkSat
set_option autoImplicit false
set_option maxRecDepth 20000

namespace MappedRW

private def applyGet (ee : Bool) (f : Nat → Option (BitVec 8)) : Option LeafUpdate → Nat → Option (BitVec 8)
  | none, x => f x
  | some u, x => if u.addr ≤ x ∧ x < u.addr + 8 then
      some (BitVec.ofNat 8 (u.new.toNat >>> (8 * (if ee then 7 - (x - u.addr) else x - u.addr)))) else f x

private theorem get?_applyUpdate (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8)) (uo : Option LeafUpdate)
    (x : Nat) : (applyUpdate ee m uo).get? x = applyGet ee (fun y => m.get? y) uo x := by
  cases uo with
  | none => rfl
  | some u => rw [ArchFacts.get?_applyUpdate_some, ArchFacts.updByte_eq]; rfl

private def descUpd (p : Nat × BitVec 64) : LeafUpdate := { addr := p.1, old := 0, new := p.2 }

/-- Backing: the four table pages `[0, 0x4000)` and the code page `[0x20000, 0x21000)` hold zeros under the
descriptors (S3 `hdataBacked`: fully backed table and data pages). -/
private noncomputable def baseMem : Std.ExtHashMap Nat (BitVec 8) :=
  Cycle.fillRange 0x20000 4096 0#8 (Cycle.fillRange 0 0x4000 0#8 ∅)

private def baseLookup (x : Nat) : Option (BitVec 8) :=
  if (x < 0x4000) ∨ (0x20000 ≤ x ∧ x < 0x21000) then some 0#8 else none

private theorem get?_baseMem (x : Nat) : baseMem.get? x = baseLookup x := by
  unfold baseMem baseLookup
  rw [Cycle.fillRange_get?, Cycle.fillRange_get?]
  have he : (∅ : Std.ExtHashMap Nat (BitVec 8)).get? x = none := Std.ExtHashMap.getElem?_empty
  rw [he]
  repeat' split
  all_goals first | rfl | (exfalso; omega)

private noncomputable def memOfList (ds : List (Nat × BitVec 64)) : Std.ExtHashMap Nat (BitVec 8) :=
  ds.foldl (fun m p => applyUpdate false m (some (descUpd p))) baseMem

private def lookupList (ds : List (Nat × BitVec 64)) (x : Nat) : Option (BitVec 8) :=
  ds.foldl (fun acc p => applyGet false (fun _ => acc) (some (descUpd p)) x) (baseLookup x)

private theorem get?_foldl (ds : List (Nat × BitVec 64)) (x : Nat) :
    ∀ (m : Std.ExtHashMap Nat (BitVec 8)) (acc : Option (BitVec 8)), m.get? x = acc →
      (ds.foldl (fun m p => applyUpdate false m (some (descUpd p))) m).get? x =
        ds.foldl (fun acc p => applyGet false (fun _ => acc) (some (descUpd p)) x) acc := by
  induction ds with
  | nil => intro m acc h; exact h
  | cons p ds ih =>
    intro m acc h
    apply ih
    rw [get?_applyUpdate]
    simp only [applyGet, h]

private theorem get?_memOfList (ds : List (Nat × BitVec 64)) (x : Nat) : (memOfList ds).get? x = lookupList ds x :=
  get?_foldl ds x baseMem (baseLookup x) (get?_baseMem x)

/-- Table descriptor. -/
private def tbl (n : Nat) : BitVec 64 := BitVec.ofNat 64 (n ||| 3)
/-- Page descriptor: access flag set, AP[2:1] = 01 (EL0 read-write), inner shareable, AttrIndx 0. -/
private def page (n : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (n ||| 3 ||| (1 <<< 6) ||| (3 <<< 8) ||| (1 <<< 10))
/-- Four-level tables from physical 0 map VA 0 to the code page 0x20000, whose first word is `ADD X0, X0, #0`. -/
private def codeWord : Bool → BitVec 64
  | false => 0x91000000#64  -- ADD X0, X0, #0 (classified)
  | true => 0x02000000#64   -- unallocated (unclassified, outside every non-inventory root)

private def descs (u : Bool) : List (Nat × BitVec 64) :=
  [(0, tbl 0x1000), (0x1000, tbl 0x2000), (0x2000, tbl 0x3000), (0x3000, page 0x20000), (0x20000, codeWord u)]

private noncomputable def st (u : Bool) : State := { vheWitness (-1) with mem := memOfList (descs u) }

private theorem get?_st {u : Bool} (x : Nat) : (st u).mem.get? x = lookupList (descs u) x := get?_memOfList _ x

private theorem memOf_st {u : Bool} : memOf (st u) = fun a => (lookupList (descs u) a).getD 0 := by
  funext a
  show (st u).mem.getD a 0 = _
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, get?_st]

private theorem pc0 {u : Bool} : (st u).regs._PC = 0#64 := rfl
private def isSomeNS : Option SecurityState → Bool
  | some .SS_NonSecure => true
  | _ => false

private theorem eq_of_isSomeNS {o : Option SecurityState} (h : isSomeNS o = true) :
    o = some .SS_NonSecure := by
  rcases o with _ | ss
  · cases h
  · cases ss <;> first | rfl | cases h

private def accTypes : List AccessType :=
  [.AccessType_IFETCH, .AccessType_GPR, .AccessType_ASIMD, .AccessType_SVE, .AccessType_SME, .AccessType_IC,
   .AccessType_DC, .AccessType_DCZero, .AccessType_AT, .AccessType_NV2, .AccessType_SPE, .AccessType_GCS,
   .AccessType_GPTW, .AccessType_TTW]

private theorem mem_accTypes (k : AccessType) : k ∈ accTypes := by cases k <;> simp [accTypes]

private theorem isSome_of_any {α : Type} {p : α → Bool} : ∀ {o : Option α}, o.any p = true → o.isSome = true
  | some _, _ => rfl
  | none, h => by cases h

/-! ### Data-memory backing (S3 `hdataBacked`) -/

private theorem applyGet_miss (x : Nat) (p : Nat × BitVec 64) (acc : Option (BitVec 8))
    (h : ¬ (p.1 ≤ x ∧ x < p.1 + 8)) : applyGet false (fun _ => acc) (some (descUpd p)) x = acc := by
  simp only [applyGet, descUpd]
  exact ite_eq_right_of_eq_false _ _ (eq_false h)

private theorem lookupList_miss (ds : List (Nat × BitVec 64)) (x : Nat)
    (h : ∀ p ∈ ds, ¬ (p.1 ≤ x ∧ x < p.1 + 8)) : lookupList ds x = baseLookup x := by
  unfold lookupList
  suffices ∀ acc, ds.foldl (fun acc p => applyGet false (fun _ => acc) (some (descUpd p)) x) acc = acc from this _
  induction ds with
  | nil => intro acc; rfl
  | cons p ds ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [applyGet_miss x p acc (h p (List.mem_cons_self ..))]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) acc

private theorem lookupList_isSome (ds : List (Nat × BitVec 64)) (x : Nat) (h : (baseLookup x).isSome = true) :
    (lookupList ds x).isSome = true := by
  unfold lookupList
  suffices ∀ acc, acc.isSome = true →
      (ds.foldl (fun acc p => applyGet false (fun _ => acc) (some (descUpd p)) x) acc).isSome = true from this _ h
  induction ds with
  | nil => intro acc ha; exact ha
  | cons p ds ih =>
    intro acc ha
    simp only [List.foldl_cons]
    apply ih
    by_cases hp : p.1 ≤ x ∧ x < p.1 + 8
    · simp only [applyGet, descUpd]
      exact (congrArg Option.isSome (ite_eq_left_of_eq_true _ _ (eq_true hp))).trans rfl
    · simp only [applyGet, descUpd]
      exact (congrArg Option.isSome (ite_eq_right_of_eq_false _ _ (eq_false hp))).trans ha

private theorem readDesc_zero (m : PhysMem) (ee : Bool) (a : Nat) (h : ∀ i < 8, m (a + i) = 0#8) :
    readDesc m ee a = 0#64 := by
  have h0 : m a = 0#8 := by simpa using h 0 (by decide)
  unfold readDesc
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Nat.add_zero, h0, h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]
  cases ee <;> rfl

private def tbM (l : Nat) : Nat := l * 0x1000

private theorem shr16 (x : Nat) : x >>> 16 = x / 65536 := by
  rw [Nat.shiftRight_eq_div_pow]

private theorem backed {u : Bool} (x : Nat) (h : x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000)) :
    Cycle.BackedRam (st u) x := by
  refine ⟨?_, ?_⟩
  · rw [get?_st]; apply lookupList_isSome
    unfold baseLookup; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; rfl
  · unfold isMMIO
    have hx : x >>> 16 = 0 ∨ x >>> 16 = 2 := by rw [shr16]; omega
    rcases hx with hx | hx <;> rw [hx] <;> decide

/-- The selected configuration of either VA half: the TTBR0 half's (VA 0) or the TTBR1 half's. -/
private theorem cfg_half {u : Bool} (va : BitVec 64) :
    cfgAt (st u) va = cfgAt (st u) 0#64 ∨ cfgAt (st u) va = cfgAt (st u) 0xFFFF000000000000#64 := by
  cases h : va.getLsbD 55
  · exact Or.inl (cfgAt_sameVARange _ _ _ (by rw [h]; decide))
  · exact Or.inr (cfgAt_sameVARange _ _ _ (by rw [h]; decide))

/-- Concrete checks of one selected configuration against the chain layout. -/
private def chainOk (m : PhysMem) (c : Translate.Cfg) : Bool :=
  (match c.tgx with | .TGx_4KB => true | _ => false) && c.iaBits == 48 && c.tableBase0 == 0 &&
  (readDesc m c.ee 0).toNat.testBit 0 && (readDesc m c.ee 0).toNat.testBit 1 &&
    c.nextTable (readDesc m c.ee 0).toNat == 0x1000 &&
  (readDesc m c.ee 0x1000).toNat.testBit 0 && (readDesc m c.ee 0x1000).toNat.testBit 1 &&
    c.nextTable (readDesc m c.ee 0x1000).toNat == 0x2000 &&
  (readDesc m c.ee 0x2000).toNat.testBit 0 && (readDesc m c.ee 0x2000).toNat.testBit 1 &&
    c.nextTable (readDesc m c.ee 0x2000).toNat == 0x3000 &&
  c.leafBase 3 (readDesc m c.ee 0x3000).toNat == 0x20000 && !(readDesc m c.ee 0x3000).toNat.testBit 52

private theorem layout_of_ok {u : Bool} (c : Translate.Cfg)
    (hc : chainOk (fun a => (lookupList (descs u) a).getD 0) c = true) :
    Cycle.ChainLayout c (memOf (st u)) tbM tbM 0x20000 := by
  rw [memOf_st]
  simp only [chainOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc] at hc
  obtain ⟨g, ia, b0, t00, t01, n0, t10, t11, n1, t20, t21, n2, lf, nc⟩ := hc
  refine Cycle.chainLayout_iff.2 ⟨?_, ia, (by rw [b0]; rfl), ?_, ?_, ?_, ?_, ⟨lf, nc⟩, (by decide)⟩
  · revert g; cases c.tgx <;> intro g <;> first | rfl | cases g
  · intro l hl; simp only [tbM]; omega
  · intro l hl; simp only [tbM]; omega
  · intro l hl a h1 h2 h3 hne
    have hz : readDesc (fun a => (lookupList (descs u) a).getD 0) c.ee a = 0#64 := by
      apply readDesc_zero
      intro i hi
      have hmiss : ∀ p ∈ descs u, ¬ (p.1 ≤ a + i ∧ a + i < p.1 + 8) := by
        intro p hp
        cases u <;> simp only [descs, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [tbM] at h1 h2 hne <;> omega
      rw [lookupList_miss _ _ hmiss]
      unfold baseLookup; split <;> rfl
    rw [hz]; decide
  · intro l hl
    have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨t00, t01, n0⟩
    · exact ⟨t10, t11, n1⟩
    · exact ⟨t20, t21, n2⟩
end MappedRW

/-! ## The store -/

private noncomputable abbrev s1 : State := MappedRW.st false

private theorem s1_inv : ExecInvW [] s1 s1 := S3StoreCallsSat.inv_of_regs rfl

/-- An EL0 GPR data store descriptor from a fetch descriptor. -/
private def daccOf (a : AccessDescriptor) : AccessDescriptor :=
  { a with acctype := .AccessType_GPR, read := false, write := true }

private def readsOk (rs : List Nat) : Bool :=
  rs.all fun a => (List.range 8).all fun i =>
    (MappedRW.lookupList (MappedRW.descs false) (a + i)).isSome && (a + i) >>> 16 != GIC_BASE.toNat &&
      (a + i) >>> 16 != UART_BASE.toNat

/-- Every alternative of the store's walk is ok, at the page `0x20000`. -/
private def okAt (alt : Translate.Alt) : Bool :=
  match alt.outcome with
  | .ok pa _ _ _ => pa == 0x20000
  | _ => false


/-- Every concrete fact about the state, as one proposition of its selected configuration and fetch descriptor. -/
private abbrev Conj (cc : Translate.Cfg) (aa : AccessDescriptor) : Prop :=
  (runVal (AlignmentEnforced ()) (MappedRW.st false) = some false) ∧
  (MappedRW.isSomeNS (some aa.ss) = true) ∧
  (MappedRW.isSomeNS (runVal (CurrentSecurityState ()) (MappedRW.st false)) = true) ∧
  (runVal (AArch64_GenerateDebugExceptions ()) (MappedRW.st false) = some true ∨ runVal (AArch64_GenerateDebugExceptions ()) (MappedRW.st false) = some false) ∧
  (runVal (HaltOnBreakpointOrWatchpoint ()) (MappedRW.st false) = some false) ∧
  (_get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get (MappedRW.st false).regs) = 0#1) ∧
  (featureAt (MappedRW.st false).regs .FEAT_LSE2 = true) ∧
  (featureAt (MappedRW.st false).regs .FEAT_MTE2 = false) ∧
  ((cfgAt (MappedRW.st false) 0#64).any (MappedRW.chainOk (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0)) = true) ∧
  ((cfgAt (MappedRW.st false) 0xFFFF000000000000#64).any (MappedRW.chainOk (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0)) = true) ∧
  (MappedRW.accTypes.all (fun k => decide (runVal (BigEndian k) (MappedRW.st false) = some false)) = true) ∧
  ((daccOf aa).el = EL0) ∧
  ((daccOf aa).transactional = false ∧ (daccOf aa).nonfault = false ∧ (daccOf aa).firstfault = false ∧ (daccOf aa).ls64 = false ∧ (daccOf aa).tagaccess = false ∧ (daccOf aa).a32lsmd = false) ∧
  (runVal (AArch64_S1Enabled cc.regime (daccOf aa).acctype) (MappedRW.st false) = some true) ∧
  (featureAt (MappedRW.st false).regs .FEAT_AA64EL0 = true) ∧
  (featureAt (MappedRW.st false).regs .FEAT_AA32EL1 = false ∧ featureAt (MappedRW.st false).regs .FEAT_AA32EL2 = false ∧ featureAt (MappedRW.st false).regs .FEAT_AA32EL3 = false) ∧
  (Register.SPESampleInFlight.get (MappedRW.st false).regs = false) ∧
  ((daccOf aa).exclusive = false ∧ (daccOf aa).atomicop = false ∧ (daccOf aa).acqsc = false ∧ (daccOf aa).acqpc = false ∧ (daccOf aa).relsc = false ∧ (daccOf aa).rcw = false) ∧
  (readsOk (translate cc (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf (daccOf aa) true) 0#64).reads = true) ∧
  ((translate cc (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf (daccOf aa) true) 0#64).alts.all okAt = true) ∧
  ((translate cc (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf (daccOf aa) false) 0#64).alts.all okAt = true)

/-- The checker: the state's configuration and descriptor exist and satisfy `Conj`. -/
private noncomputable def chk : Option Translate.Cfg → Option AccessDescriptor → Bool
  | some c, some a => decide (Conj c a)
  | _, _ => false

-- The one kernel evaluation of the state: the kernel shares every subterm evaluation inside one declaration.
set_option maxHeartbeats 4000000 in
private theorem chk_ok : chk (cfgAt (MappedRW.st false) 0#64) (ifetchAcc (MappedRW.st false)) = true := by
  decide +kernel

private theorem MappedRW.cfgacc : (cfgAt (MappedRW.st false) 0#64).isSome = true ∧ (ifetchAcc (MappedRW.st false)).isSome = true := by
  have h := chk_ok
  revert h
  generalize cfgAt (MappedRW.st false) 0#64 = oc
  generalize ifetchAcc (MappedRW.st false) = oa
  cases oc <;> cases oa <;> intro h <;> first | exact ⟨rfl, rfl⟩ | cases h
private noncomputable def MappedRW.wCfg : Translate.Cfg := (cfgAt (MappedRW.st false) 0#64).get MappedRW.cfgacc.1
private noncomputable def MappedRW.wAcc : AccessDescriptor := (ifetchAcc (MappedRW.st false)).get MappedRW.cfgacc.2
private theorem MappedRW.cfg_eq : cfgAt (MappedRW.st false) 0#64 = some MappedRW.wCfg := (Option.some_get _).symm
private theorem MappedRW.acc_eq : ifetchAcc (MappedRW.st false) = some MappedRW.wAcc := (Option.some_get _).symm

/-- An EL0 GPR data store descriptor, from the state's fetch descriptor. -/
private noncomputable def dacc : AccessDescriptor := daccOf MappedRW.wAcc

private theorem facts : Conj MappedRW.wCfg MappedRW.wAcc := by
  have h := chk_ok
  rw [MappedRW.cfg_eq, MappedRW.acc_eq] at h
  exact of_decide_eq_true h

private theorem MappedRW.noAlign : runVal (AlignmentEnforced ()) (MappedRW.st false) = some false := facts.1
private theorem MappedRW.accNS0 : MappedRW.isSomeNS (some MappedRW.wAcc.ss) = true := facts.2.1
private theorem MappedRW.curSS0 : MappedRW.isSomeNS (runVal (CurrentSecurityState ()) (MappedRW.st false)) = true := facts.2.2.1
private theorem MappedRW.genDbg : runVal (AArch64_GenerateDebugExceptions ()) (MappedRW.st false) = some true ∨ runVal (AArch64_GenerateDebugExceptions ()) (MappedRW.st false) = some false := facts.2.2.2.1
private theorem MappedRW.noHaltBW : runVal (HaltOnBreakpointOrWatchpoint ()) (MappedRW.st false) = some false := facts.2.2.2.2.1
private theorem MappedRW.mde0 : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get (MappedRW.st false).regs) = 0#1 := facts.2.2.2.2.2.1
private theorem MappedRW.lse2 : featureAt (MappedRW.st false).regs .FEAT_LSE2 = true := facts.2.2.2.2.2.2.1
private theorem MappedRW.noMTE2 : featureAt (MappedRW.st false).regs .FEAT_MTE2 = false := facts.2.2.2.2.2.2.2.1
private theorem MappedRW.chainOk_lo : (cfgAt (MappedRW.st false) 0#64).any (MappedRW.chainOk (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0)) = true := facts.2.2.2.2.2.2.2.2.1
private theorem MappedRW.chainOk_hi : (cfgAt (MappedRW.st false) 0xFFFF000000000000#64).any (MappedRW.chainOk (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0)) = true := facts.2.2.2.2.2.2.2.2.2.1
private theorem MappedRW.little0 : MappedRW.accTypes.all (fun k => decide (runVal (BigEndian k) (MappedRW.st false) = some false)) = true := facts.2.2.2.2.2.2.2.2.2.2.1
private theorem d_el0 : dacc.el = EL0 := facts.2.2.2.2.2.2.2.2.2.2.2.1
private theorem d_plain : dacc.transactional = false ∧ dacc.nonfault = false ∧ dacc.firstfault = false ∧ dacc.ls64 = false ∧ dacc.tagaccess = false ∧ dacc.a32lsmd = false := facts.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem d_s1on : runVal (AArch64_S1Enabled MappedRW.wCfg.regime dacc.acctype) (MappedRW.st false) = some true := facts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem d_aa64el0 : featureAt (MappedRW.st false).regs .FEAT_AA64EL0 = true := facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem d_noA32 : featureAt (MappedRW.st false).regs .FEAT_AA32EL1 = false ∧ featureAt (MappedRW.st false).regs .FEAT_AA32EL2 = false ∧ featureAt (MappedRW.st false).regs .FEAT_AA32EL3 = false := facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem d_noSPE : Register.SPESampleInFlight.get (MappedRW.st false).regs = false := facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem d_splain : dacc.exclusive = false ∧ dacc.atomicop = false ∧ dacc.acqsc = false ∧ dacc.acqpc = false ∧ dacc.relsc = false ∧ dacc.rcw = false := facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem readsGood : readsOk (translate MappedRW.wCfg (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf dacc true) 0#64).reads = true := facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem allOkT : (translate MappedRW.wCfg (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf dacc true) 0#64).alts.all okAt = true := facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem allOkF : (translate MappedRW.wCfg (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf dacc false) 0#64).alts.all okAt = true := facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private noncomputable abbrev c1 : Translate.Cfg := MappedRW.wCfg

namespace MappedRW

private theorem accNS : wAcc.ss = .SS_NonSecure :=
  Option.some.inj (eq_of_isSomeNS (o := some wAcc.ss) accNS0)
private theorem curSS : runVal (CurrentSecurityState ()) (st false) = some wAcc.ss := by
  rw [accNS]; exact eq_of_isSomeNS curSS0

private theorem memPremises : Mem.Store.MemPremises (st false) where
  lse2 := lse2
  noMTE2 := noMTE2
  noAlignCheck := noAlign

/-- **The GB10 mapped state meets S3's data-memory backing hypothesis.** -/
theorem dataBacked : Cycle.DataMemoryBacked (st false) := by
  refine Cycle.dataMemoryBacked_of_chain (st false) tbM tbM 0x20000 ?_ ?_ ?_ (by decide) ?_ ?_ (by decide) ?_ ?_
  · intro va
    rcases cfg_half (u := false) va with h | h <;> rw [h]
    · exact isSome_of_any chainOk_lo
    · exact isSome_of_any chainOk_hi
  · intro va c hc
    right
    rcases cfg_half (u := false) va with h | h <;> rw [h] at hc
    · have := chainOk_lo; rw [hc] at this; exact layout_of_ok c this
    · have := chainOk_hi; rw [hc] at this; exact layout_of_ok c this
  · intro l hl; simp only [tbM]; omega
  · intro l hl i hi; apply backed; simp only [tbM]; omega
  · intro i hi; apply backed; omega
  · intro l hl; simp only [tbM]; omega
  · intro k; exact of_decide_eq_true (List.all_eq_true.mp little0 k (mem_accTypes k))

end MappedRW

private theorem scope : InScope s1 0#64 dacc c1 where
  cfg := MappedRW.cfg_eq
  el0 := d_el0
  nonsecure := MappedRW.accNS
  kind := Or.inl rfl
  plain := d_plain
  s1on := d_s1on
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := d_aa64el0
  noA32 := d_noA32
  curSS := MappedRW.curSS
  noSPE := d_noSPE
  debugQuiet := ⟨by
    rcases MappedRW.genDbg with h | h
    · exact ⟨true, h, Or.inr MappedRW.mde0⟩
    · exact ⟨false, h, Or.inr MappedRW.mde0⟩, MappedRW.noHaltBW⟩
  descMem := by
    intro a ha i hi
    rw [MappedRW.memOf_st] at ha
    have h := List.all_eq_true.mp readsGood a ha
    have h2 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h2
    obtain ⟨⟨h1, h2⟩, h3⟩ := h2
    exact ⟨by rw [MappedRW.get?_st]; exact h1, h2, h3⟩

private theorem store : StoreAcc dacc where
  gpr := .inl rfl
  write := rfl
  read := rfl
  plain := d_splain

private theorem allOk (al : Bool) :
    (translate c1 (fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0) (accessOf dacc al) 0#64).alts.all
      okAt = true := by
  cases al
  · exact allOkF
  · exact allOkT

private theorem okAlt {al : Bool} {alt : Translate.Alt} (h : alt ∈ (translate c1 (memOf s1) (accessOf dacc al) 0#64).alts) :
    ∃ a g p, alt.outcome = .ok 0x20000 a g p := by
  rw [MappedRW.memOf_st] at h
  have hk := List.all_eq_true.mp (allOk al) alt h
  unfold okAt at hk
  revert hk
  cases alt.outcome with
  | ok pa a g p => intro hk; simp only [beq_iff_eq] at hk; subst hk; exact ⟨a, g, p, rfl⟩
  | fault k l => intro hk; cases hk

private theorem hall (al : Bool) (n : Nat) (hn : n ≤ 16) :
    ∀ alt ∈ (translate c1 (memOf s1) (accessOf dacc al) 0#64).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
  intro alt h
  obtain ⟨a, g, p, ho⟩ := okAlt h
  refine ⟨0x20000, a, g, p, ho, fun i hi => ?_, by omega⟩
  unfold isMMIO
  have : (0x20000 + i) >>> 16 = 2 := by rw [Nat.shiftRight_eq_div_pow]; omega
  rw [this]; decide

private theorem hpage (al : Bool) (n : Nat) (hn : n ≤ 16) :
    ∀ alt ∈ (translate c1 (memOf s1) (accessOf dacc al) 0#64).alts, ∀ pa attrs nG gp,
      alt.outcome = .ok pa attrs nG gp → ∀ i < n, (pa + i) / 4096 = pa / 4096 := by
  intro alt h pa attrs nG gp hok i hi
  obtain ⟨a, g, p, ho⟩ := okAlt h
  rw [ho] at hok
  cases hok
  omega

public section

/-- **Satisfiability of the hypotheses of `execInvW_storePost`**: an 8-byte EL0 store to VA 0 on the writable
mapped state, run to completion. -/
theorem execInvW_storePost_sat :
    ∃ (W : Footprint) (sX s s' : State) (va : BitVec 64) (c : Translate.Cfg) (acc : Translate.Access) (n : Nat)
      (v : BitVec (8 * n)),
      DataMemoryBacked sX ∧ ExecInvW W sX s ∧ cfgAt s va = some c ∧ acc.fetch = false ∧ acc.write = true ∧
      (∀ alt ∈ (translate c (memOf s) acc va).alts, ∀ pa attrs nG gp,
        alt.outcome = .ok pa attrs nG gp → ∀ i < n, (pa + i) / 4096 = pa / 4096) ∧
      StorePost s (translate c (memOf s) acc va) c.ee n v s' ∧ s'.tags = s.tags := by
  obtain ⟨_, t, _, post⟩ := storeSingle_run (n := 8) true (0 : BitVec (8 * 8)) scope store
    MappedRW.lse2 MappedRW.noMTE2 (by decide) (by unfold inQuantity16; decide +kernel) (hall true 8 (by decide))
  exact ⟨[], s1, s1, { t with tags := s1.tags }, 0#64, c1, accessOf dacc true, 8, _, MappedRW.dataBacked, s1_inv,
    MappedRW.cfg_eq, rfl, rfl, hpage true 8 (by decide), post, rfl⟩

/-- The witness is a genuine instance. -/
example : True := by
  obtain ⟨W, sX, s, s', va, c, acc, n, v, hB, hI, hc, hf, hw, hp, hpost, ht⟩ := execInvW_storePost_sat
  have _ := execInvW_storePost hB hI hc hf hw hp hpost ht
  trivial

/-- **Satisfiability of the hypotheses of `execInvW_pairPost`**: a 16-byte EL0 pair store to VA 0 on the writable
mapped state, run to completion. -/
theorem execInvW_pairPost_sat :
    ∃ (W : Footprint) (sX s s' : State) (va : BitVec 64) (c : Translate.Cfg) (acc : Translate.Access) (n : Nat)
      (v : BitVec (8 * n)),
      DataMemoryBacked sX ∧ ExecInvW W sX s ∧ cfgAt s va = some c ∧ acc.fetch = false ∧ acc.write = true ∧
      (∀ alt ∈ (translate c (memOf s) acc va).alts, ∀ pa attrs nG gp,
        alt.outcome = .ok pa attrs nG gp → ∀ i < n, (pa + i) / 4096 = pa / 4096) ∧
      PairPost s (translate c (memOf s) acc va) c.ee n v s' ∧ s'.tags = s.tags := by
  obtain ⟨_, t, _, post⟩ := storePair_run (n := 16) (0 : BitVec (16 * 8)) scope store
    MappedRW.lse2 MappedRW.noMTE2 (Or.inr rfl) (by unfold inQuantity16; decide +kernel)
    (hall true 16 (by decide))
  exact ⟨[], s1, s1, { t with tags := s1.tags }, 0#64, c1, accessOf dacc true, 16, _, MappedRW.dataBacked, s1_inv,
    MappedRW.cfg_eq, rfl, rfl, hpage true 16 (by decide), post, rfl⟩

/-- The witness is a genuine instance. -/
example : True := by
  obtain ⟨W, sX, s, s', va, c, acc, n, v, hB, hI, hc, hf, hw, hp, hpost, ht⟩ := execInvW_pairPost_sat
  have _ := execInvW_pairPost hB hI hc hf hw hp hpost ht
  trivial

end


end IsaWitness.Chip.GB10.S3StoreOkSat
