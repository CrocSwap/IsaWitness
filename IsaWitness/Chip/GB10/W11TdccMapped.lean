/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GcsEnRes0
public import IsaWitness.Chip.GB10.El3TrapRes0
public import IsaWitness.Std.Cycle.Defs
public import IsaWitness.Std.Arch.Fetch.FetchStmt
public import IsaWitness.Std.Arch.Memory.Defs.StoreStmt
public import IsaWitness.Chip.GB10.OffWitness
public import IsaWitness.Std.Cycle.NonInventory
public import IsaWitness.Std.Cycle.Proof.S3Parts
public import IsaWitness.Chip.GB10.CycleL2Cfg
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S7Complete
import IsaWitness.Std.Arch.Translate.ArchFactsProof.Basic
import IsaWitness.Std.Forms.AddSubImm.Bundle
import IsaWitness.Std.Cycle.RangeMem
import IsaWitness.Std.Cycle.ChainWalk
import IsaWitness.Std.Cycle.DataMemory
public import IsaWitness.Chip.GB10.W11TdccRegs
public import IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Chip.GB10.W11TdccRegs

/-! # DISPRES W11 (decision 334), part 2: the mapped GB10 state over `vheWitnessT` (generated from `CycleL2Sat`'s
`Mapped` section). New file only. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Chip IsaWitness.Chip.GB10

namespace IsaWitness.Chip.GB10.W11TdccL2Sat
set_option autoImplicit false
set_option maxRecDepth 20000

namespace Mapped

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
/-- Page descriptor: access flag set, AP[2:1] = 11 (EL0 read-only, executable), inner shareable, AttrIndx 0. -/
private def page (n : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (n ||| 3 ||| (3 <<< 6) ||| (3 <<< 8) ||| (1 <<< 10))
/-- Four-level tables from physical 0 map VA 0 to the code page 0x20000, whose first word is `ADD X0, X0, #0`. -/
private def codeWord : Bool → BitVec 64
  | false => 0x91000000#64  -- ADD X0, X0, #0 (classified)
  | true => 0x02000000#64   -- unallocated (unclassified, outside every non-inventory root)

private def descs (u : Bool) : List (Nat × BitVec 64) :=
  [(0, tbl 0x1000), (0x1000, tbl 0x2000), (0x2000, tbl 0x3000), (0x3000, page 0x20000), (0x20000, codeWord u)]

private noncomputable def st (u : Bool) : State := { vheWitnessT with mem := memOfList (descs u) }

private theorem get?_st {u : Bool} (x : Nat) : (st u).mem.get? x = lookupList (descs u) x := get?_memOfList _ x

private theorem memOf_st {u : Bool} : memOf (st u) = fun a => (lookupList (descs u) a).getD 0 := by
  funext a
  show (st u).mem.getD a 0 = _
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, get?_st]

private theorem pc0 {u : Bool} : (st u).regs._PC = 0#64 := rfl
/-- Every alternative fetches from the code page, with no hardware update. -/
private def goodAlt (alt : Translate.Alt) : Bool :=
  alt.update.isNone && match alt.outcome with
    | .ok pa _ _ _ => pa == 0x20000
    | _ => false

private def readsOk (u : Bool) (rs : List Nat) : Bool :=
  rs.all fun a => (List.range 8).all fun i =>
    (lookupList (descs u) (a + i)).isSome && (a + i) >>> 16 != GIC_BASE.toNat && (a + i) >>> 16 != UART_BASE.toNat

private def isSomeNS : Option SecurityState → Bool
  | some .SS_NonSecure => true
  | _ => false

private theorem eq_of_isSomeNS {o : Option SecurityState} (h : isSomeNS o = true) :
    o = some .SS_NonSecure := by
  rcases o with _ | ss
  · cases h
  · cases ss <;> first | rfl | cases h

private def isIFetch : AccessType → Bool
  | .AccessType_IFETCH => true
  | _ => false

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

private def accTypes : List AccessType :=
  [.AccessType_IFETCH, .AccessType_GPR, .AccessType_ASIMD, .AccessType_SVE, .AccessType_SME, .AccessType_IC,
   .AccessType_DC, .AccessType_DCZero, .AccessType_AT, .AccessType_NV2, .AccessType_SPE, .AccessType_GCS,
   .AccessType_GPTW, .AccessType_TTW]

private theorem mem_accTypes (k : AccessType) : k ∈ accTypes := by cases k <;> simp [accTypes]

private theorem isSome_of_any {α : Type} {p : α → Bool} : ∀ {o : Option α}, o.any p = true → o.isSome = true
  | some _, _ => rfl
  | none, h => by cases h

/-- Every concrete fact about the state, as one proposition of its selected configuration and fetch descriptor. -/
private abbrev Conj (u : Bool) (cc : Translate.Cfg) (aa : AccessDescriptor) : Prop :=
  ((translate cc (fun a => (lookupList (descs u) a).getD 0) (accessOf aa true) 0#64).alts.all goodAlt = true) ∧
  ((translate cc (fun a => (lookupList (descs u) a).getD 0) (accessOf aa true) 0#64).alts ≠ []) ∧
  (readsOk u (translate cc (fun a => (lookupList (descs u) a).getD 0) (accessOf aa true) 0#64).reads = true) ∧
  ((translate cc (fun a => (lookupList (descs u) a).getD 0) (accessOf aa true) 0#64).residuals = []) ∧
  (isIFetch aa.acctype = true) ∧
  (runVal (AlignmentEnforced ()) (st u) = some false) ∧
  (runVal (AArch64_S1Enabled cc.regime aa.acctype) (st u) = some true) ∧
  (isSomeNS (some aa.ss) = true) ∧
  (isSomeNS (runVal (CurrentSecurityState ()) (st u)) = true) ∧
  (runVal (AArch64_GenerateDebugExceptions ()) (st u) = some true ∨ runVal (AArch64_GenerateDebugExceptions ()) (st u) = some false) ∧
  (runVal (HaltOnBreakpointOrWatchpoint ()) (st u) = some false) ∧
  (_get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get (st u).regs) = 0#1) ∧
  (aa.el = EL0) ∧
  (aa.transactional = false ∧ aa.nonfault = false ∧ aa.firstfault = false ∧ aa.ls64 = false ∧ aa.tagaccess = false ∧ aa.a32lsmd = false) ∧
  (featureAt (st u).regs .FEAT_AA64EL0 = true) ∧
  (featureAt (st u).regs .FEAT_AA32EL1 = false ∧ featureAt (st u).regs .FEAT_AA32EL2 = false ∧ featureAt (st u).regs .FEAT_AA32EL3 = false) ∧
  (Register.SPESampleInFlight.get (st u).regs = false) ∧
  (featureAt (st u).regs .FEAT_LSE2 = true) ∧
  (featureAt (st u).regs .FEAT_MTE2 = false) ∧
  ((cfgAt (st u) 0#64).any (chainOk (fun a => (lookupList (descs u) a).getD 0)) = true) ∧
  ((cfgAt (st u) 0xFFFF000000000000#64).any (chainOk (fun a => (lookupList (descs u) a).getD 0)) = true) ∧
  (accTypes.all (fun k => decide (runVal (BigEndian k) (st u) = some false)) = true)

/-- The checker: the state's configuration and descriptor exist and satisfy `Conj`. -/
private noncomputable def chk (u : Bool) : Option Translate.Cfg → Option AccessDescriptor → Bool
  | some cc, some aa => decide (Conj u cc aa)
  | _, _ => false

-- The one kernel evaluation per state: the kernel shares every subterm evaluation inside one declaration.
set_option maxHeartbeats 4000000 in
private theorem chk_ok {u : Bool} : chk u (cfgAt (st u) 0#64) (ifetchAcc (st u)) = true := by
  cases u <;> decide +kernel

private theorem cfgacc {u : Bool} : (cfgAt (st u) 0#64).isSome = true ∧ (ifetchAcc (st u)).isSome = true := by
  have h := chk_ok (u := u)
  revert h
  generalize cfgAt (st u) 0#64 = oc
  generalize ifetchAcc (st u) = oa
  cases oc <;> cases oa <;> intro h <;> first | exact ⟨rfl, rfl⟩ | cases h

private theorem cfg_isSome {u : Bool} : (cfgAt (st u) 0#64).isSome = true := cfgacc.1
private theorem acc_isSome {u : Bool} : (ifetchAcc (st u)).isSome = true := cfgacc.2
private noncomputable def wCfg (u : Bool) : Translate.Cfg := (cfgAt (st u) 0#64).get cfg_isSome
private noncomputable def wAcc (u : Bool) : AccessDescriptor := (ifetchAcc (st u)).get acc_isSome
private theorem cfg_eq {u : Bool} : cfgAt (st u) 0#64 = some (wCfg u) := (Option.some_get _).symm
private theorem acc_eq {u : Bool} : ifetchAcc (st u) = some (wAcc u) := (Option.some_get _).symm

private theorem facts {u : Bool} : Conj u (wCfg u) (wAcc u) := by
  have h := chk_ok (u := u)
  rw [cfg_eq, acc_eq] at h
  exact of_decide_eq_true h

private theorem allGood0 {u : Bool} : (translate (wCfg u) (fun a => (lookupList (descs u) a).getD 0) (accessOf (wAcc u) true) 0#64).alts.all goodAlt = true := (facts (u := u)).1
private theorem altsNe0 {u : Bool} : (translate (wCfg u) (fun a => (lookupList (descs u) a).getD 0) (accessOf (wAcc u) true) 0#64).alts ≠ [] := (facts (u := u)).2.1
private theorem readsGood0 {u : Bool} : readsOk u (translate (wCfg u) (fun a => (lookupList (descs u) a).getD 0) (accessOf (wAcc u) true) 0#64).reads = true := (facts (u := u)).2.2.1
private theorem residuals0 {u : Bool} : (translate (wCfg u) (fun a => (lookupList (descs u) a).getD 0) (accessOf (wAcc u) true) 0#64).residuals = [] := (facts (u := u)).2.2.2.1
private theorem accIF0 {u : Bool} : isIFetch (wAcc u).acctype = true := (facts (u := u)).2.2.2.2.1
private theorem noAlign {u : Bool} : runVal (AlignmentEnforced ()) (st u) = some false := (facts (u := u)).2.2.2.2.2.1
private theorem s1on {u : Bool} : runVal (AArch64_S1Enabled (wCfg u).regime (wAcc u).acctype) (st u) = some true := (facts (u := u)).2.2.2.2.2.2.1
private theorem accNS0 {u : Bool} : isSomeNS (some (wAcc u).ss) = true := (facts (u := u)).2.2.2.2.2.2.2.1
private theorem curSS0 {u : Bool} : isSomeNS (runVal (CurrentSecurityState ()) (st u)) = true := (facts (u := u)).2.2.2.2.2.2.2.2.1
private theorem genDbg {u : Bool} : runVal (AArch64_GenerateDebugExceptions ()) (st u) = some true ∨ runVal (AArch64_GenerateDebugExceptions ()) (st u) = some false := (facts (u := u)).2.2.2.2.2.2.2.2.2.1
private theorem noHaltBW {u : Bool} : runVal (HaltOnBreakpointOrWatchpoint ()) (st u) = some false := (facts (u := u)).2.2.2.2.2.2.2.2.2.2.1
private theorem mde0 {u : Bool} : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get (st u).regs) = 0#1 := (facts (u := u)).2.2.2.2.2.2.2.2.2.2.2.1
private theorem el0F {u : Bool} : (wAcc u).el = EL0 := (facts (u := u)).2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem plain0 {u : Bool} : (wAcc u).transactional = false ∧ (wAcc u).nonfault = false ∧ (wAcc u).firstfault = false ∧ (wAcc u).ls64 = false ∧ (wAcc u).tagaccess = false ∧ (wAcc u).a32lsmd = false := (facts (u := u)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem aa64F {u : Bool} : featureAt (st u).regs .FEAT_AA64EL0 = true := (facts (u := u)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem noA32F {u : Bool} : featureAt (st u).regs .FEAT_AA32EL1 = false ∧ featureAt (st u).regs .FEAT_AA32EL2 = false ∧ featureAt (st u).regs .FEAT_AA32EL3 = false := (facts (u := u)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem noSPEF {u : Bool} : Register.SPESampleInFlight.get (st u).regs = false := (facts (u := u)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem lse2F {u : Bool} : featureAt (st u).regs .FEAT_LSE2 = true := (facts (u := u)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem noMTE2F {u : Bool} : featureAt (st u).regs .FEAT_MTE2 = false := (facts (u := u)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem chainOk_lo {u : Bool} : (cfgAt (st u) 0#64).any (chainOk (fun a => (lookupList (descs u) a).getD 0)) = true := (facts (u := u)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem chainOk_hi {u : Bool} : (cfgAt (st u) 0xFFFF000000000000#64).any (chainOk (fun a => (lookupList (descs u) a).getD 0)) = true := (facts (u := u)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem little0 {u : Bool} : accTypes.all (fun k => decide (runVal (BigEndian k) (st u) = some false)) = true := (facts (u := u)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2


private theorem allGood {u : Bool} :
    (translate (wCfg u) (fun a => (lookupList (descs u) a).getD 0) (accessOf (wAcc u) true) 0#64).alts.all goodAlt = true :=
  allGood0

private theorem altsNe {u : Bool} :
    (translate (wCfg u) (fun a => (lookupList (descs u) a).getD 0) (accessOf (wAcc u) true) 0#64).alts ≠ [] :=
  altsNe0


private theorem readsGood {u : Bool} :
    readsOk u (translate (wCfg u) (fun a => (lookupList (descs u) a).getD 0) (accessOf (wAcc u) true) 0#64).reads = true :=
  readsGood0

private theorem good {u : Bool} {alt : Translate.Alt}
    (halt : alt ∈ (translate (wCfg u) (memOf (st u)) (accessOf (wAcc u) true) 0#64).alts) :
    alt.update = none ∧ ∃ a g p, alt.outcome = .ok 0x20000 a g p := by
  rw [memOf_st] at halt
  have h := List.all_eq_true.mp allGood alt halt
  unfold goodAlt at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hu, ho⟩ := h
  refine ⟨Option.isNone_iff_eq_none.mp hu, ?_⟩
  revert ho
  cases alt.outcome with
  | ok pa a g p => intro ho; simp only [beq_iff_eq] at ho; subst ho; exact ⟨a, g, p, rfl⟩
  | fault k l => intro ho; cases ho

private def wordAt : Bool → BitVec 32
  | false => 0x91000000#32
  | true => 0x02000000#32

private theorem readWord {u : Bool} : Cycle.readWordLE (st u).mem 0x20000 = wordAt u := by
  simp only [Cycle.readWordLE, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, get?_st]
  cases u <;> decide +kernel

private def isAdd : Form → Bool
  | .«add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate» => true
  | _ => false

private theorem classified : (Cycle.classifyForm (wordAt false)).any isAdd = true := by
  decide +kernel

/-- The inventory with only the ADD (immediate) witness. -/
private noncomputable def invAdd : Cycle.InventoryWitnesses := fun f =>
  match f with
  | .«add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate» => some Forms.AddSubImm.Add.witness
  | _ => none

private theorem invAdd_isSome (f : Form) (h : isAdd f = true) : (invAdd f).isSome = true := by
  cases f <;> first | rfl | cases h

private theorem classified_some (f : Form) (h : Cycle.classifyForm (wordAt false) = some f) : (invAdd f).isSome = true := by
  have hc := classified
  rw [h] at hc
  exact invAdd_isSome f hc

private theorem isAdd_eq (f : Form) (h : isAdd f = true) :
    f = .«add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate» := by
  cases f <;> first | rfl | cases h

/-- The fetched word's form has a witness in `fullInventory` (decision 14: the joint sat uses `fullInventory`). -/
private theorem classified_some_full (f : Form) (h : Cycle.classifyForm (wordAt false) = some f) :
    (Cycle.Proof.fullInventory f).isSome = true := by
  have hc := classified
  rw [h] at hc
  rw [isAdd_eq f hc]
  rfl

private theorem classified_ne : Cycle.classifyForm (wordAt false) ≠ none := by
  intro h; have hc := classified; rw [h] at hc; cases hc





private theorem accIFetch {u : Bool} : (wAcc u).acctype = .AccessType_IFETCH := by
  have h : isIFetch (wAcc u).acctype = true := accIF0
  revert h; cases (wAcc u).acctype <;> intro h <;> first | rfl | cases h

private theorem accNS {u : Bool} : (wAcc u).ss = .SS_NonSecure :=
  Option.some.inj (eq_of_isSomeNS (o := some (wAcc u).ss) accNS0)
private theorem curSS {u : Bool} : runVal (CurrentSecurityState ()) (st u) = some (wAcc u).ss := by
  rw [accNS (u := u)]; exact eq_of_isSomeNS curSS0

private theorem descMem {u : Bool} : ∀ a ∈ (translate (wCfg u) (memOf (st u)) (accessOf (wAcc u) true) 0#64).reads, ∀ i < 8,
    ((st u).mem.get? (a + i)).isSome ∧ (a + i) >>> 16 ≠ GIC_BASE.toNat ∧ (a + i) >>> 16 ≠ UART_BASE.toNat := by
  intro a ha i hi
  rw [memOf_st] at ha
  have h := List.all_eq_true.mp readsGood a ha
  have h2 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h2
  obtain ⟨⟨h1, h2⟩, h3⟩ := h2
  exact ⟨by rw [get?_st]; exact h1, h2, h3⟩

private theorem inScope {u : Bool} : InScope (st u) 0#64 (wAcc u) (wCfg u) where
  cfg := cfg_eq
  el0 := el0F
  nonsecure := accNS
  kind := Or.inr (Or.inl accIFetch)
  plain := plain0
  s1on := s1on
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := aa64F
  noA32 := noA32F
  curSS := curSS
  noSPE := noSPEF
  debugQuiet := ⟨by rcases genDbg with h | h; exact ⟨true, h, Or.inr mde0⟩; exact ⟨false, h, Or.inr mde0⟩,
    noHaltBW⟩
  descMem := descMem

private theorem memPremises {u : Bool} : Mem.Store.MemPremises (st u) where
  lse2 := lse2F
  noMTE2 := noMTE2F
  noAlignCheck := noAlign

private theorem codeBytes {u : Bool} : ∀ i < 4, ((st u).mem.get? (0x20000 + i)).isSome := by
  intro i hi
  rw [get?_st]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => cases u <;> decide +kernel

private theorem htr {u : Bool} : Cycle.FetchTranslationOutcome (st u) (st u).regs._PC (wCfg u) (wAcc u) := by
  refine .mapped inScope memPremises ?_
  intro alt halt
  obtain ⟨hu, a, g, p, ho⟩ := good halt
  refine ⟨0x20000, a, g, p, ho, ?_, by decide, ?_⟩
  · intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => decide
  · rw [hu]; exact codeBytes

private theorem wordOf {u : Bool} {alt : Translate.Alt}
    (halt : alt ∈ (translate (wCfg u) (memOf (st u)) (accessOf (wAcc u) true) (st u).regs._PC).alts)
    {pa a g p} (hok : alt.outcome = .ok pa a g p) :
    Cycle.readWordLE (applyUpdate (wCfg u).ee (st u).mem alt.update) pa = wordAt u := by
  obtain ⟨hu, a', g', p', ho⟩ := good halt
  rw [ho] at hok
  cases hok
  rw [hu]; exact readWord

private theorem st_cfg {u : Bool} :
    MatchesChipCensus gb10 (st u).regs ∧ Cycle.KernelMaintainedCfg (st u).regs ∧
    Cycle.ModelTlbDisabled (st u) ∧ Cycle.ModelEmulatorOff (st u) ∧
    (st u).regs.PSTATE.EL = 0#2 ∧ (st u).regs.PSTATE.nRW = 0#1 ∧ Register.SEE.get (st u).regs < 0 := by
  exact ⟨vheWitnessT_matches, ⟨vKmc, Or.inr vEdscr, vheWitnessT_mairReady, vE0pd⟩, vTlb, vEmu, rfl, rfl,
    vSee⟩


private theorem u_none : Cycle.classifyForm (wordAt true) = none := by decide +kernel
private theorem u_noRoot : Cycle.nonInventoryRoots.all (fun x => !x.matches (wordAt true)) = true := by decide +kernel
private theorem u_outside (r : Regs) : Cycle.OutsideInventoryEnabled r (wordAt true) = false := by
  have h := List.all_eq_true.mp u_noRoot
  unfold Cycle.OutsideInventoryEnabled
  rw [List.any_eq_false]
  intro x hx
  have hx2 := h x hx
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hx2
  simp [hx2]


/-! ### Data-memory backing (S3 `hdataBacked`) -/

private theorem applyGet_miss (x : Nat) (p : Nat × BitVec 64) (acc : Option (BitVec 8))
    (h : ¬ (p.1 ≤ x ∧ x < p.1 + 8)) : applyGet false (fun _ => acc) (some (descUpd p)) x = acc := by
  simp only [applyGet, descUpd]
  exact ite_cond_eq_false _ _ (eq_false h)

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
      exact (congrArg Option.isSome (ite_cond_eq_true _ _ (eq_true hp))).trans rfl
    · simp only [applyGet, descUpd]
      exact (congrArg Option.isSome (ite_cond_eq_false _ _ (eq_false hp))).trans ha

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
    unfold baseLookup; rw [if_pos h]; rfl
  · unfold isMMIO
    have hx : x >>> 16 = 0 ∨ x >>> 16 = 2 := by rw [shr16]; omega
    rcases hx with hx | hx <;> rw [hx] <;> decide

/-- The selected configuration of either VA half: the TTBR0 half's (VA 0) or the TTBR1 half's. -/
private theorem cfg_half {u : Bool} (va : BitVec 64) :
    cfgAt (st u) va = cfgAt (st u) 0#64 ∨ cfgAt (st u) va = cfgAt (st u) 0xFFFF000000000000#64 := by
  cases h : va.getLsbD 55
  · exact Or.inl (cfgAt_sameVARange _ _ _ (by rw [h]; decide))
  · exact Or.inr (cfgAt_sameVARange _ _ _ (by rw [h]; decide))




private theorem total_lo {u : Bool} : (cfgAt (st u) 0#64).isSome = true := isSome_of_any chainOk_lo
private theorem total_hi {u : Bool} : (cfgAt (st u) 0xFFFF000000000000#64).isSome = true :=
  isSome_of_any chainOk_hi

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

/-- **The GB10 mapped states meet S3's data-memory backing hypothesis.** -/
theorem dataBacked {u : Bool} : Cycle.DataMemoryBacked (st u) := by
  refine Cycle.dataMemoryBacked_of_chain (st u) tbM tbM 0x20000 ?_ ?_ ?_ (by decide) ?_ ?_ (by decide) ?_ ?_
  · intro va
    rcases cfg_half (u := u) va with h | h <;> rw [h]
    · exact total_lo
    · exact total_hi
  · intro va c hc
    right
    rcases cfg_half (u := u) va with h | h <;> rw [h] at hc
    · have := chainOk_lo (u := u); rw [hc] at this; exact layout_of_ok c this
    · have := chainOk_hi (u := u); rw [hc] at this; exact layout_of_ok c this
  · intro l hl; simp only [tbM]; omega
  · intro l hl i hi; apply backed; simp only [tbM]; omega
  · intro i hi; apply backed; omega
  · intro l hl; simp only [tbM]; omega
  · intro k; exact of_decide_eq_true (List.all_eq_true.mp little0 k (mem_accTypes k))

end Mapped

private theorem vhe_regs_new :
    BttNotReset vheWitnessT.regs ∧ vheWitnessT.regs.PSTATE.IL = 0#1 ∧
    vheWitnessT.regs.PSTATE.SS = 0#1 ∧ featureAt vheWitnessT.regs .FEAT_LS64 = false ∧
    NonSecureCycle vheWitnessT.regs := by
  refine ⟨?_, vIL, vSS, vLs64, ?_⟩
  · unfold BttNotReset
    have hb : (match vheWitnessT.regs.Branchtypetaken with
        | .BranchType_RESET => false | _ => true) = true := vBtt
    intro h; rw [h] at hb; cases hb
  · unfold NonSecureCycle; decide +kernel

private theorem mapped_residuals {u : Bool} :
    (translate (Mapped.wCfg u) (memOf (Mapped.st u)) (accessOf (Mapped.wAcc u) true) (Mapped.st u).regs._PC).residuals
      = [] := by
  rw [Mapped.pc0, Mapped.memOf_st]; exact Mapped.residuals0


end IsaWitness.Chip.GB10.W11TdccL2Sat
