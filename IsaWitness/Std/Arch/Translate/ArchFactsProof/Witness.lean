/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Translate.ArchFactsProof.Basic
public import IsaWitness.Std.Model.UserView.LocAlg

/-!
# C2 / C3 witnesses and negative controls (concrete states)

A concrete EL1&0 state: SCTLR_EL1.M = 1, TCR_EL1 with 48-bit halves, 4KB granules and hardware AF management
(HA = 1), TTBR0_EL1 at `T0`, and a four-level table mapping VA 0x1000 to the data page `P` and VA 0x2000 to the
level-3 table page itself. Everything is checked by the kernel (`decide +kernel`) once memory is rewritten from
the hash map to a pure lookup (`get?_memOfList`): hash-map indexing itself does not reduce in the kernel.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate

@[expose] public section

namespace IsaWitness.Std.ArchFacts.Witness
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## Memory from a descriptor list -/

/-- `applyUpdate` read back at one address, as a pure function of the old contents. -/
private def applyGet (ee : Bool) (f : Nat → Option (BitVec 8)) : Option LeafUpdate → Nat → Option (BitVec 8)
  | none, x => f x
  | some u, x => if u.addr ≤ x ∧ x < u.addr + 8 then
      some (BitVec.ofNat 8 (u.new.toNat >>> (8 * (if ee then 7 - (x - u.addr) else x - u.addr)))) else f x

private theorem get?_applyUpdate (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8)) (uo : Option LeafUpdate)
    (x : Nat) : (applyUpdate ee m uo).get? x = applyGet ee (fun y => m.get? y) uo x := by
  cases uo with
  | none => rfl
  | some u => rw [get?_applyUpdate_some, updByte_eq]; rfl

/-- Writing a descriptor `p.2` at `p.1` (little-endian) is `applyUpdate` of this update. -/
private def descUpd (p : Nat × BitVec 64) : LeafUpdate := { addr := p.1, old := 0, new := p.2 }

private noncomputable def memOfList (ds : List (Nat × BitVec 64)) : Std.ExtHashMap Nat (BitVec 8) :=
  ds.foldl (fun m p => applyUpdate false m (some (descUpd p))) ∅

/-- The same memory as a pure function. -/
private def lookupList (ds : List (Nat × BitVec 64)) (x : Nat) : Option (BitVec 8) :=
  ds.foldl (fun acc p => applyGet false (fun _ => acc) (some (descUpd p)) x) none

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
  get?_foldl ds x ∅ none (by simp)

/-! ## The state -/

private def tcr : BitVec 64 := 16#64 ||| (16#64 <<< 16) ||| (2#64 <<< 30) ||| (1#64 <<< 39)
private def T0 : Nat := 0x10000
private def T1 : Nat := 0x11000
private def T2 : Nat := 0x12000
private def T3 : Nat := 0x13000
private def P : Nat := 0x20000
private def P2 : Nat := 0x30000

/-- Table descriptor. -/
private def tbl (n : Nat) : BitVec 64 := BitVec.ofNat 64 (n ||| 3)
/-- Page descriptor: EL0 read/write (AP[1] = 1), access flag `af`, AttrIndx 0. -/
private def page (n : Nat) (af : Bool) : BitVec 64 :=
  BitVec.ofNat 64 (n ||| 3 ||| (1 <<< 6) ||| (if af then 1 <<< 10 else 0))

/-- Tables: VA 0x1000 → `leaf` (with access flag `af`), VA 0x2000 → the level-3 table page (access flag set). -/
private def descs (leaf : Nat) (af : Bool) : List (Nat × BitVec 64) :=
  [(T0, tbl T1), (T1, tbl T2), (T2, tbl T3), (T3 + 8, page leaf af), (T3 + 16, page T3 true),
   (P, 0x1122334455667788#64)]

/-- The low 64 bits of TTBR0_EL1 live in the model's `TTBR0_NS` (`TTBR0_EL1_read` merges them over `_TTBR0_EL1`). -/
private noncomputable def regsA : Regs :=
  Register.FeatureImpl.set ((default : Regs).FeatureImpl.set 47 true (by decide)) <|  -- FEAT_HAFDBS (HA honoured)
  Register.TTBR0_NS.set (BitVec.ofNat 64 T0)
    (Register.__supported_pa_size.set 48 (Register.TCR_EL1.set tcr (Register.SCTLR_EL1.set 1#64 default)))

private noncomputable def st (leaf : Nat) (af : Bool) : State :=
  { (default : State) with regs := regsA, mem := memOfList (descs leaf af) }

private theorem get?_st (leaf : Nat) (af : Bool) (x : Nat) : (st leaf af).mem.get? x = lookupList (descs leaf af) x :=
  get?_memOfList _ x

/-! ## Kernel-checked facts about the state -/

private theorem cfgAt_st_isSome : (cfgAt (st P true) 0x1000#64).isSome = true := by
  decide +kernel

/-- Extract the witness of an `Option.any`. -/
private theorem any_some {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) :
    ∃ a, o = some a ∧ p a = true := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, by simpa using h⟩

private theorem el0ReadPA_st_P : el0ReadPA? (st P true) 0x1000#64 = some P := by
  simp only [el0ReadPA?, memOf_eq, get?_st]; decide +kernel

private theorem el0ReadPA_st_P2 : el0ReadPA? (st P2 true) 0x1000#64 = some P2 := by
  simp only [el0ReadPA?, memOf_eq, get?_st]; decide +kernel

private theorem el0ReadByte_st_P : el0ReadByte? (st P true) 0x1000#64 = some 0x88#8 := by
  simp only [el0ReadByte?, memOf_eq, get?_applyUpdate, get?_st]; decide +kernel

/-! ## C2 -/

/-- C2 satisfiability: an in-scope EL0 read that translates. -/
theorem translationStable_sat : TranslationStable_sat := ⟨st P true, 0x1000#64, P, el0ReadPA_st_P⟩

/-- C2 negative control: the same registers, one leaf descriptor changed, a different physical address. -/
theorem translationStable_needsTables : TranslationStable_needsTables := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp cfgAt_st_isSome
  refine ⟨st P true, st P2 true, 0x1000#64, c, rfl, hc, ?_, ?_⟩
  · rw [el0ReadPA_st_P]; exact Option.some_ne_none _
  · rw [el0ReadPA_st_P, el0ReadPA_st_P2]; decide

/-! ## C3 -/

/-- The read access of the EL0 views. -/
private def rd : Access := { fetch := false, read := true, write := false, aligned := true }

private theorem walkUpdate_any :
    (cfgAt (st P false) 0x1000#64).any (fun c =>
      (translate c (memOf (st P false)) rd 0x1000#64).alts.any (fun alt => alt.update.isSome)) = true := by
  simp only [memOf_eq, get?_st]; decide +kernel

/-- C3 satisfiability: with HA = 1, a read of a page whose access flag is clear performs a hardware update. -/
theorem walkUpdate_sat : WalkUpdate_sat := by
  obtain ⟨c, hc, hany⟩ := any_some walkUpdate_any
  obtain ⟨alt, halt, hu⟩ := List.any_eq_true.mp hany
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hu
  exact ⟨st P false, 0x1000#64, c, rd, alt, u, hc, halt, hu⟩

private theorem walkUpdate_changesSelfMappedByte :
    (cfgAt (st P false) 0x1000#64).any (fun c =>
      (translate c (memOf (st P false)) rd 0x1000#64).alts.any (fun alt =>
        match alt.update with
        | some u =>
          el0ReadByte? { st P false with mem := applyUpdate c.ee (st P false).mem (some u) } 0x2009#64 !=
            el0ReadByte? (st P false) 0x2009#64
        | none => false)) = true := by
  simp only [el0ReadByte?, memOf_eq, get?_applyUpdate, get?_st]; decide +kernel

/-- C3 negative control: VA 0x2009 reads byte 1 of the level-3 descriptor of VA 0x1000 (its page maps the
level-3 table). The access-flag update of a read of VA 0x1000 changes that byte, so the read of 0x2009 changes. -/
theorem walkUpdatePreservesEl0Read_needsDisjoint : WalkUpdatePreservesEl0Read_needsDisjoint := by
  obtain ⟨c, hc, hany⟩ := any_some walkUpdate_changesSelfMappedByte
  obtain ⟨alt, halt, hne⟩ := List.any_eq_true.mp hany
  cases hu : alt.update with
  | none => rw [hu] at hne; simp at hne
  | some u =>
    rw [hu] at hne
    exact ⟨st P false, { st P false with mem := applyUpdate c.ee (st P false).mem (some u) }, 0x1000#64,
      0x2009#64, rd, c, alt, u, hc, halt, hu, rfl, rfl, by simpa using hne⟩


/-!
## Regression check: C2a over the pre-amendment register list is false

The model returns TTBR0_EL1 as `_TTBR0_EL1` with its low 64 bits replaced by `TTBR0_NS` (`TTBR0_EL1_read`), so
the translation table base lives in `TTBR0_NS`, which the original `translationControlLocs` (kept here as
`oldControlLocs`) did not list. Two states that differ only in `TTBR0_NS` agree on that list, yet select different
configurations. This is why Doug amended the list on 2026-12-09; the check stays as a regression test.
-/

/-- `translationControlLocs` as first frozen (before the 2026-12-09 amendment). -/
private def oldControlLocs : List Loc :=
  [ .bBitVec_64 .HCR_EL2, .bBitVec_64 .SCR_EL3,
    .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .TCR2_EL1, .bBitVec_64 .TCR2_EL2,
    .bBitVec_128 ._TTBR0_EL1, .bBitVec_128 ._TTBR1_EL1, .bBitVec_128 ._TTBR0_EL2, .bBitVec_128 .TTBR1_EL2,
    .bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2, .bBitVec_64 .SCTLR2_EL1, .bBitVec_64 .SCTLR2_EL2,
    .bBitVec_64 .MAIR_EL1, .bBitVec_64 .MAIR_EL2,
    .bBitVec_64 .PIR_EL1, .bBitVec_64 .PIRE0_EL1, .bBitVec_64 .PIR_EL2, .bBitVec_64 .PIRE0_EL2,
    .bBitVec_64 .ID_AA64MMFR0_EL1, .bBitVec_64 .ID_AA64MMFR1_EL1, .bBitVec_64 .ID_AA64MMFR2_EL1,
    .bBitVec_64 .ID_AA64MMFR3_EL1,
    .field .FeatureImpl, .field .VariantImplemented,
    .bBool .__tlb_enabled ]

/-- The witness state with `TTBR0_NS` reset to its default (0). -/
private noncomputable def stNoTtbr : State :=
  { st P true with regs := (Loc.bBitVec_64 .TTBR0_NS).copy (default : Regs) (st P true).regs }

private theorem ttbrNs_disjoint :
    ∀ l ∈ oldControlLocs, UserView.LocAlg.overlap l (.bBitVec_64 .TTBR0_NS) = false := by
  decide

private theorem agree_stNoTtbr : Agree oldControlLocs (st P true).regs stNoTtbr.regs := by
  intro l hl
  show l.copy (st P true).regs ((Loc.bBitVec_64 .TTBR0_NS).copy default (st P true).regs) = _
  rw [UserView.LocAlg.copy_comm l _ (ttbrNs_disjoint l hl), UserView.LocAlg.copy_self]
  rfl

private theorem cfgAt_stNoTtbr_ne :
    (cfgAt stNoTtbr 0x1000#64).map Cfg.ttbr ≠ (cfgAt (st P true) 0x1000#64).map Cfg.ttbr := by
  decide +kernel

/-- Regression: C2a over the old list fails. -/
private theorem not_cfgAtControlLocal_old :
    ¬ ∀ (s s' : State) (va : BitVec 64), Agree oldControlLocs s.regs s'.regs → cfgAt s' va = cfgAt s va := by
  intro h
  exact cfgAt_stNoTtbr_ne (by rw [h (st P true) stNoTtbr 0x1000#64 agree_stNoTtbr])

/-- Regression: the amended list contains the alias the counterexample uses. -/
private theorem ttbrNs_mem : Loc.bBitVec_64 .TTBR0_NS ∈ translationControlLocs := by decide


/-!
## Regression: `cfgAt` reads `PSTATE.EL` (missing from the list before the PSTATE amendment)

`TranslationRegime EL0` asks `CurrentSecurityState ()`, which is `SecurityStateAtEL PSTATE.EL`. With EL3
implemented in AArch32 only (FEAT_AA32EL3, no AArch64) and `SCR.NS = 1`, the current state is Non-secure at EL0
(regime EL1&0) but Secure at EL3, where `ELUsingAArch32 EL3` makes the EL0 regime EL3&0 (not in scope). Two states
that differ only in `PSTATE.EL` agree on the list as it stood before `PSTATE.EL`/`nRW` were added (kept here as
`prePstateLocs`), yet only one has a configuration.
-/

/-- `translationControlLocs` after the first amendment, before PSTATE.EL/nRW and HTTBR. -/
private def prePstateLocs : List Loc :=
  [ .bBitVec_64 .HCR_EL2, .bBitVec_64 .SCR_EL3,
    .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .TCR2_EL1, .bBitVec_64 .TCR2_EL2,
    .bBitVec_128 ._TTBR0_EL1, .bBitVec_128 ._TTBR1_EL1, .bBitVec_128 ._TTBR0_EL2, .bBitVec_128 .TTBR1_EL2,
    .bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2, .bBitVec_64 .SCTLR2_EL1, .bBitVec_64 .SCTLR2_EL2,
    .bBitVec_64 .MAIR_EL1, .bBitVec_64 .MAIR_EL2,
    .bBitVec_64 .PIR_EL1, .bBitVec_64 .PIRE0_EL1, .bBitVec_64 .PIR_EL2, .bBitVec_64 .PIRE0_EL2,
    .bBitVec_64 .ID_AA64MMFR0_EL1, .bBitVec_64 .ID_AA64MMFR1_EL1, .bBitVec_64 .ID_AA64MMFR2_EL1,
    .bBitVec_64 .ID_AA64MMFR3_EL1,
    .field .FeatureImpl, .field .VariantImplemented,
    .bBool .__tlb_enabled,
    .bBitVec_64 .TTBR0_NS, .bBitVec_64 .TTBR1_NS, .bBitVec_64 .TTBR0_S, .bBitVec_64 .TTBR1_S,
    .bInt .__supported_pa_size, .bBitVec_2 .__impdef_TG0, .bBitVec_2 .__impdef_TG1,
    .bInt .__block_bbm_implemented,
    .bBitVec_64 .HCRX_EL2, .bBitVec_64 .MAIR2_EL1, .bBitVec_64 .MAIR2_EL2,
    .bBitVec_64 .TCR_EL3, .bBitVec_64 .SCTLR_EL3, .bBitVec_64 .MAIR_EL3, .bBitVec_64 .TTBR0_EL3,
    .bBitVec_32 .NSACR, .bBitVec_32 ._HCR, .bBitVec_32 .SCR ] ++ implementedLocs

/-- The witness registers with FEAT_AA32EL3 (feature index 3) and `SCR.NS = 1`. -/
private noncomputable def regsE : Regs :=
  Register.SCR.set 1#32 (Register.FeatureImpl.set ((st P true).regs.FeatureImpl.set 3 true (by decide))
    (st P true).regs)

private noncomputable def stE0 : State := { st P true with regs := regsE }

/-- The same state at EL3. -/
private noncomputable def stE3 : State :=
  { st P true with regs := (Loc.pstate .EL).copy { regsE with PSTATE := { regsE.PSTATE with EL := 3#2 } } regsE }

private theorem el_disjoint :
    ∀ l ∈ prePstateLocs, UserView.LocAlg.overlap l (.pstate .EL) = false := by
  decide

private theorem agree_stE : Agree prePstateLocs stE0.regs stE3.regs := by
  intro l hl
  show l.copy regsE ((Loc.pstate .EL).copy _ regsE) = _
  rw [UserView.LocAlg.copy_comm l _ (el_disjoint l hl), UserView.LocAlg.copy_self]
  rfl

private theorem cfgAt_stE0 : (cfgAt stE0 0x1000#64).isSome = true := by
  decide +kernel

private theorem cfgAt_stE3 : cfgAt stE3 0x1000#64 = none := by
  decide +kernel

/-- Regression: C2a over the list without `PSTATE.EL` fails. -/
private theorem not_cfgAtControlLocal_pstate :
    ¬ ∀ (s s' : State) (va : BitVec 64), Agree prePstateLocs s.regs s'.regs → cfgAt s' va = cfgAt s va := by
  intro h
  have e := h stE0 stE3 0x1000#64 agree_stE
  rw [cfgAt_stE3] at e
  have s := cfgAt_stE0
  rw [← e] at s
  exact absurd s (by decide)

/-- Regression: the list now contains the field the counterexample uses. -/
private theorem pstateEl_mem : Loc.pstate .EL ∈ translationControlLocs := by decide


/-!
## Satisfiability of the full hypothesis sets (C2a, C2, shared walk controls, C3)

Doug's rule (2026-12-09): every statement needs a witness of all its hypotheses together. The states reuse the
concrete EL1&0 state of `Witness`. Each fact is computed by the kernel (`decide +kernel`) after memory has been
rewritten to a pure lookup.
-/

/-! ## A state that differs from `st P true` off the translation path -/

/-- `TPIDR_EL0 = 1`, a register no translation reads. -/
private noncomputable def regsT : Regs :=
  (Loc.bBitVec_64 .TPIDR_EL0).copy (Register.TPIDR_EL0.set 1#64 default) (st P true).regs

/-- One extra data byte at 0x40000, which no walk of VA 0x1000 reads. -/
private def descs2 : List (Nat × BitVec 64) := descs P true ++ [(0x40000, 0x5A#64)]

private noncomputable def st2 : State := { st P true with regs := regsT, mem := memOfList descs2 }

private theorem tpidr_disjoint :
    ∀ l ∈ translationControlLocs, UserView.LocAlg.overlap l (.bBitVec_64 .TPIDR_EL0) = false := by
  decide

private theorem agree_st2 : Agree translationControlLocs (st P true).regs st2.regs := by
  intro l hl
  show l.copy (st P true).regs regsT = regsT
  unfold regsT
  rw [UserView.LocAlg.copy_comm l _ (tpidr_disjoint l hl), UserView.LocAlg.copy_self]

private theorem regs_st2_ne : st2.regs ≠ (st P true).regs := by
  intro h
  have e := congrArg Register.TPIDR_EL0.get h
  revert e
  decide +kernel

private theorem mem_st2_ne : st2.mem ≠ (st P true).mem := by
  intro h
  have e := congrArg (fun m : Std.ExtHashMap Nat (BitVec 8) => m.get? 0x40000) h
  simp only [st2, get?_memOfList, get?_st] at e
  revert e
  decide +kernel

/-- All sixteen access kinds. -/
private def accs : List Access :=
  [false, true].flatMap fun f => [false, true].flatMap fun r => [false, true].flatMap fun w =>
    [false, true].map fun a => { fetch := f, read := r, write := w, aligned := a }

private theorem mem_accs (acc : Access) : acc ∈ accs := by
  cases acc with
  | mk f r w a => cases f <;> cases r <;> cases w <;> cases a <;> simp [accs]

private theorem tables_agree :
    (cfgAt (st P true) 0x1000#64).all (fun c => accs.all fun acc =>
      (translate c (memOf (st P true)) acc 0x1000#64).reads.all fun a =>
        (List.range 8).all fun i => memOf (st P true) (a + i) == memOf st2 (a + i)) = true := by
  simp only [memOf_eq, get?_st, st2, get?_memOfList]
  decide +kernel

private theorem tableBytesAgree_st2 : TableBytesAgree (st P true) st2 0x1000#64 := by
  intro c acc hc a ha i hi
  have h := tables_agree
  simp only [hc, Option.all_some, List.all_eq_true, beq_iff_eq] at h
  exact h acc (mem_accs acc) a ha i (List.mem_range.mpr hi)

/-- C2a, full hypothesis set. -/
theorem cfgAtControlLocal_satFull : CfgAtControlLocal_satFull := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp cfgAt_st_isSome
  exact ⟨st P true, st2, 0x1000#64, c, agree_st2, regs_st2_ne, hc⟩

/-- C2, full hypothesis set. -/
theorem translationStable_satFull : TranslationStable_satFull :=
  ⟨st P true, st2, 0x1000#64, P, agree_st2, tableBytesAgree_st2, regs_st2_ne, mem_st2_ne, el0ReadPA_st_P⟩

/-! ## Shared walk controls: one VA in each half -/

private theorem cfgAt_upper_isSome : (cfgAt (st P true) 0xFFFF000000001000#64).isSome = true := by
  decide +kernel

theorem cfgAtSharedWalkControls_satFull : CfgAtSharedWalkControls_satFull := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp cfgAt_st_isSome
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp cfgAt_upper_isSome
  exact ⟨st P true, 0x1000#64, 0xFFFF000000001000#64, c, c', hc, hc', by decide⟩

/-! ## C3: an access-flag update and a disjoint read of the level-3 table page -/

/-- With the access flag of VA 0x1000 clear, its read sets it (a real change); VA 0x2000 reads the level-3 table
page at `T3`, outside the updated descriptor bytes `T3 + 8 .. T3 + 15`. -/
private theorem update_disjoint :
    (cfgAt (st P false) 0x1000#64).any (fun c =>
      (translate c (memOf (st P false)) rd 0x1000#64).alts.any (fun alt =>
        match alt.update with
        | some u => (u.new != u.old) && (el0ReadPA? (st P false) 0x2000#64 == some T3) &&
            (List.range 8).all (fun i => T3 != u.addr + i)
        | none => false)) = true := by
  simp only [el0ReadPA?, memOf_eq, get?_st]
  decide +kernel

private theorem any_some' {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) :
    ∃ a, o = some a ∧ p a = true := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, by simpa using h⟩

theorem walkUpdatePreservesEl0Read_satFull : WalkUpdatePreservesEl0Read_satFull := by
  obtain ⟨c, hc, hany⟩ := any_some' update_disjoint
  obtain ⟨alt, halt, hp⟩ := List.any_eq_true.mp hany
  cases hu : alt.update with
  | none => rw [hu] at hp; simp at hp
  | some u =>
    rw [hu] at hp
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hp
    obtain ⟨⟨hnew, hread⟩, hdis⟩ := hp
    refine ⟨st P false, { st P false with mem := applyUpdate c.ee (st P false).mem (some u) }, 0x1000#64,
      0x2000#64, rd, c, alt, u, T3, hc, halt, hu, rfl, rfl, ?_, hnew, hread⟩
    intro pa hpa i hi
    rw [hread] at hpa
    cases hpa
    exact hdis i hi


end IsaWitness.Std.ArchFacts.Witness
