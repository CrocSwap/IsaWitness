/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.ReadReadyView
public import IsaWitness.Release.Export.CycleKeepsUser
public import IsaWitness.Release.Export.CodeFetchView
public import IsaWitness.Release.Export.SvebAbiView
public import IsaWitness.Release.Export.TwoRunRegAgree
public import IsaWitness.Release.Export.IscSealWitnessSys
public import IsaWitness.Release.Export.IscSealWitnessStart
public import IsaWitness.Release.Export.CT0FetchWord
public import IsaWitness.Release.Export.SveV1Closed

/-!
# D2049 witnesses: phasec card-interface debt, `ReadReadyView` / `CycleKeepsUser` /
`CodeFetchView` (Priority 1, surge)

One joint witness per baseline claim. Each is the claim's generated joint type (the D2049
checker's telescope: Prop hypotheses as `∧`, data binders and dependent instances as `∃`),
satisfied at a real state:
* `IscSealWitness.stS` (the ISC seal card's start: Normal, readable code page at `0..0x180`,
  `ReadDescDisjoint`, `DataMemoryBacked`, the kernel-maintained configuration);
* `LtbCt0Witness.stK true` (the CT0 card's start; its code word at PC `0x80` is fetched by S4's
  mapped fetch, as in `CT0FetchWord`).
Register-agreement rows use a register file agreeing with itself (`TwoRunRegAgree.agree_refl`) at
`stS`'s registers, and a real location of the claim's list.
-/

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.D2049.CardP1Rrv
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release.Export.ReadReadyView
open IsaWitness.Release.Export.TwoRunRegAgree (agree_refl)
set_option autoImplicit false

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

/-! ## `CycleKeepsUser`: register agreement and register-file facts -/

section Regs
open IsaWitness.Release.Export.IscSealWitness

private theorem nonSecure_stS : NonSecureCycle stS.regs := by unfold NonSecureCycle; decide +kernel

/-- `agree_emu`: `stS`'s registers agree with themselves on `[emulator_termination_opcode]`. -/
theorem agree_emu_witness :
    ∃ (ls : List Loc) (r r' : Regs), Agree ls r r' ∧
      Loc.field RField.__emulator_termination_opcode ∈ ls :=
  ⟨_, stS.regs, stS.regs, agree_refl _ _, List.mem_singleton_self _⟩

/-- `agree_nRW`. -/
theorem agree_nRW_witness :
    ∃ (ls : List Loc) (r r' : Regs), Agree ls r r' ∧ Loc.pstate PField.nRW ∈ ls :=
  ⟨_, stS.regs, stS.regs, agree_refl _ _, List.mem_singleton_self _⟩

/-- `agree_tstate`. -/
theorem agree_tstate_witness :
    ∃ (ls : List Loc) (r r' : Regs), Agree ls r r' ∧ Loc.field RField.TSTATE ∈ ls :=
  ⟨_, stS.regs, stS.regs, agree_refl _ _, List.mem_singleton_self _⟩

/-- `agree_comp`: the closed `LocFrame.Restore` facts and a two-step agreement at `stS`. -/
theorem agree_comp_witness :
    IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts ∧
      ∃ (ls : List Loc) (a b c : Regs), Agree ls a b ∧ Agree ls b c :=
  ⟨inferInstance, InstrFrame.cfgLocs, stS.regs, stS.regs, stS.regs, agree_refl _ _,
    agree_refl _ _⟩

/-- `agree_seeReset`: a location list disjoint from `SEE` (`PSTATE.nRW`). -/
theorem agree_seeReset_witness :
    IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts ∧
      ∃ (ls : List Loc), ∀ l ∈ ls, (Loc.bInt Bank_Int.SEE).overlaps l = false :=
  ⟨inferInstance, [Loc.pstate PField.nRW], by decide⟩

/-- `answers_unique`: `pure ()` answers `()` at `stS`. -/
theorem answers_unique_witness :
    ∃ (α : Type) (p : SailM α) (s : State) (v v' : α),
      IsaWitness.Std.Debug.Answers p s v ∧ IsaWitness.Std.Debug.Answers p s v' :=
  ⟨Unit, pure (), stS, (), (), fun t _ => ⟨t, rfl, rfl, rfl, rfl, rfl⟩,
    fun t _ => ⟨t, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `census_of_agree`: `stS`'s registers are census-ready (`IscSealWitnessSys.census`). -/
theorem census_of_agree_witness :
    ∃ (r r' : Regs), Agree InstrFrame.cfgLocs r r' ∧ CensusReady r :=
  ⟨stS.regs, stS.regs, agree_refl _ _, census⟩

/-- `kmc_of_agree`: `stS` is kernel-maintained with well-formed MAIR encodings. -/
theorem kmc_of_agree_witness :
    ∃ (r r' : Regs), Agree IsaWitness.Release.Export.CycleKeepsUser.midLocs r r' ∧
      r.bank_BitVec_32 Bank_BitVec_32._EDSCR = r'.bank_BitVec_32 Bank_BitVec_32._EDSCR ∧
      KernelMaintainedCfg r ∧ MairEncodingsWellFormed r' :=
  ⟨stS.regs, stS.regs, agree_refl _ _, rfl, software, mair⟩

/-- `midLocs_end`: a location of `midLocs` and one of `endFp` (their heads). -/
theorem midLocs_end_witness :
    ∃ (l : Loc), l ∈ IsaWitness.Release.Export.CycleKeepsUser.midLocs ∧
      ∃ (x : Loc), x ∈ InstrFrame.endFp :=
  ⟨_, List.head_mem (by decide), _, List.head_mem (by decide)⟩

/-- `nonSecure_of_agree`: `stS` runs a Non-secure cycle. -/
theorem nonSecure_of_agree_witness :
    ∃ (r r' : Regs), Agree IsaWitness.Release.Export.CycleKeepsUser.midLocs r r' ∧
      NonSecureCycle r :=
  ⟨stS.regs, stS.regs, agree_refl _ _, nonSecure_stS⟩

/-- `secEnc_of_agree`: `stS`'s security encoding is valid. -/
theorem secEnc_of_agree_witness :
    ∃ (r r' : Regs), Agree IsaWitness.Release.Export.CycleKeepsUser.midLocs r r' ∧
      SecurityEncodingValid r :=
  ⟨stS.regs, stS.regs, agree_refl _ _, by unfold SecurityEncodingValid; decide +kernel⟩

end Regs

/-! ## `ReadReadyView`: arithmetic and access-descriptor rows -/

section Acc
open IsaWitness.Release.Export.IscSealWitness

/-- `bit55_of`: VA 8 is below `2 ^ 55`. -/
theorem bit55_of_witness : ∃ (x : BitVec 64), x.toNat < 2 ^ 55 := ⟨8#64, by decide⟩

/-- `byte_toNat`: the 16 bytes at VA 8 (the ISC `ldp`'s read), byte 0. -/
theorem byte_toNat_witness :
    ∃ (va : BitVec 64) (n i : Nat), va.toNat + n ≤ 2 ^ 55 ∧ i < n :=
  ⟨8#64, 16, 0, by decide, by decide⟩

private theorem security0_stS : Mem.security0 stS.regs = SecurityState.SS_NonSecure := by
  obtain ⟨h1, h2, h3⟩ := nonSecure_stS
  simp [Mem.security0, h1, h2]
  exact h3

private theorem tmeFlag_stS : Mem.tmeFlag stS.regs = false := by
  unfold Mem.tmeFlag; decide +kernel

/-- `accScope_accGPR0`: `stS`'s registers are Non-secure without TME. -/
theorem accScope_accGPR0_witness :
    ∃ (D : AccessDescriptor) (r : Regs), Mem.security0 r = SecurityState.SS_NonSecure ∧
      Mem.tmeFlag r = false :=
  ⟨default, stS.regs, security0_stS, tmeFlag_stS⟩

/-- The EL0 GPR load descriptor at `stS` is in scope. -/
private theorem accScope_stS (D : AccessDescriptor) :
    AccScope (Mem.accGPR0 .MemOp_LOAD false false true D stS.regs) :=
  accScope_accGPR0 D stS.regs security0_stS tmeFlag_stS

/-- `AccScope.el0` / `.kind` / `.nonsecure` / `.plain`: the EL0 GPR load at `stS`. -/
theorem accScope_witness : ∃ (acc : AccessDescriptor), AccScope acc :=
  ⟨_, accScope_stS default⟩

/-- `AccScope.mk._flat_ctor`: the fields of the same descriptor. -/
theorem accScope_flat_witness :
    ∃ (acc : AccessDescriptor), acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧
      (acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_ASIMD) ∧
      acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false :=
  let S := accScope_stS default
  ⟨_, S.el0, S.nonsecure, S.kind, S.plain⟩

/-! ## `ReadReadyView`: the readable, Normal code page of `stS` -/

private theorem va_i (i : Nat) : 8#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) := by
  apply BitVec.eq_of_toNat_eq; simp; all_goals omega

private theorem read16 : ∀ i < 16, (el0ReadByte? stS (8#64 + BitVec.ofNat 64 i)).isSome = true :=
  fun i hi => by rw [va_i, (readByte (8 + i) (by omega)).1]; rfl

private theorem normal16 : ∀ i < 16, NormalLeaf stS (8#64 + BitVec.ofNat 64 i) :=
  fun i hi => by rw [va_i]; exact normalLeaf (8 + i) (by omega)

private theorem unaligned16 :
    Mem.Store.isAligned 8#64 16 = false →
      ∀ i < 16, UnalignedReadOk stS (8#64 + BitVec.ofNat 64 i) :=
  fun _ i hi => unalignedReadOk_of_normal (read16 i hi) (normal16 i hi)

/-- `unalignedReadOk_of_normal`: VA 8 at `stS`. -/
theorem unalignedReadOk_of_normal_witness :
    ∃ (s : State) (x : BitVec 64), (el0ReadByte? s x).isSome = true ∧ NormalLeaf s x :=
  ⟨stS, _, read16 0 (by decide), normal16 0 (by decide)⟩

/-- `translate_unaligned_eq`: `stS`'s configuration at VA 8 and its memory (a Normal leaf). -/
theorem translate_unaligned_eq_witness :
    ∃ (c : Cfg) (m : PhysMem) (x : BitVec 64),
      ∀ (level a : Nat) (d : BitVec 64) (t : TablePerms),
        (translate c m ⟨false, true, false, true⟩ x).leaf = some (level, a, d, t) →
          (c.attrs ⟨false, true, false, true⟩ d.toNat).device = false := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp
    (IsaWitness.Release.Export.IscSealWitness.total (8#64 + BitVec.ofNat 64 0))
  exact ⟨c, memOf stS, _, normal16 0 (by decide) c hc⟩

/-- `readDescDisjoint_congr`: `stS` and itself. -/
theorem readDescDisjoint_congr_witness :
    ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
      IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts ∧
      ∃ (s t : State), t.regs = s.regs ∧ t.mem = s.mem ∧
        IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint s :=
  ⟨inferInstance, inferInstance, stS, stS, rfl, rfl, readDescDisjoint⟩

end Acc

end IsaWitness.Release.Export.D2049.CardP1Rrv
