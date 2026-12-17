/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.IscVarWStart
public import IsaWitness.Release.Export.WriteReadyView
public import IsaWitness.Release.Export.S3RebuildStartW11
public import IsaWitness.Release.Export.CardMemArm
public import IsaWitness.Release.Export.SvebSiteMem
public import IsaWitness.ModelIface.Arch.Export.S4
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.Release.Export.DrawsPure

/-!
# Joint non-vacuity of `CardMemArm.storeUArm` and `WriteReadyView.store_writeReady` (D2049 (B))

At `IscVarW.stS` (the isCanonical entry with an EL0 read/write card page and word 0
`str x8, [x0, #0x140]`, `x0 = 0`):
* `startW`: `S3Rebuild.Start` there;
* `hnuW`: the fetch walk at the PC makes no hardware update (the leaf's AF is set), decided;
* `writableW`: the 8 bytes at VA `0x140` are EL0-writable, decided;
* `storeU_arm`: `storeUArm` applies with every hypothesis discharged; its per-state `WriteReady`
  is `store_writeReady` (with `hnuW`) at every reachable SEE-set state.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Release.Export.IscStoreArm
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.S3Rebuild IsaWitness.Release.Export.S3RebuildStart
open IsaWitness.Forms.Impl

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance :
    IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.L6Retry.fullInventory :=
  s3V2Facts_of_remaining IsaWitness.Release.Export.L6Retry.fullInstance rfl

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

/-! ## `W`: `str x8, [x0, #0x140]` at `IscVarW.stS` -/

theorem hwW : codeWord 0x08#8 0xa0#8 0x00#8 0xf9#8 = 0xf900a008#32 := by decide

theorem codeW : CodeAtPC IscVarW.stS IscVarW.stS.regs._PC 0x08#8 0xa0#8 0x00#8 0xf9#8 := by
  have b0 := IscVarW.readByte 0x48 (by omega)
  have b1 := IscVarW.readByte 0x49 (by omega)
  have b2 := IscVarW.readByte 0x4a (by omega)
  have b3 := IscVarW.readByte 0x4b (by omega)
  unfold CodeAtPC
  rw [IscVarW.pc, show (0x48#64 + 1 : BitVec 64) = BitVec.ofNat 64 0x49 from rfl,
    show (0x48#64 + 2 : BitVec 64) = BitVec.ofNat 64 0x4a from rfl,
    show (0x48#64 + 3 : BitVec 64) = BitVec.ofNat 64 0x4b from rfl,
    show (0x48#64 : BitVec 64) = BitVec.ofNat 64 0x48 from rfl]
  exact ⟨by rw [b0.1]; decide +kernel, by rw [b1.1]; decide +kernel, by rw [b2.1]; decide +kernel,
    by rw [b3.1]; decide +kernel, b0.2, b1.2, b2.2, b3.2⟩

theorem clsW : classifyForm 0xf900a008#32 = some Forms.LoadStore.StrImmU.form := by decide +kernel

/-- **`start_of_entry` at `IscVarW.stS`.** -/
theorem startW (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      Start real IsaWitness.Release.Export.L6Retry.fullInventory IscVarW.stS c acc
        0xf900a008#32 sF := by
  have hst := IscVarW.seeReset_stS
  have N : NextWordFacts IsaWitness.Release.Export.L6Retry.fullInventory IscVarW.stS
      0x08#8 0xa0#8 0x00#8 0xf9#8 :=
    { hcfg := IscVarW.cfg0
      hal := by rw [IscVarW.pc]; decide
      hcode := codeW
      hcls := by
        rw [hwW]
        exact ⟨Forms.LoadStore.StrImmU.form, clsW, by decide +kernel⟩
      hldxp := by rw [hwW]; decide +kernel
      himp := by rw [hwW]; decide +kernel
      hesb := by rw [hwW]; decide +kernel
      h357 := by
        rw [hwW]
        exact ⟨by decide +kernel, (fun h => by cases h), (fun h => by cases h)⟩
      hretry := by
        rw [hwW]; intro f0 f h0 hab
        rw [clsW] at h0; cases h0
        have above : (match classifyFormAbove Forms.LoadStore.StrImmU.form.seeIndex
            0xf900a008#32 with
          | some g => (IsaWitness.Release.Export.L6Retry.fullInventory g).isSome
          | none => true) = true := by decide +kernel
        rw [hab] at above; exact above }
  have hls : featureAt IscVarW.stS.regs .FEAT_LS64 = false := by decide +kernel
  have h := start_of_entry (real := real) (s := IscVarW.stS) (by rw [hst]; exact IscVarW.chip)
    (by rw [hst]; exact IscVarW.maintained) (by rw [hst]; exact IscVarW.entryRun)
    (by rw [hst]; exact IscVarW.cfgScope) (by rw [hst]; exact IscVarW.emu)
    (by rw [hst]; exact IscVarW.userP) (by rw [hst]; exact N)
    (fun h => by rw [hst, hls] at h; cases h) (fun _ _ h => h)
  rw [hwW] at h
  exact h


/-! ## The fetch makes no update; the target is writable -/

/-- The fetch check: every alternative of the fetch translation at the PC has no update. -/
def fchk : Option Translate.Cfg → Option AccessDescriptor → Bool
  | some cc, some aa =>
    (translate cc IscVarW.byteC (accessOf aa true) 0x48#64).alts.all (fun a => a.update.isNone)
  | _, _ => false

theorem fchk_ok : fchk (cfgAt IscVarW.stS 0x48#64) (ifetchAcc IscVarW.stS) = true := by
  decide +kernel

/-- **`hnu` at `IscVarW.stS`**: the fetch walk makes no hardware update. -/
theorem hnuW {c : Translate.Cfg} {acc : AccessDescriptor}
    (hc : cfgAt IscVarW.stS IscVarW.stS.regs._PC = some c)
    (ha : ifetchAcc IscVarW.stS = some acc) :
    ∀ alt ∈ (translate c (memOf IscVarW.stS) (accessOf acc true) IscVarW.stS.regs._PC).alts,
      alt.update = none := by
  have h := fchk_ok
  rw [IscVarW.pc] at hc ⊢
  rw [hc, ha] at h
  rw [IscVarW.mem]
  intro alt halt
  simp only [fchk, List.all_eq_true] at h
  exact Option.isNone_iff_eq_none.mp (h alt halt)

/-- The write check: the 8 bytes at VA `0x140` translate for an EL0 aligned write. -/
def wchk : Option Translate.Cfg → Bool
  | some cc => (List.range 8).all fun i =>
      (okResult (translate cc IscVarW.byteC ⟨false, false, true, true⟩
        (BitVec.ofNat 64 (0x140 + i)))).isSome
  | none => false

theorem wchk_ok : wchk (cfgAt IscVarW.stS 0#64) = true := by decide +kernel

theorem va140 (i : Nat) : 0x140#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 (0x140 + i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The store target is EL0-writable** at `IscVarW.stS`. -/
theorem writableW : ∀ i < 8, (el0Write? IscVarW.stS (0x140#64 + BitVec.ofNat 64 i)).isSome := by
  intro i hi
  rw [va140]
  unfold el0Write?
  rw [IscVarW.cfgAt_low (0x140 + i) (by omega), IscVarW.mem]
  have h := wchk_ok
  cases hc : cfgAt IscVarW.stS 0#64 with
  | none => rw [hc] at h; cases h
  | some cc =>
    rw [hc] at h
    simp only [wchk, List.all_eq_true, List.mem_range] at h
    simpa using h i hi

/-! ## The arm -/

/-- The fields of `0xf900a008`. -/
def strX : Forms.LoadStore.StrImmU.Fields := { v := 1#1, imm12 := 40#12, Rn := 0#5, Rt := 8#5 }

/-- **Joint non-vacuity of `storeUArm`** at `IscVarW.stS` (`str x8, [x0, #0x140]`), its
`WriteReady` from `store_writeReady`. -/
theorem storeU_arm (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      Start real IsaWitness.Release.Export.L6Retry.fullInventory IscVarW.stS c acc
        0xf900a008#32 sF ∧
      IsaWitness.Release.Export.CardCycle.FormRunOkAt real
        IsaWitness.Release.Export.L6Retry.fullInventory IscVarW.stS 0xf900a008#32 := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.Export.L6Retry.formsOpen
  haveI := IsaWitness.Release.missingSysStep_inst
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨c, acc, sF, B⟩ := startW real
  refine ⟨c, acc, sF, B, ?_⟩
  have H := B.H
  rw [IscVarW.seeReset_stS] at H
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hIn : InScope IscVarW.stS IscVarW.stS.regs._PC acc c := by cases H.tr <;> assumption
  have hnu := hnuW hIn.cfg H.hacc
  have hoff : Forms.LoadStore.StrImmU.offset strX = 0x140#64 := by decide +kernel
  have hd : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := rfl
  exact IsaWitness.Release.Export.CardMemArm.storeUArm
    (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
      (V := IsaWitness.Release.Export.L6Retry.quiet)) rfl
    (fun _ _ h => h) hS4 H 0xf900a008#32 Forms.LoadStore.StrImmU.data rfl clsW
    Forms.LoadStore.StrImmU.execSpec Forms.LoadStore.StrImmU.form.seeIndex [4525, 4526, 4527] rfl
    strX (by decide +kernel) 64 0#5 8#5 0x140#64 (by rw [← hoff]; rfl)
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (fun s0 ⟨sF, drawn, reach⟩ => by
      refine ⟨SvebM1b.site_bti hS4 _ H reach IscVarW.btype, fun h => absurd h (by decide), ?_⟩
      intro st D hr hm
      obtain ⟨-, -, hg⟩ := SvebM1b.site_view hCL hS4 H reach IscVarW.readDescDisjoint hr hm
      have hbase : KitStore.storeVAB 0#5 0x140#64 st.regs = 0x140#64 := by
        unfold KitStore.storeVAB KitLdpPost.baseVal IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
        rw [hg]
        have h31 : ¬ (0#5 : BitVec 5).toNat = 31 := by decide
        simp only [h31, if_false]
        decide +kernel
      rw [hbase, hd]
      exact ⟨WriteReadyView.store_writeReady hCL hS4 H reach hnu hr hm writableW (by decide)
        (.inr (.inr (.inr (.inl rfl)))) (fun h => by cases h) (by decide) _ D, by decide⟩)

end IsaWitness.Release.Export.IscStoreArm
