/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.IscVarWdStart
public import IsaWitness.Release.Export.IscStoreFrame
public import IsaWitness.Release.Export.WriteReadyView
public import IsaWitness.Release.Export.S3RebuildStartW11
public import IsaWitness.Release.Export.CardMemArm
public import IsaWitness.Release.Export.SvebSiteMem
public import IsaWitness.ModelIface.Arch.Export.S4
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.Release.Export.DrawsPure

/-!
# Joint non-vacuity of `KitStp.stpPre_sp_K` (D2049 (B))

`stp x8, x9, [sp, #0x140]!` (`0xa99427e8`, base `SP_EL0`) at `IscVarWd.stS`, the writable variant
with that word (`SP_EL0 = 0`, so the target is VA `0x140` and `spBad` is false):
* `stpPreArmSp_w`: `CardMemArm.stpPreArm` applies (with `Rn = 31`);
* `cycleWd`, `readyWd`: a cycle exists, and `stpPre_sp_K`'s `hready` holds (`SP_EL0` at the
  executing state from `SveV1.prefixView`, the `WriteReady` from `store_writeReady`);
* `stpPreSp_frame`: `stpPre_sp_K` applies to that cycle: the card frame but `SP_EL0`, and
  `SP_EL0` advanced by `0x140`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Release.Export.IscStoreSp
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.S3Rebuild IsaWitness.Release.Export.S3RebuildStart
open IsaWitness.Forms.Impl IsaWitness.Std.Mem.Store
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv IsaWitness.Release.Export.SvebM1b
open ArmFull.Functions

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance :
    IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.L6Retry.fullInventory :=
  s3V2Facts_of_remaining IsaWitness.Release.Export.L6Retry.fullInstance rfl

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000


/-- `SP_EL0` at an executing state is the cycle start's (`SveV1.prefixView`). -/
theorem reachSp {canon inv : InventoryWitnesses} {s sF s0 : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32}
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF s0 drawn w) :
    s0.regs.SP_EL0 = s.regs.SP_EL0 :=
  (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1

/-- The fields of `0xa99427e8` (`stp x8, x9, [sp, #0x140]!`). -/
def stpXWd : Forms.LoadStore.StpPre.Fields :=
  { sf := 1#1, imm7 := 0x28#7, Rt2 := 9#5, Rn := 31#5, Rt := 8#5 }

/-! ## `Wd`: `stp x8, x9, [sp, #0x140]!` at `IscVarWd.stS` -/

theorem hwWd : codeWord 0xe8#8 0x27#8 0x94#8 0xa9#8 = 0xa99427e8#32 := by decide

theorem codeWd : CodeAtPC IscVarWd.stS IscVarWd.stS.regs._PC 0xe8#8 0x27#8 0x94#8 0xa9#8 := by
  have b0 := IscVarWd.readByte 0x48 (by omega)
  have b1 := IscVarWd.readByte 0x49 (by omega)
  have b2 := IscVarWd.readByte 0x4a (by omega)
  have b3 := IscVarWd.readByte 0x4b (by omega)
  unfold CodeAtPC
  rw [IscVarWd.pc, show (0x48#64 + 1 : BitVec 64) = BitVec.ofNat 64 0x49 from rfl,
    show (0x48#64 + 2 : BitVec 64) = BitVec.ofNat 64 0x4a from rfl,
    show (0x48#64 + 3 : BitVec 64) = BitVec.ofNat 64 0x4b from rfl,
    show (0x48#64 : BitVec 64) = BitVec.ofNat 64 0x48 from rfl]
  exact ⟨by rw [b0.1]; decide +kernel, by rw [b1.1]; decide +kernel, by rw [b2.1]; decide +kernel,
    by rw [b3.1]; decide +kernel, b0.2, b1.2, b2.2, b3.2⟩

theorem clsWd : classifyForm 0xa99427e8#32 = some Forms.LoadStore.StpPre.form := by decide +kernel

/-- **`start_of_entry` at `IscVarWd.stS`.** -/
theorem startWd (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      Start real IsaWitness.Release.Export.L6Retry.fullInventory IscVarWd.stS c acc
        0xa99427e8#32 sF := by
  have hst := IscVarWd.seeReset_stS
  have N : NextWordFacts IsaWitness.Release.Export.L6Retry.fullInventory IscVarWd.stS
      0xe8#8 0x27#8 0x94#8 0xa9#8 :=
    { hcfg := IscVarWd.cfg0
      hal := by rw [IscVarWd.pc]; decide
      hcode := codeWd
      hcls := by
        rw [hwWd]
        exact ⟨Forms.LoadStore.StpPre.form, clsWd, by decide +kernel⟩
      hldxp := by rw [hwWd]; decide +kernel
      himp := by rw [hwWd]; decide +kernel
      hesb := by rw [hwWd]; decide +kernel
      h357 := by
        rw [hwWd]
        exact ⟨by decide +kernel, (fun h => by cases h), (fun h => by cases h)⟩
      hretry := by
        rw [hwWd]; intro f0 f h0 hab
        rw [clsWd] at h0; cases h0
        have above : (match classifyFormAbove Forms.LoadStore.StpPre.form.seeIndex
            0xa99427e8#32 with
          | some g => (IsaWitness.Release.Export.L6Retry.fullInventory g).isSome
          | none => true) = true := by decide +kernel
        rw [hab] at above; exact above }
  have hls : featureAt IscVarWd.stS.regs .FEAT_LS64 = false := by decide +kernel
  have h := start_of_entry (real := real) (s := IscVarWd.stS) (by rw [hst]; exact IscVarWd.chip)
    (by rw [hst]; exact IscVarWd.maintained) (by rw [hst]; exact IscVarWd.entryRun)
    (by rw [hst]; exact IscVarWd.cfgScope) (by rw [hst]; exact IscVarWd.emu)
    (by rw [hst]; exact IscVarWd.userP) (by rw [hst]; exact N)
    (fun h => by rw [hst, hls] at h; cases h) (fun _ _ h => h)
  rw [hwWd] at h
  exact h


/-- The fetch check: every alternative of the fetch translation at the PC has no update. -/
def fchkWd : Option Translate.Cfg → Option AccessDescriptor → Bool
  | some cc, some aa =>
    (translate cc IscVarWd.byteC (accessOf aa true) 0x48#64).alts.all (fun a => a.update.isNone)
  | _, _ => false

theorem fchkWd_ok : fchkWd (cfgAt IscVarWd.stS 0x48#64) (ifetchAcc IscVarWd.stS) = true := by
  decide +kernel

/-- **`hnu` at `IscVarWd.stS`**: the fetch walk makes no hardware update. -/
theorem hnuWd {c : Translate.Cfg} {acc : AccessDescriptor}
    (hc : cfgAt IscVarWd.stS IscVarWd.stS.regs._PC = some c)
    (ha : ifetchAcc IscVarWd.stS = some acc) :
    ∀ alt ∈ (translate c (memOf IscVarWd.stS) (accessOf acc true) IscVarWd.stS.regs._PC).alts,
      alt.update = none := by
  have h := fchkWd_ok
  rw [IscVarWd.pc] at hc ⊢
  rw [hc, ha] at h
  rw [IscVarWd.mem]
  intro alt halt
  simp only [fchkWd, List.all_eq_true] at h
  exact Option.isNone_iff_eq_none.mp (h alt halt)

/-- The write check: the 8 bytes at VA `0x140` translate for an EL0 aligned write. -/
def wchkWd : Option Translate.Cfg → Bool
  | some cc => (List.range 16).all fun i =>
      (okResult (translate cc IscVarWd.byteC ⟨false, false, true, true⟩
        (BitVec.ofNat 64 (0x140 + i)))).isSome
  | none => false

theorem wchkWd_ok : wchkWd (cfgAt IscVarWd.stS 0#64) = true := by decide +kernel

theorem va140Wd (i : Nat) : 0x140#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 (0x140 + i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The store target is EL0-writable** at `IscVarWd.stS`. -/
theorem writableWd :
    ∀ i < 16, (el0Write? IscVarWd.stS (0x140#64 + BitVec.ofNat 64 i)).isSome := by
  intro i hi
  rw [va140Wd]
  unfold el0Write?
  rw [IscVarWd.cfgAt_low (0x140 + i) (by omega), IscVarWd.mem]
  have h := wchkWd_ok
  cases hc : cfgAt IscVarWd.stS 0#64 with
  | none => rw [hc] at h; cases h
  | some cc =>
    rw [hc] at h
    simp only [wchkWd, List.all_eq_true, List.mem_range] at h
    simpa using h i hi

/-- **Joint non-vacuity of `stpPreArm`** at `IscVarWd.stS`
(`stp x8, x9, [sp, #0x140]!`), its `WriteReady` from
`store_writeReady`. -/
theorem stpPreArmSp_w (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      Start real IsaWitness.Release.Export.L6Retry.fullInventory IscVarWd.stS c acc
        0xa99427e8#32 sF ∧
      IsaWitness.Release.Export.CardCycle.FormRunOkAt real
        IsaWitness.Release.Export.L6Retry.fullInventory IscVarWd.stS 0xa99427e8#32 := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.Export.L6Retry.formsOpen
  haveI := IsaWitness.Release.missingSysStep_inst
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨c, acc, sF, B⟩ := startWd real
  refine ⟨c, acc, sF, B, ?_⟩
  have H := B.H
  rw [IscVarWd.seeReset_stS] at H
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hIn : InScope IscVarWd.stS IscVarWd.stS.regs._PC acc c := by cases H.tr <;> assumption
  have hnu := hnuWd hIn.cfg H.hacc
  let x : Forms.LoadStore.StpPre.Fields :=
    { sf := 1#1, imm7 := 0x28#7, Rt2 := 9#5, Rn := 31#5, Rt := 8#5 }
  have hoff : Forms.LoadStore.StpPre.offset x = 0x140#64 := by decide +kernel
  have hd : IsaWitness.Forms.Impl.LdstKit.pbytes2 64 = 16 := rfl
  exact IsaWitness.Release.Export.CardMemArm.stpPreArm
    (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
      (V := IsaWitness.Release.Export.L6Retry.quiet)) rfl
    (fun _ _ h => h) hS4 H 0xa99427e8#32 clsWd x (by decide +kernel) rfl (by decide +kernel)
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (fun s0 ⟨sF, drawn, reach⟩ => by
      obtain ⟨-, -, -, -, hlse⟩ :=
        SvebM1b.site_mem Forms.LoadStore.StpPre.form.seeIndex H reach
      refine ⟨SvebM1b.site_bti hS4 _ H reach IscVarWd.btype, (fun _ => by
        have hsp :
            (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs).SP_EL0 = 0#64 := by
          rw [show (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs).SP_EL0 =
              s0.regs.SP_EL0 from rfl, (reachSp hS4 H reach)]
          decide +kernel
        unfold IsaWitness.Forms.Impl.LdstKit.spBad
        rw [hsp]
        have h0 : (0#64 != ArmFull.Functions.Align_bits 0#64 16) = false := by decide +kernel
        rw [h0, Bool.and_false]),
        hlse, ?_⟩
      intro st D hr hm
      obtain ⟨-, -, hg⟩ := SvebM1b.site_view hCL hS4 H reach IscVarWd.readDescDisjoint hr hm
      have hva : KitLdpPost.baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x = 0x140#64 := by
        rw [hoff]
        have h31 : x.Rn.toNat = 31 := by decide
        unfold KitLdpPost.baseVal
        simp only [h31, ite_true]
        rw [hr, show (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex
          s0.regs).SP_EL0 = s0.regs.SP_EL0 from rfl, reachSp hS4 H reach]
        decide +kernel
      rw [hva, hd]
      exact ⟨WriteReadyView.store_writeReady hCL hS4 H reach hnu hr hm writableWd (by decide)
        (.inr (.inr (.inr (.inr rfl)))) (fun _ => .inr rfl) (by decide) _ D, by decide,
        by unfold Mem.Store.inQuantity16; decide +kernel⟩)


/-- A user cycle exists at `IscVarWd.stS` (`progress_of_code` with the arm above). -/
theorem cycleWd (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor) (sF t : State),
      Start real IsaWitness.Release.Export.L6Retry.fullInventory IscVarWd.stS c acc
        0xa99427e8#32 sF ∧
      IsaWitness.Release.Export.CardCycle.FormRunOkAt real
        IsaWitness.Release.Export.L6Retry.fullInventory IscVarWd.stS 0xa99427e8#32 ∧
      InstrCycle real IsaWitness.Release.Export.L6Retry.fullInventory IscVarWd.stS t ∧
      (∀ w' sF, __FetchInstr IscVarWd.stS.regs._PC IscVarWd.stS = .ok (.__A64, w') sF →
        w' = 0xa99427e8#32) := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.Export.L6Retry.formsOpen
  haveI := IsaWitness.Release.missingSysStep_inst
  obtain ⟨c, acc, sF, B, hok⟩ := stpPreArmSp_w real
  have hst := IscVarWd.seeReset_stS
  have H := B.H
  rw [hst] at H
  have hIn : InScope IscVarWd.stS IscVarWd.stS.regs._PC acc c := by cases H.tr <;> assumption
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF IscVarWd.stS :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, by rw [IscVarWd.pc]; decide,
      H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
  have hfw : fetchWord? IscVarWd.stS IscVarWd.stS.regs._PC = some 0xa99427e8#32 := by
    rw [← hwWd]; exact IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code
      codeWd
  have hq : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend IscVarWd.stS.regs := by
    refine ⟨?_, Or.inl ?_⟩ <;> decide +kernel
  have hnr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord 0xa99427e8#32 = true := by
    decide +kernel
  obtain ⟨t, ht⟩ := IsaWitness.Release.Export.CardCore.progress_of_code (s := IscVarWd.stS)
    B.H B.hcs B.hWR B.hRS (by rw [hst]; exact hq) 0xa99427e8#32 (by rw [hst]; exact hfw)
    (by rw [hst]; exact sc) (by rw [hst]; exact hok) hnr (fun _ _ h => h)
  have hfw' := IsaWitness.Release.Export.CodeFetchView.hfw_of_code sc codeWd
  rw [hwWd] at hfw'
  refine ⟨c, acc, sF, t, B, hok, ?_, hfw'⟩
  have h : InstrCycle real IsaWitness.Release.Export.L6Retry.fullInventory
      (seeReset IscVarWd.stS) t := ht
  rw [hst] at h
  exact h


/-! ## The `hready` and the frame -/
/-- The `hready` of `KitStp.stpPre_sp_K` at `IscVarWd.stS`. -/
theorem readyWd
    {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG IsaWitness.Release.Export.L6Retry.fullInventory
      IsaWitness.Release.Export.L6Retry.fullInventory IscVarWd.stS c acc) :
    ∀ s0 : State, (∃ sF drawn, ReachExec IscVarWd.stS sF s0 drawn 0xa99427e8#32) →
      btiFault { s0 with regs :=
        (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs) } = false ∧
      ((stpXWd).Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
        (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs →
        st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st
          (KitLdpPost.baseVal (stpXWd).Rn st.regs + Forms.LoadStore.StpPre.offset stpXWd)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpPre.tc stpXWd) D st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true false ∧
        isAligned (KitLdpPost.baseVal (stpXWd).Rn st.regs + Forms.LoadStore.StpPre.offset stpXWd)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 / 2) = true ∧
        inQuantity16
          (KitLdpPost.baseVal (stpXWd).Rn st.regs + Forms.LoadStore.StpPre.offset stpXWd)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.Export.L6Retry.formsOpen
  haveI := IsaWitness.Release.missingSysStep_inst
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hIn : InScope IscVarWd.stS IscVarWd.stS.regs._PC acc c := by cases H.tr <;> assumption
  have hnu := hnuWd hIn.cfg H.hacc
  intro s0 ⟨sF, drawn, reach⟩
  obtain ⟨-, -, -, -, hlse⟩ := SvebM1b.site_mem Forms.LoadStore.StpPre.form.seeIndex H reach
  refine ⟨SvebM1b.site_bti hS4 _ H reach IscVarWd.btype, (fun _ => by
    have hsp : (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs).SP_EL0 = 0#64 := by
      rw [show (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs).SP_EL0 =
        s0.regs.SP_EL0 from rfl, (reachSp hS4 H reach)]
      decide +kernel
    unfold IsaWitness.Forms.Impl.LdstKit.spBad
    rw [hsp]
    have h0 : (0#64 != ArmFull.Functions.Align_bits 0#64 16) = false := by decide +kernel
    rw [h0, Bool.and_false]), hlse,
    ?_⟩
  intro st D hr hm
  obtain ⟨-, -, hg⟩ := SvebM1b.site_view hCL hS4 H reach IscVarWd.readDescDisjoint hr hm
  have hoff : Forms.LoadStore.StpPre.offset stpXWd = 0x140#64 := by decide +kernel
  have hva : KitLdpPost.baseVal (stpXWd).Rn st.regs + Forms.LoadStore.StpPre.offset stpXWd =
      0x140#64 := by
    rw [hoff]
    have h31 : (stpXWd).Rn.toNat = 31 := by decide
    unfold KitLdpPost.baseVal
    simp only [h31, ite_true]
    rw [hr, show (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex
      s0.regs).SP_EL0 = s0.regs.SP_EL0 from rfl, reachSp hS4 H reach]
    decide +kernel
  have hd : IsaWitness.Forms.Impl.LdstKit.pbytes2 64 = 16 := rfl
  rw [hva, hd]
  exact ⟨WriteReadyView.store_writeReady hCL hS4 H reach hnu hr hm writableWd
    (by decide) (.inr (.inr (.inr (.inr rfl)))) (fun _ => .inr rfl) (by decide) _ D, by decide,
    by unfold Mem.Store.inQuantity16; decide +kernel⟩
/-- **Joint non-vacuity of `KitStp.stpPre_sp_K`**: at `IscVarWd.stS` a cycle of
`stp x8, x9, [sp, #0x140]!` exists, and the lemma applies to it (every hypothesis discharged). -/
theorem stpPreSp_frame (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ t, InstrCycle real IsaWitness.Release.Export.L6Retry.fullInventory IscVarWd.stS t ∧
      UserKeptV1 IscVarWd.stS.regs { t.regs with SP_EL0 := IscVarWd.stS.regs.SP_EL0 } ∧
      t.regs.SP_EL0 = IscVarWd.stS.regs.SP_EL0 + Forms.LoadStore.StpPre.offset stpXWd := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.Export.L6Retry.formsOpen
  haveI := IsaWitness.Release.missingSysStep_inst
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨c, acc, sF, t, B, -, hcyc, hfw⟩ := cycleWd real
  refine ⟨t, hcyc, ?_⟩
  have hst := IscVarWd.seeReset_stS
  have H := B.H
  rw [hst] at H
  have hcs := B.hcs
  have hWR := B.hWR
  have hRS := B.hRS
  rw [hst] at hcs hWR hRS
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hP : PrimNoSee := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
    IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
  have hend : ∀ (sX sExec sMid : State)
      (d : DecodedForm IsaWitness.Release.Export.L6Retry.fullInventory)
      (cs : Case d.witness.spec.Fields),
      ExecForm real IsaWitness.Release.Export.L6Retry.fullInventory 0xa99427e8#32 sX sExec d cs →
      (∃ sF drawn, ReachExec IscVarWd.stS sF sX drawn 0xa99427e8#32) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs := by
    intro sX sExec sMid d cs hform hr hmid
    obtain ⟨sF, drawn, hre⟩ := hr
    exact IsaWitness.Std.Cycle.InstrFrame.endAgree H hcs hWR hRS hcyc.1 hre hform hmid
  exact KitStp.stpPre_sp_K
    (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
      (V := IsaWitness.Release.Export.L6Retry.quiet)) rfl hCL hS4 hP
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl)
    (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl real) H hcyc IscVarWd.el
    0xa99427e8#32 hfw clsWd stpXWd (by decide +kernel) rfl (by decide +kernel)
    (by decide)
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (readyWd H) hend

end IsaWitness.Release.Export.IscStoreSp
