"""Adds the `pairW` family to ldstu.tpl.json: the joint witnesses of `LineCert.Pair`
(`ready_pair`, `hprog_of_line`, `hup_of_line`). `ready_pair` is met at a REAL low pair (reviewer-2
MED-1): the CT0 card's entry `stK true` / `stK false`, whose memories differ in the secret limb
bytes (`LtbCt0Witness.limbs_differ`), low under `SvebKit16.labK` (public: the rebuild locations;
public memory `pubK`: every byte outside the two secret limbs). Both runs are at the one-word LDP
line's index 0; the line's site admits the pair the LDP really loads (secret-dependent), so
`Inv 0` holds at both runs from their own recorded entry premises (`LineCert.readyInit`)."""
import json, sys
P = sys.argv[1]
t = json.load(open(P))
t["pairW"] = r'''
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.CycleKeepsUserSplitPL
  IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CodeFetchView
  IsaWitness.Release IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.CardCycle
  IsaWitness.Release.Export.CardNoRetry
open IsaWitness.Std.TwoRun (Lab SLab SLow Low)
open IsaWitness.Release.Export.D2049.LineCertS3 (LineRunHyps w_line_run cb word0 static0 x0F)
open IsaWitness.Release.Export.LtbCt0Witness (stK regsK regs_stK seeReset_stK)

section Hyps
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  (real : Type) [SailReal real]

/-- `ready_pair`'s hypotheses, as the D2189 generator nests them. -/
abbrev ReadyPairHyps : Prop :=
  ∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32) (Site : Nat → State → Prop)
    (Regs : Nat → Vector (BitVec 64) 31 → Prop) (n : Nat) (base ret : BitVec 64)
    (Fin : State → Prop) (lab : Nat → Lab) (k : Nat), k < n ∧
  ∃ (s s' : State),
    SLow (LineCert.lineLab I hI (real := real) inv words Site Regs n base ret Fin lab k) s s'

/-- `hprog_of_line`'s hypotheses. -/
abbrev HprogHyps : Prop :=
  ∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32) (Site : Nat → State → Prop)
    (Regs : Nat → Vector (BitVec 64) 31 → Prop) (n : Nat) (base ret : BitVec 64)
    (Fin : State → Prop), ¬ InLine base n ret ∧
    (∀ k, k < n → ∀ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc → Site k u →
      FormRunOkAt real inv u (words k)) ∧
    (∀ k, k < n → NonRaiserWord (words k) = true) ∧
  ∃ (k : Nat), k < n ∧ ∃ (s : State),
    LineCert.lineSInv I hI (real := real) inv words Site Regs n base ret Fin k s

/-- `hup_of_line`'s hypotheses. -/
abbrev HupHyps : Prop :=
  ∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32) (Site : Nat → State → Prop)
    (Regs : Nat → Vector (BitVec 64) 31 → Prop) (n : Nat) (base ret : BitVec 64)
    (Fin : State → Prop), 0 < n ∧
    (∀ k : Nat, k + 1 < n →
      FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) (words k)) ∧
    (∀ k : Nat, k + 1 < n → (words k).extractLsb' 12 20 ≠ eretTop) ∧
    (∀ (k : Nat) (s t : State), k + 1 < n →
      LineCert.Inv I hI (real := real) inv words Site Regs k s → UserCycle real inv s t →
      ∃ e0 e1 e2 e3 : BitVec 8, CodeFetchView.codeWord e0 e1 e2 e3 = words (k + 1) ∧
        NextWordFacts inv (seeReset t) e0 e1 e2 e3) ∧
    (∀ (k : Nat) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      k + 1 < n → LineCert.Inv I hI (real := real) inv words Site Regs k s →
      UserCycle real inv s t → Start real inv t c acc (words (k + 1)) sF →
      (seeReset t).regs.PSTATE.BTYPE = 0#2 → Site (k + 1) (seeReset t)) ∧
    (∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) →
      LineCert.Inv I hI (real := real) inv words Site Regs k s → UserCycle real inv s t →
      t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Regs (k + 1) t.regs.gpr) ∧
    (∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) →
      LineCert.Inv I hI (real := real) inv words Site Regs (n - 1) s → UserCycle real inv s t →
      t.regs._PC = ret ∧ Fin t) ∧
    (∀ k u t, k < n → u.regs._PC = base + BitVec.ofNat 64 (4 * k) →
      LineCert.Inv I hI (real := real) inv words Site Regs k u → UserCycle real inv u t →
      QuietPend u.regs → QuietPend t.regs) ∧
  ∃ (k : Nat), k < n ∧ ∃ (s t : State),
    LineCert.lineSInv I hI (real := real) inv words Site Regs n base ret Fin k s ∧
      UserCycle real inv s t
end Hyps

private theorem mono {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    {I : IsaWitness.Forms.Api.Instance Q V} {hI : I.data = IsaWitness.Forms.Export.data}
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V] {P P' : Prop} (f : P → P')
    (h : WithS3Facts I hI P) : WithS3Facts I hI P' := by
  iterate 30 (refine ⟨h.1, ?_⟩; replace h := h.2)
  exact f h

/-! ## The real pair: `stK true` / `stK false` (the secret limbs differ) -/

/-- The low limb word 0 (`LDP x8, x11, [x1, #8]`, VA `0x48`) really loads at `stK b`: the secret
byte at `0x48` (`LtbCt0Witness.secByte`), `0` at `true`, `1` at `false`. -/
abbrev loK (b : Bool) : BitVec 64 := if b then 0#64 else 1#64

/-- The pair's line site: word 0's LDP site, at the pair the run's memory holds. -/
abbrev siteK : Nat → State → Prop := fun _ u =>
  ∃ lo : BitVec 64, LineCert.siteLdp (IsaWitness.Release.Export.LtbWitness.cardWord 0) x0F lo 0 u

/-- The pair's line exit: X8 loaded with the run's low limb, X11 with zero, the rest kept. -/
abbrev finK : State → Prop := fun t =>
  ∃ lo : BitVec 64, t.regs.gpr = (regsK.gpr.setIfInBounds 8 lo).setIfInBounds 11 0

/-- The pair's labelling at every index: `SvebKit16.labK` (public registers: the rebuild
locations; public memory `pubK`: all but the two secret limbs). -/
abbrev labP : Nat → Lab := fun _ => IsaWitness.Release.Export.D2049.SvebKit16.labK

/-- The two runs really differ: the secret limb at PA `0x20008`. -/
theorem pair_differs : (stK true).mem.get? 0x20008 ≠ (stK false).mem.get? 0x20008 :=
  IsaWitness.Release.Export.LtbCt0Witness.limbs_differ

theorem pubK_nonconst : IsaWitness.Release.Export.D2049.SvebKit16.pubK 0 ∧
    ¬ IsaWitness.Release.Export.D2049.SvebKit16.pubK 0x20008 := by
  simp only [IsaWitness.Release.Export.D2049.SvebKit16.pubK,
    IsaWitness.Release.Export.LtbCt0Witness.secK]; omega

section Closed
attribute [local instance] missingSysValid modelFacts_ForArch modelFacts_Kit_Memory_Security
  arch_ArchFacts_Translate arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Fetch_FetchWord
  step_S3ExecSet step_S3ExecChain step_S3MemHelpers arch_S3Fetch modelFacts_Add_PairReads
  arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFull
  arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_WpDet
  arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_AFDB
  arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail
  arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchControl s3V2Top_Facts s3V2Top_Leaves
  arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose
  arch_ArchFacts_Exception_RestoreComposeMono modelFacts_Model_EndOfDecode
  arch_ArchFacts_Debug_Off_Pmu step_UserEndFrame modelFacts_Model_LocFrame_Restore step_S3Undef
  arch_S3ProfileOff arch_S3Interrupt step_S3SyncEnd step_StepFacts

private theorem codeAtK (b : Bool) : CodeFetchView.CodeAtPC (stK b) (stK b).regs._PC
    (cb 0) (cb 1) (cb 2) (cb 3) := by
  rw [regs_stK, IsaWitness.Release.Export.LtbCt0Witness.pc]
  unfold CodeFetchView.CodeAtPC
  have h := fun i (h0 : 0x80 ≤ i) (hi : i < 0x180) =>
    IsaWitness.Release.Export.LtbCt0Witness.codeByte_stK b i h0 hi
  have e1 : (0x80#64 : BitVec 64) + 1 = BitVec.ofNat 64 0x81 := by decide
  have e2 : (0x80#64 : BitVec 64) + 2 = BitVec.ofNat 64 0x82 := by decide
  have e3 : (0x80#64 : BitVec 64) + 3 = BitVec.ofNat 64 0x83 := by decide
  rw [e1, e2, e3]
  exact ⟨(h 0x80 (by omega) (by omega)).1, (h 0x81 (by omega) (by omega)).1,
    (h 0x82 (by omega) (by omega)).1, (h 0x83 (by omega) (by omega)).1,
    (h 0x80 (by omega) (by omega)).2, (h 0x81 (by omega) (by omega)).2,
    (h 0x82 (by omega) (by omega)).2, (h 0x83 (by omega) (by omega)).2⟩

private theorem nextK (b : Bool) : NextWordFacts IsaWitness.Release.Export.L6Retry.fullInventory
    (seeReset (stK b)) (cb 0) (cb 1) (cb 2) (cb 3) := by
  rw [seeReset_stK]
  obtain ⟨hc, hl, hi, he, h3, hr⟩ := static0
  rw [← word0] at hc hl hi he h3 hr
  refine ⟨IsaWitness.Release.Export.LtbCt0Witness.cfg0_stK b, by
    rw [regs_stK,
      IsaWitness.Release.Export.LtbCt0Witness.pc]; decide, codeAtK b, ?_, hl, hi, he, h3, ?_⟩
  · revert hc
    cases classifyForm (CodeFetchView.codeWord (cb 0) (cb 1) (cb 2) (cb 3)) with
    | none => intro h; cases h
    | some k => intro h; exact ⟨k, rfl, h⟩
  · intro f0 f h0 h1
    rw [h0] at hr
    simp only [Option.all_some, h1] at hr
    exact hr

/-- Word 0's 16 bytes at `stK b` (VA `0x48`): the pair `(loK b, 0)`. -/
private theorem viewK (b : Bool) : LineCert.LdpView
    (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x0F.Rn (seeReset (stK b)).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x0F) (loK b) 0 (seeReset (stK b)) := by
  rw [seeReset_stK]
  have hva : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x0F.Rn (stK b).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x0F = 0x48#64 := by
    rw [regs_stK]; decide +kernel
  rw [hva]
  have key : ∀ i < 16,
      (0x48#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0x48 + i) := by
    decide
  have hb : ∀ i < 16, IsaWitness.Release.Export.LtbCt0Witness.secByte b (0x48 + i) =
      (IsaWitness.Release.Export.SvebM1b.pair16 (loK b) 0).extractLsb' (8 * i) 8 := by
    cases b <;> decide +kernel
  refine ⟨IsaWitness.Release.Export.LtbCt0Witness.readDescDisjoint_stK b, fun i hi => ?_,
    fun i hi => ?_, by decide⟩
  · rw [key i hi, IsaWitness.Release.Export.LtbCt0Witness.readByte_stK b _ (by omega), hb i hi]
  · rw [key i hi]; exact IsaWitness.Release.Export.LtbCt0Witness.normalLeaf_stK b _ (by omega)

private theorem btypeK (b : Bool) : (seeReset (stK b)).regs.PSTATE.BTYPE = 0#2 := by
  rw [seeReset_stK,
    regs_stK]; decide +kernel

/-- `Inv 0` of the pair's line at `stK b`, from `stK b`'s own recorded entry premises. -/
private theorem invK {real : Type} [SailReal real] [SailReal.Laws real] (b : Bool) :
    LineCert.Inv I0 hI0 (real := real) IsaWitness.Release.Export.L6Retry.fullInventory
      IsaWitness.Release.Export.LtbWitness.cardWord siteK
      IsaWitness.Release.Export.D2049.LineCertS3.regs1 0 (stK b) := by
  have hst := seeReset_stK b
  have hR : (stK b).regs.gpr = regsK.gpr := by rw [regs_stK]
  have hls : featureAt (seeReset (stK b)).regs .FEAT_LS64 = false := by
    rw [hst, regs_stK]; decide +kernel
  refine ⟨hR, LineCert.readyInit I0 hI0 _ _ _ (stK b)
      (by rw [hst]; exact IsaWitness.Release.Export.LtbCt0Witness.chip b)
      (by rw [hst]; exact IsaWitness.Release.Export.LtbCt0Witness.maintained b)
      (by rw [hst]; exact IsaWitness.Release.Export.LtbCt0Witness.entryRun b)
      (by rw [hst]; exact IsaWitness.Release.Export.LtbCt0Witness.cfgScope b)
      (by rw [hst]; exact IsaWitness.Release.Export.LtbCt0Witness.emu b)
      (by rw [hst]; exact IsaWitness.Release.Export.LtbCt0Witness.userP b)
      (fun h => absurd h (by rw [hls]; decide)) (fun _ _ h => h) word0 (nextK b)
      (fun _ _ _ B => ⟨loK b, ?_⟩) (btypeK b) ?_⟩
  · exact LineCert.siteLdp_of_view (inv := IsaWitness.Release.Export.L6Retry.fullInventory)
      IsaWitness.Release.Export.D2049.LineCertS3.cclF
      IsaWitness.Release.Export.D2049.LineCertS3.s4F x0F (loK b) 0 _ B.H (btypeK b) (viewK b)
  · rw [hst, regs_stK]; decide +kernel

/-- `lineSInv 0` at `stK b`: PC `0x80`, `Inv 0`, interrupts quiet. -/
private theorem sinvK {real : Type} [SailReal real] [SailReal.Laws real] (b : Bool) :
    LineCert.lineSInv I0 hI0 (real := real) IsaWitness.Release.Export.L6Retry.fullInventory
      IsaWitness.Release.Export.LtbWitness.cardWord siteK
      IsaWitness.Release.Export.D2049.LineCertS3.regs1 1 0x80#64 0x84#64 finK 0 (stK b) :=
  ⟨fun _ => ⟨by rw [regs_stK,
      IsaWitness.Release.Export.LtbCt0Witness.pc]; decide, invK b⟩,
    fun h => absurd (by decide) h, by
      rw [regs_stK]
      exact IsaWitness.Release.Export.LtbCt0Witness.quiet⟩

/-- The real pair is `SLow` under the line's label at index 0. -/
private theorem slowP {real : Type} [SailReal real] [SailReal.Laws real] :
    SLow (LineCert.lineLab I0 hI0 (real := real) IsaWitness.Release.Export.L6Retry.fullInventory
      IsaWitness.Release.Export.LtbWitness.cardWord siteK
      IsaWitness.Release.Export.D2049.LineCertS3.regs1 1 0x80#64 0x84#64 finK labP 0)
      (stK true) (stK false) :=
  ⟨IsaWitness.Release.Export.D2049.SvebKit16.lowK, sinvK true, sinvK false⟩

/-- **D2189 joint witness of `LineCert.ready_pair`**: the CT0 entry pair `stK true` /
`stK false` (secret limbs differ, `pair_differs`), low under `labK`, at index 0 of the one-word
LDP line whose site admits the pair each run really loads. -/
theorem w_ready_pair : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (IsaWitness.ModelIface.Arch.S3Interrupt.Facts ∧
      IsaWitness.ModelIface.Step.S3SyncEnd.Facts ∧ ReadyPairHyps I hI real) :=
  fun {real} _ _ => ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts
    ⟨arch_S3Interrupt, step_S3SyncEnd, IsaWitness.Release.Export.L6Retry.fullInventory,
      IsaWitness.Release.Export.LtbWitness.cardWord, siteK,
      IsaWitness.Release.Export.D2049.LineCertS3.regs1, 1, 0x80#64, 0x84#64, finK, labP, 0,
      by decide, stK true, stK false, slowP⟩⟩


/-! ## A1b: the entry lemmas at a REAL site (reviewer-2 OPEN rows of `D2049.LineCertS3`)

`LineCertS3`'s `w_readyInit`, `w_lineInit` and `w_ready_of_start` instantiate `Site` (and
`Regs`) with `True`. Here the same claims are met at `stK true` with `Site := siteK`, the one-word
LDP line's site, discharged from the run's own `Start` by `siteLdp_of_view` (as `invK`), and
`Regs := LineCertS3.regs1` (the entry registers `regsK`). -/

/-- The LDP site at index 0 from any `Start` at `stK b` (`siteLdp_of_view`, as in `invK`). -/
private theorem site0K {real : Type} [SailReal real] [SailReal.Laws real] (b : Bool)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real IsaWitness.Release.Export.L6Retry.fullInventory (stK b) c acc
      (IsaWitness.Release.Export.LtbWitness.cardWord 0) sF) :
    siteK 0 (seeReset (stK b)) :=
  ⟨loK b, LineCert.siteLdp_of_view (inv := IsaWitness.Release.Export.L6Retry.fullInventory)
    IsaWitness.Release.Export.D2049.LineCertS3.cclF
    IsaWitness.Release.Export.D2049.LineCertS3.s4F x0F (loK b) 0 _ B.H (btypeK b) (viewK b)⟩

private theorem btnK (b : Bool) : Register.BTypeNext.get (seeReset (stK b)).regs = 0#2 := by
  rw [seeReset_stK, regs_stK]; decide +kernel

/-- **D2189 joint witness of `LineCert.readyInit`** at `stK true`, `Site := siteK` (the LDP site,
not `True`). -/
theorem w_readyInit : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32)
      (Site : Nat → State → Prop) (s : State)
      (e0 e1 e2 e3 : BitVec 8),
      ChipPremises (seeReset s) ∧ OsMaintainedPremises (seeReset s) ∧ EntryRun (seeReset s) ∧
      CfgScope (seeReset s) ∧ ModelEmulatorOff (seeReset s) ∧
      IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s) ∧
      (featureAt (seeReset s).regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none) ∧
      (∀ (f : Form) (w : FormWitness f), inv f = some w →
        IsaWitness.Release.Export.L6Retry.fullInventory f = some w) ∧
      CodeFetchView.codeWord e0 e1 e2 e3 = words 0 ∧ NextWordFacts inv (seeReset s) e0 e1 e2 e3 ∧
      (∀ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
        Start real inv s c acc (words 0) sF → Site 0 (seeReset s)) ∧
      (seeReset s).regs.PSTATE.BTYPE = 0#2 ∧
      Register.BTypeNext.get (seeReset s).regs = 0#2) :=
  fun {real} _ _ => ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts
    ⟨IsaWitness.Release.Export.L6Retry.fullInventory,
      IsaWitness.Release.Export.LtbWitness.cardWord, siteK, stK true, cb 0, cb 1, cb 2, cb 3,
      by rw [seeReset_stK]; exact IsaWitness.Release.Export.LtbCt0Witness.chip true,
      by rw [seeReset_stK]; exact IsaWitness.Release.Export.LtbCt0Witness.maintained true,
      by rw [seeReset_stK]; exact IsaWitness.Release.Export.LtbCt0Witness.entryRun true,
      by rw [seeReset_stK]; exact IsaWitness.Release.Export.LtbCt0Witness.cfgScope true,
      by rw [seeReset_stK]; exact IsaWitness.Release.Export.LtbCt0Witness.emu true,
      by rw [seeReset_stK]; exact IsaWitness.Release.Export.LtbCt0Witness.userP true,
      fun h => absurd h (by rw [seeReset_stK, regs_stK]; decide +kernel), fun _ _ h => h,
      word0, nextK true, fun _ _ _ B => site0K (real := real) true B, btypeK true, btnK true⟩⟩

/-- **D2189 joint witness of `LineCert.lineInit`** at `stK true`, `Site := siteK` and
`Regs := LineCertS3.regs1` (the entry registers, not `True`). -/
theorem w_lineInit : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32)
      (Site : Nat → State → Prop) (Regs : Nat → Vector (BitVec 64) 31 → Prop) (s : State)
      (e0 e1 e2 e3 : BitVec 8),
      ChipPremises (seeReset s) ∧ OsMaintainedPremises (seeReset s) ∧ EntryRun (seeReset s) ∧
      CfgScope (seeReset s) ∧ ModelEmulatorOff (seeReset s) ∧
      IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s) ∧
      (featureAt (seeReset s).regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none) ∧
      (∀ (f : Form) (w : FormWitness f), inv f = some w →
        IsaWitness.Release.Export.L6Retry.fullInventory f = some w) ∧
      CodeFetchView.codeWord e0 e1 e2 e3 = words 0 ∧ NextWordFacts inv (seeReset s) e0 e1 e2 e3 ∧
      (∀ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
        Start real inv s c acc (words 0) sF → Site 0 (seeReset s)) ∧
      (seeReset s).regs.PSTATE.BTYPE = 0#2 ∧
      Register.BTypeNext.get (seeReset s).regs = 0#2 ∧ Regs 0 s.regs.gpr) :=
  fun {real} _ _ => ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts
    ⟨IsaWitness.Release.Export.L6Retry.fullInventory,
      IsaWitness.Release.Export.LtbWitness.cardWord, siteK,
      IsaWitness.Release.Export.D2049.LineCertS3.regs1, stK true, cb 0, cb 1, cb 2, cb 3,
      by rw [seeReset_stK]; exact IsaWitness.Release.Export.LtbCt0Witness.chip true,
      by rw [seeReset_stK]; exact IsaWitness.Release.Export.LtbCt0Witness.maintained true,
      by rw [seeReset_stK]; exact IsaWitness.Release.Export.LtbCt0Witness.entryRun true,
      by rw [seeReset_stK]; exact IsaWitness.Release.Export.LtbCt0Witness.cfgScope true,
      by rw [seeReset_stK]; exact IsaWitness.Release.Export.LtbCt0Witness.emu true,
      by rw [seeReset_stK]; exact IsaWitness.Release.Export.LtbCt0Witness.userP true,
      fun h => absurd h (by rw [seeReset_stK, regs_stK]; decide +kernel), fun _ _ h => h,
      word0, nextK true, fun _ _ _ B => site0K (real := real) true B, btypeK true, btnK true,
      by rw [regs_stK]⟩⟩

/-- **D2189 joint witness of `LineCert.ready_of_start`**: the entry `Start` at `stK true`, with
`Site := siteK` met from that `Start` (`siteLdp_of_view`), not `True`. -/
theorem w_ready_of_start : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32)
      (Site : Nat → State → Prop) (k : Nat) (t : State) (c : Translate.Cfg)
      (acc : AccessDescriptor) (sF : State) (e0 e1 e2 e3 : BitVec 8),
      Start real inv t c acc (CodeFetchView.codeWord e0 e1 e2 e3) sF ∧
      CodeFetchView.codeWord e0 e1 e2 e3 = words k ∧ NextWordFacts inv (seeReset t) e0 e1 e2 e3 ∧
      Site k (seeReset t) ∧ Register.BTypeNext.get (seeReset t).regs = 0#2 ∧
      (seeReset t).regs.PSTATE.BTYPE = 0#2) :=
  fun {real} _ _ =>
    let ⟨c, acc, sF, B⟩ := start_of_entry (real := real)
      (by rw [seeReset_stK]; exact IsaWitness.Release.Export.LtbCt0Witness.chip true)
      (by rw [seeReset_stK]; exact IsaWitness.Release.Export.LtbCt0Witness.maintained true)
      (by rw [seeReset_stK]; exact IsaWitness.Release.Export.LtbCt0Witness.entryRun true)
      (by rw [seeReset_stK]; exact IsaWitness.Release.Export.LtbCt0Witness.cfgScope true)
      (by rw [seeReset_stK]; exact IsaWitness.Release.Export.LtbCt0Witness.emu true)
      (by rw [seeReset_stK]; exact IsaWitness.Release.Export.LtbCt0Witness.userP true)
      (nextK true) (fun h => absurd h (by rw [seeReset_stK, regs_stK]; decide +kernel))
      (fun _ _ h => h)
    ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts
      ⟨IsaWitness.Release.Export.L6Retry.fullInventory,
        IsaWitness.Release.Export.LtbWitness.cardWord, siteK, 0, stK true, c, acc, sF,
        cb 0, cb 1, cb 2, cb 3, B, word0, nextK true, site0K (real := real) true (word0 ▸ B),
        btnK true, btypeK true⟩⟩

end Closed

/-- **D2189 joint witness of `LineCert.hprog_of_line`**: `w_line_run`'s line and start. -/
theorem w_hprog_of_line : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (IsaWitness.ModelIface.Arch.S3Interrupt.Facts ∧
      IsaWitness.ModelIface.Step.S3SyncEnd.Facts ∧ HprogHyps I hI real) := by
  intro real _ _
  obtain ⟨Q, V, I, hI, m, fa, hW⟩ := w_line_run (real := real)
  refine ⟨Q, V, I, hI, m, fa, mono (fun ⟨a, b, hL⟩ => ⟨a, b, ?_⟩) hW⟩
  obtain ⟨inv, words, Site, Regs, n, hn, base, ret, Fin, hout, harm, hnr, -, -, -, -, -, -, -,
    s, hpc, h0, hq⟩ := hL
  have hs : LineCert.lineSInv I hI (real := real) inv words Site Regs n base ret Fin 0 s := by
    refine ⟨fun _ => ⟨by rw [hpc]; simp, h0⟩, fun h => absurd hn h, hq⟩
  exact ⟨inv, words, Site, Regs, n, base, ret, Fin, hout, harm, hnr, 0, hn, s, hs⟩

/-- **D2189 joint witness of `LineCert.hup_of_line`**: `w_line_run`'s line, its start, and the
start's cycle (by `hprog_of_line`). -/
theorem w_hup_of_line : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (IsaWitness.ModelIface.Arch.S3Interrupt.Facts ∧
      IsaWitness.ModelIface.Step.S3SyncEnd.Facts ∧ HupHyps I hI real) := by
  intro real _ _
  obtain ⟨Q, V, I, hI, m, fa, hW⟩ := w_line_run (real := real)
  have hW' := hW
  refine ⟨Q, V, I, hI, m, fa, mono (fun ⟨a, b, hL⟩ => ⟨a, b, ?_⟩) hW⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19,
    f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, -⟩ := hW'
  obtain ⟨inv, words, Site, Regs, n, hn, base, ret, Fin, hout, harm, hnr, hav, hw, hN, hS, hregs,
    hlast, hkeep, s, hpc, h0, hq⟩ := hL
  have hs : LineCert.lineSInv I hI (real := real) inv words Site Regs n base ret Fin 0 s := by
    refine ⟨fun _ => ⟨by rw [hpc]; simp, h0⟩, fun h => absurd hn h, hq⟩
  obtain ⟨t, hc⟩ := LineCert.hprog_of_line I hI inv words Site Regs n base ret Fin hout harm hnr
    0 hn s hs
  exact ⟨inv, words, Site, Regs, n, base, ret, Fin, hn, hav, hw, hN, hS, hregs, hlast, hkeep, 0,
    hn, s, t, hs, hc⟩
'''
json.dump(t, open(P, "w"), indent=0)
print("pairW ok")
