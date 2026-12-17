/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CT0AluCard
public import IsaWitness.Release.TwoRun.LdpWordNs
public import IsaWitness.Release.TwoRun.LdpReadFacts
public import IsaWitness.Release.TwoRun.LdpReadFactsWitness
public import IsaWitness.Release.TwoRun.ViewKeepRead
public import IsaWitness.Release.TwoRun.AluWordWitness
public import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.ModelIface.Step.Export.RetWriteKeep
public import IsaWitness.Release.Export.SveV1Closed
public import IsaWitness.Release.TwoRun.WalkNonPubFrame
public import IsaWitness.Release.TwoRun.DecodeNoErrRetWitness

/-!
# `IsaWitness.Release.Export.CT0LdpCard`: the CT0 card's `LDP`-word interface (D2122, G2 (B))

Real declarations (the card gate attributes a constant to its declaring module, so `export`
aliases clear nothing) of what the CT0 card's four `LDP` words cite, beside `CT0AluCard` (whose
`ViewKeep`, frames and label lemmas the card uses for the `LDP` words too). The card states and
proves its `LDP` words over these and the card vocabulary only:

* `LdpEnc w x`: `w` encodes the signed-offset 64-bit `LDP` with fields `x`, with the static field
  facts the rule needs (`tc`, `sf`, no overlap, base not `SP`, both targets not the base);
  decidable, so the card checks it per word by `decide`.
* `LdpReadFacts pubMem x s`: the per-state facts of the word's paired read
  (`Release.TwoRun.LdpReadFacts.LdpReadFacts`).
* `WalkNonPubEq` (the fields of `Release.TwoRun.WalkNonPubEq` as a conjunction), `walkNonPub64`,
  `walkNonPubPS`; `ReadPAsAt` (every PA a read translates to satisfies `P`).
* `LdpCoreInv r₀ J`: the closure facts of the card's part `J` of the start label: `Debug.Off`,
  `Debug.UserCtx`, the walk base, a view frame (same registers, a `ViewKeep` change) and the `SEE`
  frame (a conjunction). The private `ldpStepInv_of` builds the internal record `LdpStepInv` of
  `J ∧ LdpReadFacts` from it, the `LdpReadFacts` frames supplied here.
* D2049 witnesses (D2189 C17): `ldpWord_card_witness`, `ldpWord_card_start`,
  `readPAs_keep_witness`, `stepReady_same_regs_witness`.
* `ldpWord_card` (E2 for the card): one `LDP` word's two-run relation from `LdpEnc`, the public
  set containing the non-register locations of `cyclePubP`, `FeatureImpl`, `PC`, `InGuardedPage`
  and the base register, `LdpCoreInv`, the `J` frames of the two target writes, readiness and
  `BTYPE = 0`. `ldpWord_spairNs` at `I := J ∧ LdpReadFacts`.
* `readPAs_keep`, `stepReady_same_regs`: the two view facts the card's `LtbCoreM` frame cites.
* At the CT0 witness state `LtbCt0Witness.stK`: `ldpReadFacts_stK` (word 0's `LdpReadFacts`) and
  `readyCfg_stK`.

D2049: `ldpWord_card`'s premises are met at the card (`CT0WLdpClose.o9bL_kc` discharges all of
them for the four words) and its start label holds on CT0's witness pair
(`CT0WLdpPairWitness.ct0_ldp_premises_witness'`); `ldpReadFacts_stK` and `readyCfg_stK` are the
model-side rows of that witness. Not a CT0 claim.
-/

@[expose] public section
namespace IsaWitness.Release.Export.CT0LdpCard
open Sail ArmFull
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms IsaWitness.Forms.TwoRun
set_option autoImplicit false

/-! ## The word -/

/-- `w` encodes the signed-offset 64-bit `LDP` with fields `x`, with the rule's static field
facts. -/
def LdpEnc (w : BitVec 32) (x : Impl.Forms.LoadStore.LdpOffset.Fields) : Prop :=
  w = Impl.Forms.LoadStore.LdpOffset.data.encode x ∧
  Impl.Forms.LoadStore.LdpOffset.tc x = true ∧ x.sf = 1#1 ∧
  Impl.Forms.LoadStore.LdpOffset.ovLDP x = false ∧ x.Rn.toNat ≠ 31 ∧ x.Rt ≠ x.Rn ∧
  x.Rt2 ≠ x.Rn

noncomputable instance (w : BitVec 32) (x : Impl.Forms.LoadStore.LdpOffset.Fields) :
    Decidable (LdpEnc w x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The per-state facts of an `LDP` word's paired read. -/
def LdpReadFacts (pubMem : Nat → Prop) (x : Impl.Forms.LoadStore.LdpOffset.Fields) (s : State) :
    Prop :=
  TwoRun.LdpReadFacts.LdpReadFacts pubMem x s

/-! ## The walk base -/

/-- The walk-read 64-bit registers that are not public. -/
def walkNonPub64 (reg : Bank_BitVec_64) : Bool := TwoRun.walkNonPub64 reg

/-- `PSTATE` with its public fields masked out. -/
def walkNonPubPS (p : ProcState) : ProcState := TwoRun.walkNonPubPS p

/-- The non-public walk registers agree (the fields of `Release.TwoRun.WalkNonPubEq`, as a
conjunction). -/
abbrev WalkNonPubEq (r₁ r₂ : Regs) : Prop :=
  (∀ reg, walkNonPub64 reg = true → r₁.bank_BitVec_64 reg = r₂.bank_BitVec_64 reg) ∧
  r₁.bank_BitVec_128 ._VTTBR_EL2 = r₂.bank_BitVec_128 ._VTTBR_EL2 ∧
  r₁.bank_BitVec_32 ._DBGPRCR = r₂.bank_BitVec_32 ._DBGPRCR ∧
  r₁.bank_BitVec_32 ._DBGOSDLR = r₂.bank_BitVec_32 ._DBGOSDLR ∧
  r₁.bank_BitVec_32 .GICC_CTLR = r₂.bank_BitVec_32 .GICC_CTLR ∧
  r₁.bank_Vector_Bool_32 .SPESampleCounterPending =
    r₂.bank_Vector_Bool_32 .SPESampleCounterPending ∧
  r₁.bank_Vector_Bool_32 .SPESampleCounterValid =
    r₂.bank_Vector_Bool_32 .SPESampleCounterValid ∧
  r₁.bank_Option_InterruptID .__GIC_Active = r₂.bank_Option_InterruptID .__GIC_Active ∧
  r₁.bank_Option_InterruptID .__GIC_Pending = r₂.bank_Option_InterruptID .__GIC_Pending ∧
  r₁.bank_Signal .DBGEN = r₂.bank_Signal .DBGEN ∧
  r₁.bank_Signal .SPIDEN = r₂.bank_Signal .SPIDEN ∧
  r₁.bank_Signal .RLPIDEN = r₂.bank_Signal .RLPIDEN ∧
  r₁.bank_Signal .RTPIDEN = r₂.bank_Signal .RTPIDEN ∧
  r₁.bank_Bool .__apply_effective_shareability =
    r₂.bank_Bool .__apply_effective_shareability ∧
  walkNonPubPS r₁.PSTATE = walkNonPubPS r₂.PSTATE

private theorem walkNonPubEq_toInt {r₁ r₂ : Regs} (h : WalkNonPubEq r₁ r₂) :
    TwoRun.WalkNonPubEq r₁ r₂ :=
  let ⟨a, b, c, d, e, f, g, i, j, k, l, m, n, o, p⟩ := h
  ⟨a, b, c, d, e, f, g, i, j, k, l, m, n, o, p⟩

private theorem walkNonPubEq_ofInt {r₁ r₂ : Regs} (h : TwoRun.WalkNonPubEq r₁ r₂) :
    WalkNonPubEq r₁ r₂ :=
  ⟨h.b64, h.vttbr, h.dbgprcr, h.dbgosdlr, h.gicc, h.spePend, h.speVal, h.gicAct, h.gicPend,
    h.dbgen, h.spiden, h.rlpiden, h.rtpiden, h.aes, h.ps⟩

theorem walkNonPubEq_iff {r₁ r₂ : Regs} :
    WalkNonPubEq r₁ r₂ ↔ TwoRun.WalkNonPubEq r₁ r₂ :=
  ⟨walkNonPubEq_toInt, walkNonPubEq_ofInt⟩

/-! ## View facts the card's frame cites -/

/-- Every PA a read of `y` translates to at `s` satisfies `P`. -/
def ReadPAsAt (s : State) (y : BitVec 64) (P : Nat → Prop) : Prop :=
  ∀ c, Translate.cfgAt s y = some c → ∀ pa u, Translate.okResult (Translate.translate c
    (Translate.memOf s) { fetch := false, read := true, write := false, aligned := true } y) =
      some (pa, u) → P pa

/-- Read translations kept by a `ViewKeep` change: a read PA property moves along it. -/
theorem readPAs_keep {s t : State} (hv : CT0AluCard.ViewKeep s t) {y : BitVec 64}
    {P : Nat → Prop} (h : ReadPAsAt s y P) : ReadPAsAt t y P :=
  TwoRun.ViewKeepRead.readPAs_keep hv.toInt h

/-- Readiness depends only on the registers. -/
theorem stepReady_same_regs {s t : State} (hr : t.regs = s.regs) (h : UserView.StepReady s) :
    UserView.StepReady t :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  IsaWitness.Export.RetWriteKeep.stepReady_same_regs hr h

/-! ## The closure record -/

/-- The closure facts of the card's part `J` of an `LDP` word's start label: `Debug.Off`,
`Debug.UserCtx`, the walk base, the view frame and the `SEE` frame. -/
abbrev LdpCoreInv (r₀ : Regs) (J : State → Prop) : Prop :=
  (∀ s, J s → Debug.Off s) ∧ (∀ s, J s → Debug.UserCtx s) ∧
  (∀ s, J s → WalkNonPubEq r₀ s.regs) ∧
  (∀ s t, t.regs = s.regs → CT0AluCard.ViewKeep s t → J s → J t) ∧
  (∀ (v : Int) s, J s → J { s with regs := Register.SEE.set v s.regs })

section Closed
open IsaWitness.Release.Export
attribute [local instance] SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] SveV1Closed.step_StepFacts

/-- The internal record of `J ∧ LdpReadFacts`. -/
private theorem ldpStepInv_of {pubMem : Nat → Prop} {r₀ : Regs} {J : State → Prop}
    {x : Impl.Forms.LoadStore.LdpOffset.Fields} (hJ : LdpCoreInv r₀ J) :
    TwoRun.LdpWord.LdpStepInv pubMem r₀ (fun s => J s ∧ LdpReadFacts pubMem x s) :=
  have off := hJ.1
  have user := hJ.2.1
  have walk := hJ.2.2.1
  have view := hJ.2.2.2.1
  have see := hJ.2.2.2.2
  { loadReady := fun _ h => h.2.1.1
    accRegs := fun _ h => h.2.1.2.1
    noSPE := fun s h => (off s h.1).speIdle
    debugOff := fun s h => off s h.1
    walkBase := fun s h => walkNonPubEq_toInt (walk s h.1)
    sameRegs := fun s t hr hm h => ⟨view s t hr (CT0AluCard.viewKeep_sameRegs hr hm) h.1,
      TwoRun.LdpReadFacts.ldpReadFacts_regs_mem hr hm
        (TwoRun.LdpReadFacts.bigEndPre_of_userCtx (user s h.1)) h.2⟩
    leafUpdate := fun s _ _ _ _ h hc hw halt =>
      ⟨view s _ rfl
        (CT0AluCard.ViewKeep.ofInt (TwoRun.ViewKeep.viewKeep_leafUpdate hc halt h.2.2.2.1)) h.1,
        TwoRun.LdpReadFacts.ldpReadFacts_leafUpdate hc hw halt
          (TwoRun.LdpReadFacts.bigEndPre_of_userCtx (user s h.1)) h.2⟩
    occ := fun s _ h => ⟨view s _ rfl (CT0AluCard.viewKeep_sameRegs rfl rfl) h.1,
      TwoRun.LdpReadFacts.ldpReadFacts_regs_mem (s := s) rfl rfl
        (TwoRun.LdpReadFacts.bigEndPre_of_userCtx (user s h.1)) h.2⟩
    see := fun s h => ⟨see _ s h.1, TwoRun.LdpReadFacts.ldpReadFacts_seeSet _ h.2⟩ }

/-! ## At the CT0 witness state -/

/-- Word 0 (`LDP x8, x11, [x1, #8]`) reads its pair at `stK k` (VA `0x48`, from `stK`'s own
`x1`). -/
theorem ldpReadFacts_stK (k : Bool) :
    LdpReadFacts (fun p => ¬ LtbCt0Witness.secK p) ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩
      (LtbCt0Witness.stK k) :=
  TwoRun.LdpReadFactsWitness.ldpReadFacts_stK k

/-- `ReadyCfg` at `stK k`. -/
theorem readyCfg_stK (k : Bool) :
    ImplementationParametersWellFormed (LtbCt0Witness.stK k).regs ∧
      CensusReady (LtbCt0Witness.stK k).regs :=
  have b := TwoRun.AluWordWitness.aluBase_stK k
  ⟨b.2.2.2.1, b.2.2.2.2⟩

/-! ## E2 for the card -/

private theorem sysNs_sub :
    ∀ l ∈ sysReadsNs, l ∈ TwoRun.cyclePubE ∧ ∀ i, l ≠ Loc.gpr i := by
  intro l hl
  exact ⟨by revert l hl; decide, by revert l hl; decide⟩

private theorem ctl_sub :
    ∀ l ∈ ArchFacts.translationControlLocs,
      l ∈ TwoRun.cyclePubE ∧ ∀ i, l ≠ Loc.gpr i := by
  intro l hl
  refine ⟨TwoRun.cyclePub_sub_E l ?_, ?_⟩
  · unfold TwoRun.cyclePub
    exact List.mem_append_right _ hl
  · intro i h
    subst h
    revert hl
    revert i
    decide

variable {real : Type} [SailReal real]

/-- **E2 for the card**: one signed-offset `LDP` word's two-run relation, at the start label
`J ∧ LdpReadFacts` (plus `R`), from its encoding facts, the public set, the closure facts of `J`,
`J`'s frames of the two target writes, readiness and `BTYPE = 0`. -/
theorem ldpWord_card {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs} {J R : State → Prop}
    (w : BitVec 32) (x : Impl.Forms.LoadStore.LdpOffset.Fields) (hx : LdpEnc w x)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsubP : ∀ l ∈ TwoRun.cyclePubP, (∀ i, l ≠ .gpr i) → l ∈ pub)
    (higp : Loc.bBool .InGuardedPage ∈ pub)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub)
    (hJ : LdpCoreInv r₀ J)
    (hY1 : ∀ v s, J s → J { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt v s.regs })
    (hY2 : ∀ v s, J s → J { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt2 v s.regs })
    (hready : ∀ s, J s → R s → UserReady Impl.Forms.LoadStore.LdpOffset.form s)
    (hbt : ∀ s, J s → s.regs.PSTATE.BTYPE = 0#2) :
    SPairM Leak.eraseValue
      ⟨aluLab pub pubMem, fun s => (J s ∧ LdpReadFacts pubMem x s) ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => (J s ∧ LdpReadFacts pubMem x s) ∧ R s⟩
      (((⟨aluLab pub pubMem, fun s => J s ∧ LdpReadFacts pubMem x s⟩ : SLab).drop
        (Impl.LdstKit.xFp x.Rt)).drop (Impl.LdstKit.xFp x.Rt2)) Eq
      (__DecodeExecute (real := real) .__A64 w) (__DecodeExecute (real := real) .__A64 w) := by
  obtain ⟨rfl, htc, hsf, hne, hRn31, hn1, hn2⟩ := hx
  have hsub : ∀ l ∈ TwoRun.cyclePubE, (∀ i, l ≠ .gpr i) → l ∈ pub :=
    fun l hl hn => hsubP l (TwoRun.cyclePub_sub_P l hl) hn
  have hrule := TwoRun.LdpWordNs.ldpWord_spairNs (real := real) (R := R) hf hpc
    (fun l hl => hsub l (sysNs_sub l hl).1 (sysNs_sub l hl).2)
    (fun l hl => hsub l (ctl_sub l hl).1 (ctl_sub l hl).2) hsub higp
    (ldpStepInv_of (pubMem := pubMem) (x := x) hJ) x hsf hne hRn31 hRn
    (fun v s h => ⟨hY1 v s h.1, TwoRun.LdpReadFacts.ldpReadFacts_writeX64 _ v hn1
      (TwoRun.LdpReadFacts.bigEndPre_of_userCtx (hJ.2.1 s h.1)) h.2⟩)
    (fun v s h => ⟨hY2 v s h.1, TwoRun.LdpReadFacts.ldpReadFacts_writeX64 _ v hn2
      (TwoRun.LdpReadFacts.bigEndPre_of_userCtx (hJ.2.1 s h.1)) h.2⟩)
    (fun s h => by
      have := h.2.1.2.2
      rw [htc]; exact this)
    (fun s h hr => hready s h.1 hr)
    (fun s h _ => TwoRun.btiFault_of_btype (hbt s h.1) _ rfl)
    (fun s h _ => h.2.2.2.2.1)
    (fun s h _ => TwoRun.LdpReadFacts.ldpReadFacts_hcall h.2)
  rw [show Leak.eraseValue = IsaWitness.Std.Grades.gradeEraseValue from
    funext TwoRun.eraseValue_eq_gradeEraseValue]
  exact hrule

/-! ## D2049 witnesses (D2189 C17)

The joint hypotheses of `ldpWord_card` at a concrete instance: word 0 (`LDP x8, x11, [x1, #8]`),
the public set `cyclePubP ++ [InGuardedPage, x1]` (`pubW`), `J := JW` (readiness, walk base
`regsK`, `BTYPE = 0`, `ReadyCfg`) and `R := SEE = -1`, `real := Rat`; `ldpWord_card_start`: the
start label `(JW ∧ LdpReadFacts) ∧ RW` holds at the CT0 witness state `stK true`. -/

/-- The witness public set. -/
noncomputable def pubW : List Loc :=
  TwoRun.cyclePubP ++ [Loc.bBool .InGuardedPage, Loc.gpr ⟨1, by decide⟩]

/-- Word 0's fields. -/
def x0F : Impl.Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩

/-- The witness `J`. -/
def JW (s : State) : Prop :=
  UserView.StepReady s ∧ WalkNonPubEq LtbCt0Witness.regsK s.regs ∧
  s.regs.PSTATE.BTYPE = 0#2 ∧ ImplementationParametersWellFormed s.regs ∧ CensusReady s.regs

/-- The witness `R`. -/
def RW (s : State) : Prop := Register.SEE.get s.regs = -1

private theorem jW_seeSet (v : Int) (s : State) (h : JW s) :
    JW { s with regs := Register.SEE.set v s.regs } :=
  ⟨⟨CT0AluCard.debugOff_seeSet' v h.1.off, (CT0AluCard.userCtx_seeSet s v).2 h.1.user,
      ⟨h.1.cycle.1, h.1.cycle.2⟩, h.1.btt⟩,
    walkNonPubEq_ofInt (TwoRun.WalkNonPubFrame.walkNonPubEq_seeSet' s v
      (walkNonPubEq_toInt h.2.1)),
    h.2.2.1, (CT0AluCard.implParams_seeSet v s.regs).2 h.2.2.2.1,
    (CT0AluCard.census_seeSet v s.regs).2 h.2.2.2.2⟩

private theorem jW_writeX64 (d : BitVec 5) (x : BitVec 64) (s : State) (h : JW s) :
    JW { s with regs := Impl.Forms.AddSubShift.writeX64 d x s.regs } := by
  have hoff := CT0AluCard.debugOff_writeX64' d x h.1.off
  have huser := (CT0AluCard.userCtx_writeX64 s d x).2 h.1.user
  have hw := TwoRun.WalkNonPubFrame.walkNonPubEq_writeX64' s d x (walkNonPubEq_toInt h.2.1)
  have hi := (CT0AluCard.implParams_writeX64 d x s.regs).2 h.2.2.2.1
  have hc := (CT0AluCard.census_writeX64 d x s.regs).2 h.2.2.2.2
  obtain ⟨g, hg⟩ := CT0AluCard.writeX64_eq d x s.regs
  have hb := h.2.2.1
  have hcy := h.1.cycle
  have hbt := h.1.btt
  rw [hg] at hoff huser hw hi hc
  show JW { s with regs := Impl.Forms.AddSubShift.writeX64 d x s.regs }
  rw [hg]
  exact ⟨⟨hoff, huser, ⟨hcy.1, hcy.2⟩, hbt⟩, walkNonPubEq_ofInt hw, hb, hi, hc⟩

private theorem jW_view (s t : State) (hr : t.regs = s.regs) (_ : CT0AluCard.ViewKeep s t)
    (h : JW s) : JW t := by
  have hs := stepReady_same_regs hr h.1
  unfold JW
  rw [hr]
  exact ⟨hs, h.2⟩

private theorem coreW : LdpCoreInv LtbCt0Witness.regsK JW :=
  ⟨fun _ h => h.1.off, fun _ h => h.1.user, fun _ h => h.2.1, jW_view, jW_seeSet⟩

private theorem jW_stK (k : Bool) : JW (LtbCt0Witness.stK k) :=
  have r := TwoRun.retDecodeNoErr_nonvacuous k
  ⟨r.2.1, walkNonPubEq_ofInt (TwoRun.WalkNonPubFrame.walkNonPubEq_refl _), r.2.2.1,
    readyCfg_stK k⟩

private theorem hfl : Impl.Forms.LoadStore.LdpOffset.form.seeFloor = none := rfl

private theorem readyW (s : State) (h : JW s) (hr : RW s) :
    UserReady Impl.Forms.LoadStore.LdpOffset.form s :=
  have u := h.1.user
  ⟨u.el0, u.aarch64, u.aa64el0, (by unfold RW at hr; rw [hr]; decide),
    (fun k hk => by rw [hfl] at hk; cases hk), u.noAArch32Above, h.2.2.2.1, u.securityEncoding,
    h.2.2.2.2⟩

/-- A witness-only `SailReal` carrier on core `Rat` operations (`sqrt?` always `none`); no
claim is stated at it. `ldpWord_card` is generic in the carrier and its hypotheses do not
involve reals, so any instance serves the existential witness. -/
@[instance_reducible] private def ratReal : SailReal Rat where
  ofInt n := (n : Rat)
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  floor := Rat.floor
  le a b := decide (a ≤ b)
  lt a b := decide (a < b)
  beq a b := decide (a = b)
  sqrt? _ := none

/-- **D2049 witness of `ldpWord_card`**: its hypotheses hold together at a concrete instance. -/
theorem ldpWord_card_witness :
    ∃ (real : Type) (_ : SailReal real) (pub : List Loc) (_pubMem : Nat → Prop) (r₀ : Regs)
      (J R : State → Prop) (w : BitVec 32) (x : Impl.Forms.LoadStore.LdpOffset.Fields),
      LdpEnc w x ∧ Loc.field .FeatureImpl ∈ pub ∧ Loc.field ._PC ∈ pub ∧
      (∀ l ∈ TwoRun.cyclePubP, (∀ i, l ≠ .gpr i) → l ∈ pub) ∧
      Loc.bBool .InGuardedPage ∈ pub ∧
      (∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) ∧
      LdpCoreInv r₀ J ∧
      (∀ v s, J s → J { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt v s.regs }) ∧
      (∀ v s, J s → J { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt2 v s.regs }) ∧
      (∀ s, J s → R s → UserReady Impl.Forms.LoadStore.LdpOffset.form s) ∧
      (∀ s, J s → s.regs.PSTATE.BTYPE = 0#2) :=
  ⟨Rat, ratReal, pubW, fun p => ¬ LtbCt0Witness.secK p, LtbCt0Witness.regsK, JW, RW,
    Impl.Forms.LoadStore.LdpOffset.data.encode x0F, x0F, by decide,
    List.mem_append_left _ (by decide), List.mem_append_left _ (by decide),
    fun _ hl _ => List.mem_append_left _ hl, List.mem_append_right _ (by simp),
    fun _ => List.mem_append_right _ (by simp [x0F]), coreW,
    fun v s h => jW_writeX64 _ v s h, fun v s h => jW_writeX64 _ v s h, readyW,
    fun _ h => h.2.2.1⟩

/-- **The start label at the witness instance holds at `stK true`.** -/
theorem ldpWord_card_start :
    (JW (LtbCt0Witness.stK true) ∧
      LdpReadFacts (fun p => ¬ LtbCt0Witness.secK p) x0F (LtbCt0Witness.stK true)) ∧
    RW (LtbCt0Witness.stK true) := by
  refine ⟨⟨jW_stK true, ldpReadFacts_stK true⟩, ?_⟩
  unfold RW
  rw [LtbCt0Witness.regs_stK]
  decide +kernel

/-- **D2049 witness of `readPAs_keep`.** -/
theorem readPAs_keep_witness :
    ∃ (s t : State), CT0AluCard.ViewKeep s t ∧
      ∃ (y : BitVec 64) (P : Nat → Prop), ReadPAsAt s y P :=
  ⟨LtbCt0Witness.stK true, LtbCt0Witness.stK true, CT0AluCard.viewKeep_sameRegs rfl rfl, 0x48#64,
    fun _ => True, fun _ _ _ _ _ => trivial⟩

/-- **D2049 witness of `stepReady_same_regs`.** -/
theorem stepReady_same_regs_witness :
    ∃ (s t : State), t.regs = s.regs ∧ UserView.StepReady s :=
  ⟨LtbCt0Witness.stK true, LtbCt0Witness.stK true, rfl,
    (TwoRun.retDecodeNoErr_nonvacuous true).2.1⟩

end Closed

end IsaWitness.Release.Export.CT0LdpCard
