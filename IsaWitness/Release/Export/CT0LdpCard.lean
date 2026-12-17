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
* `WalkNonPubEq` (a structure with the fields of `Release.TwoRun.WalkNonPubEq`), `walkNonPub64`,
  `walkNonPubPS`.
* `LdpCoreInv r₀ J`: the closure facts of the card's part `J` of the start label: `Debug.Off`,
  `Debug.UserCtx`, the walk base, a view frame (same registers, a `ViewKeep` change) and the `SEE`
  frame. `ldpStepInv_of` builds the internal record `LdpStepInv` of `J ∧ LdpReadFacts` from it,
  the `LdpReadFacts` frames supplied here.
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

/-- The non-public walk registers agree. -/
structure WalkNonPubEq (r₁ r₂ : Regs) : Prop where
  b64 : ∀ reg, walkNonPub64 reg = true → r₁.bank_BitVec_64 reg = r₂.bank_BitVec_64 reg
  vttbr : r₁.bank_BitVec_128 ._VTTBR_EL2 = r₂.bank_BitVec_128 ._VTTBR_EL2
  dbgprcr : r₁.bank_BitVec_32 ._DBGPRCR = r₂.bank_BitVec_32 ._DBGPRCR
  dbgosdlr : r₁.bank_BitVec_32 ._DBGOSDLR = r₂.bank_BitVec_32 ._DBGOSDLR
  gicc : r₁.bank_BitVec_32 .GICC_CTLR = r₂.bank_BitVec_32 .GICC_CTLR
  spePend : r₁.bank_Vector_Bool_32 .SPESampleCounterPending =
    r₂.bank_Vector_Bool_32 .SPESampleCounterPending
  speVal : r₁.bank_Vector_Bool_32 .SPESampleCounterValid =
    r₂.bank_Vector_Bool_32 .SPESampleCounterValid
  gicAct : r₁.bank_Option_InterruptID .__GIC_Active = r₂.bank_Option_InterruptID .__GIC_Active
  gicPend : r₁.bank_Option_InterruptID .__GIC_Pending =
    r₂.bank_Option_InterruptID .__GIC_Pending
  dbgen : r₁.bank_Signal .DBGEN = r₂.bank_Signal .DBGEN
  spiden : r₁.bank_Signal .SPIDEN = r₂.bank_Signal .SPIDEN
  rlpiden : r₁.bank_Signal .RLPIDEN = r₂.bank_Signal .RLPIDEN
  rtpiden : r₁.bank_Signal .RTPIDEN = r₂.bank_Signal .RTPIDEN
  aes : r₁.bank_Bool .__apply_effective_shareability =
    r₂.bank_Bool .__apply_effective_shareability
  ps : walkNonPubPS r₁.PSTATE = walkNonPubPS r₂.PSTATE

/-- The internal record. -/
theorem WalkNonPubEq.toInt {r₁ r₂ : Regs} (h : WalkNonPubEq r₁ r₂) :
    TwoRun.WalkNonPubEq r₁ r₂ :=
  ⟨h.b64, h.vttbr, h.dbgprcr, h.dbgosdlr, h.gicc, h.spePend, h.speVal, h.gicAct, h.gicPend,
    h.dbgen, h.spiden, h.rlpiden, h.rtpiden, h.aes, h.ps⟩

/-- From the internal record. -/
theorem WalkNonPubEq.ofInt {r₁ r₂ : Regs} (h : TwoRun.WalkNonPubEq r₁ r₂) :
    WalkNonPubEq r₁ r₂ :=
  ⟨h.b64, h.vttbr, h.dbgprcr, h.dbgosdlr, h.gicc, h.spePend, h.speVal, h.gicAct, h.gicPend,
    h.dbgen, h.spiden, h.rlpiden, h.rtpiden, h.aes, h.ps⟩

theorem walkNonPubEq_iff {r₁ r₂ : Regs} :
    WalkNonPubEq r₁ r₂ ↔ TwoRun.WalkNonPubEq r₁ r₂ :=
  ⟨WalkNonPubEq.toInt, WalkNonPubEq.ofInt⟩

/-! ## View facts the card's frame cites -/

/-- Read translations kept by a `ViewKeep` change: a read PA property moves along it. -/
theorem readPAs_keep {s t : State} (hv : CT0AluCard.ViewKeep s t) {y : BitVec 64}
    {P : Nat → Prop}
    (h : ∀ c, Translate.cfgAt s y = some c → ∀ pa u, Translate.okResult (Translate.translate c
      (Translate.memOf s) { fetch := false, read := true, write := false, aligned := true } y) =
        some (pa, u) → P pa) :
    ∀ c, Translate.cfgAt t y = some c → ∀ pa u, Translate.okResult (Translate.translate c
      (Translate.memOf t) { fetch := false, read := true, write := false, aligned := true } y) =
        some (pa, u) → P pa :=
  TwoRun.ViewKeepRead.readPAs_keep hv.toInt h

/-- Readiness depends only on the registers. -/
theorem stepReady_same_regs {s t : State} (hr : t.regs = s.regs) (h : UserView.StepReady s) :
    UserView.StepReady t :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  IsaWitness.Export.RetWriteKeep.stepReady_same_regs hr h

/-! ## The closure record -/

/-- The closure facts of the card's part `J` of an `LDP` word's start label. -/
structure LdpCoreInv (r₀ : Regs) (J : State → Prop) : Prop where
  debugOff : ∀ s, J s → Debug.Off s
  userCtx : ∀ s, J s → Debug.UserCtx s
  walkBase : ∀ s, J s → WalkNonPubEq r₀ s.regs
  view : ∀ s t, t.regs = s.regs → CT0AluCard.ViewKeep s t → J s → J t
  see : ∀ (v : Int) s, J s → J { s with regs := Register.SEE.set v s.regs }

section Rec
variable [IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

/-- The internal record of `J ∧ LdpReadFacts`. -/
theorem ldpStepInv_of {pubMem : Nat → Prop} {r₀ : Regs} {J : State → Prop}
    {x : Impl.Forms.LoadStore.LdpOffset.Fields} (hJ : LdpCoreInv r₀ J) :
    TwoRun.LdpWord.LdpStepInv pubMem r₀ (fun s => J s ∧ LdpReadFacts pubMem x s) where
  loadReady _ h := h.2.1.1
  accRegs _ h := h.2.1.2.1
  noSPE s h := (hJ.debugOff s h.1).speIdle
  debugOff s h := hJ.debugOff s h.1
  walkBase s h := (hJ.walkBase s h.1).toInt
  sameRegs s t hr hm h := ⟨hJ.view s t hr (CT0AluCard.viewKeep_sameRegs hr hm) h.1,
    TwoRun.LdpReadFacts.ldpReadFacts_regs_mem hr hm
      (TwoRun.LdpReadFacts.bigEndPre_of_userCtx (hJ.userCtx s h.1)) h.2⟩
  leafUpdate s _ _ _ _ h hc hw halt :=
    ⟨hJ.view s _ rfl
      (CT0AluCard.ViewKeep.ofInt (TwoRun.ViewKeep.viewKeep_leafUpdate hc halt h.2.2.2.1)) h.1,
      TwoRun.LdpReadFacts.ldpReadFacts_leafUpdate hc hw halt
        (TwoRun.LdpReadFacts.bigEndPre_of_userCtx (hJ.userCtx s h.1)) h.2⟩
  occ s _ h := ⟨hJ.view s _ rfl (CT0AluCard.viewKeep_sameRegs rfl rfl) h.1,
    TwoRun.LdpReadFacts.ldpReadFacts_regs_mem (s := s) rfl rfl
      (TwoRun.LdpReadFacts.bigEndPre_of_userCtx (hJ.userCtx s h.1)) h.2⟩
  see s h := ⟨hJ.see _ s h.1, TwoRun.LdpReadFacts.ldpReadFacts_seeSet _ h.2⟩

end Rec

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

variable [IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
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
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨rfl, htc, hsf, hne, hRn31, hn1, hn2⟩ := hx
  have hsub : ∀ l ∈ TwoRun.cyclePubE, (∀ i, l ≠ .gpr i) → l ∈ pub :=
    fun l hl hn => hsubP l (TwoRun.cyclePub_sub_P l hl) hn
  have hrule := TwoRun.LdpWordNs.ldpWord_spairNs (real := real) (R := R) hf hpc
    (fun l hl => hsub l (sysNs_sub l hl).1 (sysNs_sub l hl).2)
    (fun l hl => hsub l (ctl_sub l hl).1 (ctl_sub l hl).2) hsub higp
    (ldpStepInv_of (pubMem := pubMem) (x := x) hJ) x hsf hne hRn31 hRn
    (fun v s h => ⟨hY1 v s h.1, TwoRun.LdpReadFacts.ldpReadFacts_writeX64 _ v hn1
      (TwoRun.LdpReadFacts.bigEndPre_of_userCtx (hJ.userCtx s h.1)) h.2⟩)
    (fun v s h => ⟨hY2 v s h.1, TwoRun.LdpReadFacts.ldpReadFacts_writeX64 _ v hn2
      (TwoRun.LdpReadFacts.bigEndPre_of_userCtx (hJ.userCtx s h.1)) h.2⟩)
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

end IsaWitness.Release.Export.CT0LdpCard
