/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CT0T6
public import IsaWitness.Release.Export.CT0LdpCard
public import IsaWitness.Release.Export.CT0HundCard
public import IsaWitness.Release.Export.CT0NsCard

/-!
# `IsaWitness.Release.TwoRun.CT0T6Witness`: card-shaped labels for one word (D2122 T6 (3), W1)

The pieces of an `N = 1` instance of `CT0T6.ct0V_of_words` at the card's first word, the one at
the CT0 witness state's PC (`0x80`): `LDP x8, x11, [x1, #8]` (`CT0LdpCard.x0F`). The decode
label `DW` is the LDP card's start label (`CT0LdpCard.ldpWord_card`): `aluLab` over a card public
set, state invariant `(J ∧ LdpReadFacts) ∧ R` with `J := CT0LdpCard.JW ∧ CoreJ` (the card's
walk-base readiness plus the PMU instruction counter off and the nonsecure cycle configuration) and
`R := SEE = -1 ∧ WordCore`. The end label `EW` is the word's result label with the register
invariant relaxed to `True`. W1: the closure facts, the decode pair `hdec` and the decode's
normal run `hok`. Not a CT0 claim.
-/

@[expose] public section
namespace IsaWitness.Release.TwoRun.CT0T6Witness
open Sail ArmFull IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Leak
open IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Forms IsaWitness.Forms.TwoRun
open IsaWitness.Release.Export
open IsaWitness.Release.TwoRun.CT0T6 (WordCore)
set_option autoImplicit false

/-- The witness word: the card's word 0, `LDP x8, x11, [x1, #8]`. -/
noncomputable def wW : BitVec 32 :=
  Impl.Forms.LoadStore.LdpOffset.data.encode IsaWitness.Release.Export.CT0LdpCard.x0F

theorem wW_enc : IsaWitness.Release.Export.CT0LdpCard.LdpEnc wW
    IsaWitness.Release.Export.CT0LdpCard.x0F := by
  unfold wW; decide

/-- The end-label facts beyond the card's: PMU instruction counter off, nonsecure cycle. -/
def CoreJ (s : State) : Prop :=
  featureAt s.regs .FEAT_PMUv3_ICNTR = false ∧ NonSecureCycle s.regs

/-- The word's closure part. -/
def JX (s : State) : Prop := IsaWitness.Release.Export.CT0LdpCard.JW s ∧ CoreJ s

/-- The decode-start extras: `SEE = -1` and the word's core facts. -/
def RX (s : State) : Prop := Register.SEE.get s.regs = -1 ∧ WordCore wW s

section closure
open IsaWitness.Release.Export.CT0LdpCard

private theorem walk_toInt {r₁ r₂ : Regs} (h : CT0LdpCard.WalkNonPubEq r₁ r₂) :
    IsaWitness.Release.TwoRun.WalkNonPubEq r₁ r₂ :=
  let ⟨a, b, c, d, e, f, g, i, j, k, l, m, n, o, p⟩ := h
  ⟨a, b, c, d, e, f, g, i, j, k, l, m, n, o, p⟩

private theorem walk_ofInt {r₁ r₂ : Regs}
    (h : IsaWitness.Release.TwoRun.WalkNonPubEq r₁ r₂) :
    CT0LdpCard.WalkNonPubEq r₁ r₂ :=
  ⟨h.b64, h.vttbr, h.dbgprcr, h.dbgosdlr, h.gicc, h.spePend, h.speVal, h.gicAct, h.gicPend,
    h.dbgen, h.spiden, h.rlpiden, h.rtpiden, h.aes, h.ps⟩

private theorem jX_seeSet (v : Int) (s : State) (h : JX s) :
    JX { s with regs := Register.SEE.set v s.regs } :=
  ⟨⟨⟨CT0AluCard.debugOff_seeSet' v h.1.1.off, (CT0AluCard.userCtx_seeSet s v).2 h.1.1.user,
      ⟨h.1.1.cycle.1, h.1.1.cycle.2⟩, h.1.1.btt⟩,
    walk_ofInt (IsaWitness.Release.TwoRun.WalkNonPubFrame.walkNonPubEq_seeSet' s v
      (walk_toInt h.1.2.1)),
    h.1.2.2.1, (CT0AluCard.implParams_seeSet v s.regs).2 h.1.2.2.2.1,
    (CT0AluCard.census_seeSet v s.regs).2 h.1.2.2.2.2⟩,
    (IsaWitness.Release.TwoRun.featureAt_seeSet v s.regs _).trans h.2.1,
    CT0NsCard.nonSecure_seeSet v h.2.2⟩

private theorem jX_writeX64 (d : BitVec 5) (x : BitVec 64) (s : State) (h : JX s) :
    JX { s with regs := Impl.Forms.AddSubShift.writeX64 d x s.regs } := by
  have hoff := CT0AluCard.debugOff_writeX64' d x h.1.1.off
  have huser := (CT0AluCard.userCtx_writeX64 s d x).2 h.1.1.user
  have hw := IsaWitness.Release.TwoRun.WalkNonPubFrame.walkNonPubEq_writeX64' s d x
    (walk_toInt h.1.2.1)
  have hi := (CT0AluCard.implParams_writeX64 d x s.regs).2 h.1.2.2.2.1
  have hc := (CT0AluCard.census_writeX64 d x s.regs).2 h.1.2.2.2.2
  have hic := (IsaWitness.Release.TwoRun.featureAt_writeX64 d x s.regs .FEAT_PMUv3_ICNTR).trans
    h.2.1
  have hns := CT0NsCard.nonSecure_writeX64 d x h.2.2
  obtain ⟨g, hg⟩ := CT0AluCard.writeX64_eq d x s.regs
  have hb := h.1.2.2.1
  have hcy := h.1.1.cycle
  have hbt := h.1.1.btt
  rw [hg] at hoff huser hw hi hc hic hns
  show JX { s with regs := Impl.Forms.AddSubShift.writeX64 d x s.regs }
  rw [hg]
  exact ⟨⟨⟨hoff, huser, ⟨hcy.1, hcy.2⟩, hbt⟩, walk_ofInt hw, hb, hi, hc⟩, hic, hns⟩

private theorem jX_view (s t : State) (hr : t.regs = s.regs) (_ : CT0AluCard.ViewKeep s t)
    (h : JX s) : JX t := by
  have hs := stepReady_same_regs hr h.1.1
  unfold JX JW CoreJ
  rw [hr]
  exact ⟨⟨hs, h.1.2⟩, h.2⟩

theorem jX_core : LdpCoreInv LtbCt0Witness.regsK JX :=
  ⟨fun _ h => h.1.1.off, fun _ h => h.1.1.user, fun _ h => h.1.2.1, jX_view, jX_seeSet⟩

private theorem readyX (s : State) (h : JX s) (hr : RX s) :
    UserReady Impl.Forms.LoadStore.LdpOffset.form s :=
  have u := h.1.1.user
  ⟨u.el0, u.aarch64, u.aa64el0, (by rw [hr.1]; decide),
    (fun k hk => by cases hk), u.noAArch32Above, h.1.2.2.2.1, u.securityEncoding,
    h.1.2.2.2.2⟩

end closure

/-- The decode label. -/
def DW (pub : List Loc) (pubMem : Nat → Prop) : SLab :=
  ⟨aluLab pub pubMem,
    fun s => (JX s ∧ CT0LdpCard.LdpReadFacts pubMem CT0LdpCard.x0F s) ∧ RX s⟩

/-- The decode's end label (register invariant relaxed to `True`). -/
def EW (pub : List Loc) (pubMem : Nat → Prop) : SLab :=
  ⟨{ ((aluLab pub pubMem).drop (Impl.LdstKit.xFp CT0LdpCard.x0F.Rt)).drop
      (Impl.LdstKit.xFp CT0LdpCard.x0F.Rt2) with inv := fun _ => True },
    fun s => JX s ∧ CT0LdpCard.LdpReadFacts pubMem CT0LdpCard.x0F s⟩

variable {real : Type} [SailReal real] [SailReal.Laws real]

/-- **W1 `hdec`.** -/
theorem hdecW {pub : List Loc} {pubMem : Nat → Prop} (hf : Loc.field .FeatureImpl ∈ pub)
    (hpc : Loc.field ._PC ∈ pub)
    (hsubP : ∀ l ∈ IsaWitness.Release.TwoRun.cyclePubP, (∀ i, l ≠ .gpr i) → l ∈ pub)
    (higp : Loc.bBool .InGuardedPage ∈ pub)
    (hRn : ∀ hn : CT0LdpCard.x0F.Rn.toNat < 31,
      Loc.gpr ⟨CT0LdpCard.x0F.Rn.toNat, hn⟩ ∈ pub) :
    SPairM eraseValue (DW pub pubMem) (DW pub pubMem) (EW pub pubMem) Eq
      (__DecodeExecute (real := real) .__A64 wW : SailM Unit)
      (__DecodeExecute (real := real) .__A64 wW) := by
  have h := CT0LdpCard.ldpWord_card (real := real) (pubMem := pubMem) (R := RX) wW
    CT0LdpCard.x0F wW_enc hf hpc hsubP higp hRn jX_core (fun v s h => jX_writeX64 _ v s h)
    (fun v s h => jX_writeX64 _ v s h) readyX (fun _ h => h.1.2.2.1)
  refine SPairM.mono (S₀ := DW pub pubMem) (Se₁ := DW pub pubMem) (S₁ := EW pub pubMem)
    (fun _ _ h => h) (fun _ _ h => h) ?_ (fun _ _ h => h) h
  intro s s' h
  exact ⟨⟨h.1.regs, h.1.choice, h.1.occ, h.1.mem, trivial, trivial⟩, h.2.1, h.2.2⟩

/-- **W1 `hok`.** -/
theorem hokW {pub : List Loc} {pubMem : Nat → Prop} (s : State) (hs : (DW pub pubMem).sinv s) :
    ∃ t, (__DecodeExecute (real := real) .__A64 wW : SailM Unit) s = .ok () t :=
  CT0HundCard.ldpDecodeExecute_ok wW CT0LdpCard.x0F wW_enc hs.1.2 (readyX s hs.1.1 hs.2)
    hs.1.1.1.2.2.1 hs.1.1.1.1.off

/-! ### W2a: the single-state and label facts -/

theorem hcoreW {pub : List Loc} {pubMem : Nat → Prop} (s : State) (hs : (DW pub pubMem).sinv s) :
    WordCore wW s := hs.2.2

theorem hendW {pub : List Loc} {pubMem : Nat → Prop} (s : State) (hs : (EW pub pubMem).sinv s) :
    CT0T6.EndCore s :=
  ⟨hs.1.1.1.off, hs.1.1.1.user, hs.1.2.1, hs.1.2.2⟩

theorem hDinvW {pub : List Loc} {pubMem : Nat → Prop} (r : Regs) (h : r.PSTATE.BTYPE = 0#2) :
    (DW pub pubMem).lab.inv r := by
  intro s e
  have hb : s.regs.PSTATE.BTYPE = 0#2 := e ▸ h
  simp [btiFault, hb]

theorem hDlowW {pub : List Loc} {pubMem : Nat → Prop} (s s' : State)
    (h : Low (DW pub pubMem).lab s s') : Low (EW pub pubMem).lab s s' :=
  ⟨IsaWitness.Std.Cycle.InstrFrame.agree_sub
      (fun _ hl => (List.mem_filter.1 (List.mem_filter.1 hl).1).1) h.regs,
    h.choice, h.occ, h.mem, trivial, trivial⟩

private theorem walk_symm {a b : Regs} (h : IsaWitness.Release.TwoRun.WalkNonPubEq a b) :
    IsaWitness.Release.TwoRun.WalkNonPubEq b a :=
  ⟨fun reg hr => (h.b64 reg hr).symm, h.vttbr.symm, h.dbgprcr.symm, h.dbgosdlr.symm,
    h.gicc.symm, h.spePend.symm, h.speVal.symm, h.gicAct.symm, h.gicPend.symm, h.dbgen.symm,
    h.spiden.symm, h.rlpiden.symm, h.rtpiden.symm, h.aes.symm, h.ps.symm⟩

theorem hwalkW {pub : List Loc} {pubMem : Nat → Prop}
    (hsubP : ∀ l ∈ IsaWitness.Release.TwoRun.cyclePubP, (∀ i, l ≠ .gpr i) → l ∈ pub)
    (higp : Loc.bBool .InGuardedPage ∈ pub) (s s' : State) (h : SLow (DW pub pubMem) s s') :
    IsaWitness.ModelIface.Step.TwoRun.WalkCongr.WalkRegsEqHDE s.regs s'.regs :=
  IsaWitness.Release.TwoRun.walkRegsEqHDE_of_agree_debugOff h.1.regs
    (fun l hl hn => hsubP l (IsaWitness.Release.TwoRun.cyclePub_sub_P l hl) hn) higp
    (IsaWitness.Release.TwoRun.WalkNonPubFrame.walkNonPubEq_trans
      (walk_symm (walk_toInt h.2.1.1.1.1.2.1)) (walk_toInt h.2.2.1.1.1.2.1))
    h.2.1.1.1.1.1.off h.2.2.1.1.1.1.off

end IsaWitness.Release.TwoRun.CT0T6Witness
