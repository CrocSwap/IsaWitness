/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.AluWord
public import IsaWitness.Release.TwoRun.ViewKeep
public import IsaWitness.Release.TwoRun.CardFrameSame
public import IsaWitness.Release.TwoRun.CyclePubOK
public import IsaWitness.Release.TwoRun.RetOff

/-!
# `IsaWitness.Release.Export.CT0AluCard`: the CT0 card's ALU-word interface (D2122, G2 (B))

Real declarations (not `export` aliases: the card gate attributes a constant to its declaring
module) of what the CT0 card's ALU words and step-label closure records cite, so that one card
row covers them (boss 07:24Z, option (B)). Same names and statements as the internal originals,
which prove them:

* `ViewKeep` (a structure with the fields of `Release.TwoRun.ViewKeep.ViewKeep`; `viewKeep_iff`) and
  `viewKeep_sameRegs`, `viewKeep_seeSet`, `viewKeep_writeX64`; `memOf_congr` (the physical memory
  view depends only on `mem`).
* The single-run frames of a `SEE` write, an `X[d]` write and an unchanged-registers change:
  `debugOff_seeSet'`, `debugOff_writeX64'`, `debugOff_same`, `userCtx_seeSet`,
  `userCtx_writeX64`, `userCtx_same`, `writeX64_eq`, `implParams_seeSet`, `implParams_writeX64`,
  `census_seeSet`, `census_writeX64`.
* `AluStepInv` (the closure record of an ALU word, fields of `Release.TwoRun.AluWord.AluStepInv`;
  `aluStepInv_iff`)
  and `aluWord_{add,sub,and,bic,orn,orr,ubfm}` (E-alu): the decode pairing of one ALU/UBFM word.
* `spairM_mono`, `slab_le_refl`: the two structural label lemmas the card's rewiring uses.
* `cyclePubOK_filterP` (E-pub, D2190): every filter keeping the non-register locations of
  `cyclePubP ++ [InGuardedPage]` meets `CyclePubOK`.

Generic in labels, invariants, words and filters; no class binders but `SailReal`/`.Laws`.
Debt (reviewer-2): retire these copies for `export` aliases once the card gate reads aliases.
Not a CT0 claim.
-/

@[expose] public section
namespace IsaWitness.Release.Export.CT0AluCard
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms IsaWitness.Forms.TwoRun
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open IsaWitness.Release.Export.CodeFetchView (CodeAtPC)
set_option autoImplicit false

/-! ## Views kept by a single-run update -/

/-- The EL0 views (configuration, read and fetch translations, code bytes, normal leaves,
descriptor separation) are the same at `t` as at `s`. -/
structure ViewKeep (s t : State) : Prop where
  cfg : ∀ x, Translate.cfgAt t x = Translate.cfgAt s x
  readPA : ∀ x, Translate.el0ReadPA? t x = Translate.el0ReadPA? s x
  readByte : ∀ x, Translate.el0ReadByte? t x = Translate.el0ReadByte? s x
  code : ∀ (pc : BitVec 64) (b0 b1 b2 b3 : BitVec 8), CodeAtPC s pc b0 b1 b2 b3 →
    CodeAtPC t pc b0 b1 b2 b3
  leaf : ∀ x, NormalLeaf s x → NormalLeaf t x
  fetch : ∀ x, (Translate.el0FetchPA? s x).isSome → (Translate.el0FetchPA? t x).isSome
  sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint s →
    IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint t

/-- From the internal record (the RET word's frame gives one). -/
theorem ViewKeep.ofInt {s t : State} (h : TwoRun.ViewKeep.ViewKeep s t) : ViewKeep s t :=
  ⟨h.cfg, h.readPA, h.readByte, h.code, h.leaf, h.fetch, h.sep⟩

/-- To the internal record. -/
theorem ViewKeep.toInt {s t : State} (h : ViewKeep s t) : TwoRun.ViewKeep.ViewKeep s t :=
  ⟨h.cfg, h.readPA, h.readByte, h.code, h.leaf, h.fetch, h.sep⟩

/-- The copy and the internal record are equivalent, field by field (reviewer-2: no drift). -/
theorem viewKeep_iff {s t : State} : ViewKeep s t ↔ TwoRun.ViewKeep.ViewKeep s t :=
  ⟨ViewKeep.toInt, ViewKeep.ofInt⟩

/-- Registers and memory unchanged. -/
theorem viewKeep_sameRegs {s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem) :
    ViewKeep s t :=
  ViewKeep.ofInt (TwoRun.ViewKeep.viewKeep_sameRegs hr hm)

/-- A `SEE` write. -/
theorem viewKeep_seeSet (s : State) (v : Int) :
    ViewKeep s { s with regs := Register.SEE.set v s.regs } :=
  ViewKeep.ofInt (TwoRun.ViewKeep.viewKeep_seeSet s v)

/-- An `X[d]` write. -/
theorem viewKeep_writeX64 (s : State) (d : BitVec 5) (x : BitVec 64) :
    ViewKeep s { s with regs := Forms.Impl.Forms.AddSubShift.writeX64 d x s.regs } :=
  ViewKeep.ofInt (TwoRun.ViewKeep.viewKeep_writeX64 s d x)

/-- The physical memory view depends only on `mem`. -/
theorem memOf_congr {s t : State} (hm : t.mem = s.mem) : Translate.memOf t = Translate.memOf s := by
  unfold Translate.memOf; rw [hm]

/-! ## Single-run frames -/

theorem debugOff_seeSet' : type_of% @TwoRun.debugOff_seeSet' := @TwoRun.debugOff_seeSet'
theorem debugOff_writeX64' : type_of% @TwoRun.debugOff_writeX64' := @TwoRun.debugOff_writeX64'
theorem debugOff_same : type_of% @TwoRun.debugOff_same := @TwoRun.debugOff_same
theorem userCtx_seeSet : type_of% @TwoRun.userCtx_seeSet := @TwoRun.userCtx_seeSet
theorem userCtx_writeX64 : type_of% @TwoRun.userCtx_writeX64 := @TwoRun.userCtx_writeX64
theorem userCtx_same : type_of% @TwoRun.userCtx_same := @TwoRun.userCtx_same
theorem writeX64_eq : type_of% @TwoRun.writeX64_eq := @TwoRun.writeX64_eq
theorem implParams_seeSet : type_of% @TwoRun.implParams_seeSet := @TwoRun.implParams_seeSet
theorem implParams_writeX64 : type_of% @TwoRun.implParams_writeX64 := @TwoRun.implParams_writeX64
theorem census_seeSet : type_of% @TwoRun.census_seeSet := @TwoRun.census_seeSet
theorem census_writeX64 : type_of% @TwoRun.census_writeX64 := @TwoRun.census_writeX64

/-! ## Structural label lemmas -/

theorem spairM_mono : type_of% @SPairM.mono := @SPairM.mono
theorem slab_le_refl : type_of% @SLab.Le.refl := @SLab.Le.refl

/-! ## E-alu -/

/-- The closure record of an ALU word with destination `d` (single-run, relative; no pairs). -/
structure AluStepInv (I : State → Prop) (d : BitVec 5) : Prop where
  occ : SInvOccIndep I
  see : ∀ (v : Int) (s : State), I s → I { s with regs := Register.SEE.set v s.regs }
  wx : ∀ (v : BitVec 64) (s : State), I s →
    I { s with regs := Impl.Forms.AddSubShift.writeX64 d v s.regs }
  user : ∀ s, I s → Debug.UserCtx s
  off : ∀ s, I s → Debug.Off s
  btype : ∀ s, I s → s.regs.PSTATE.BTYPE = 0#2
  impl : ∀ s, I s → ImplementationParametersWellFormed s.regs
  census : ∀ s, I s → CensusReady s.regs

/-- The internal record. -/
theorem AluStepInv.toInt {I : State → Prop} {d : BitVec 5} (h : AluStepInv I d) :
    TwoRun.AluWord.AluStepInv I d :=
  ⟨h.occ, h.see, h.wx, h.user, h.off, h.btype, h.impl, h.census⟩

/-- From the internal record. -/
theorem AluStepInv.ofInt {I : State → Prop} {d : BitVec 5} (h : TwoRun.AluWord.AluStepInv I d) :
    AluStepInv I d :=
  ⟨h.occ, h.see, h.wx, h.user, h.off, h.btype, h.impl, h.census⟩

/-- The copy and the internal record are equivalent, field by field (reviewer-2: no drift). -/
theorem aluStepInv_iff {I : State → Prop} {d : BitVec 5} :
    AluStepInv I d ↔ TwoRun.AluWord.AluStepInv I d :=
  ⟨AluStepInv.toInt, AluStepInv.ofInt⟩

variable {real : Type} [SailReal real] [SailReal.Laws real]
variable {pub : List Loc} {pubMem : Nat → Prop} {R : State → Prop} {I : State → Prop}

/-- `ADD` word: the decode pairing from the closure record and `SEE = -1`. -/
theorem aluWord_add (x : Impl.Forms.AddSubShift.Fields)
    (hx : Impl.Forms.AddSubShift.bad x = false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Add.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Add.data.encode x)) :=
  TwoRun.AluWord.aluWord_add x hx hf hpc hI.toInt hR

/-- `SUB` word: the decode pairing from the closure record and `SEE = -1`. -/
theorem aluWord_sub (x : Impl.Forms.AddSubShift.Fields)
    (hx : Impl.Forms.AddSubShift.bad x = false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Sub.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Sub.data.encode x)) :=
  TwoRun.AluWord.aluWord_sub x hx hf hpc hI.toInt hR

/-- `AND` word: the decode pairing from the closure record and `SEE = -1`. -/
theorem aluWord_and (x : Impl.Forms.LogicalShift.And.Fields)
    (hx : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.And.operands x) =
      false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.And.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.And.data.encode x)) :=
  TwoRun.AluWord.aluWord_and x hx hf hpc hI.toInt hR

/-- `BIC` word: the decode pairing from the closure record and `SEE = -1`. -/
theorem aluWord_bic (x : Impl.Forms.LogicalShift.Bic.Fields)
    (hx : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Bic.operands x) =
      false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Bic.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Bic.data.encode x)) :=
  TwoRun.AluWord.aluWord_bic x hx hf hpc hI.toInt hR

/-- `ORN` word: the decode pairing from the closure record and `SEE = -1`. -/
theorem aluWord_orn (x : Impl.Forms.LogicalShift.Orn.Fields)
    (hx : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Orn.operands x) =
      false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Orn.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Orn.data.encode x)) :=
  TwoRun.AluWord.aluWord_orn x hx hf hpc hI.toInt hR

/-- `ORR` word: the decode pairing from the closure record and `SEE = -1`. -/
theorem aluWord_orr (x : Impl.Forms.LogicalShift.Orr.Fields)
    (hx : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Orr.operands x) =
      false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Orr.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Orr.data.encode x)) :=
  TwoRun.AluWord.aluWord_orr x hx hf hpc hI.toInt hR

/-- `UBFM` word: the decode pairing from the closure record and `SEE = -1`. -/
theorem aluWord_ubfm (x : Impl.Forms.MaskImmediate.Fields)
    (hw : Impl.Forms.Bitfield.wrongFields x = false)
    (hm : (Impl.Forms.Bitfield.masks x).isSome = true)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Bitfield.Ubfm.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Bitfield.Ubfm.data.encode x)) :=
  TwoRun.AluWord.aluWord_ubfm x hw hm hf hpc hI.toInt hR

/-! ## E-pub (D2190) -/

private theorem nongpr_reads :
    (∀ l ∈ IsaWitness.ModelIface.Step.TwoRun.endReads, ∀ i, l ≠ Loc.gpr i) ∧
    (∀ l ∈ IsaWitness.ModelIface.Step.TwoRun.ssReads, ∀ i, l ≠ Loc.gpr i) := by
  decide

/-- Every filter that keeps the non-register locations of `cyclePubP ++ [InGuardedPage]` gives a
public set meeting `CyclePubOK`. -/
theorem cyclePubOK_filterP (pf : Loc → Bool)
    (hpf : ∀ l, (∀ i, l ≠ Loc.gpr i) → pf l = true) :
    TwoRun.CyclePubOK ((TwoRun.cyclePubP ++ [Loc.bBool .InGuardedPage]).filter pf) := by
  have E : TwoRun.CyclePubOK TwoRun.cyclePubP := by
    obtain ⟨hno, hfpA, hamb, hcond, hrest, hvl, hfpE, hreads, hen, hss, -⟩ :=
      TwoRun.cyclePubP_joint
    exact ⟨hno, hfpA, hamb, hcond, hrest, hvl, hfpE, by decide, hreads, hen, hss⟩
  have src : ∀ {l}, l ∈ (TwoRun.cyclePubP ++ [Loc.bBool .InGuardedPage]).filter pf →
      l ∈ TwoRun.cyclePubP ∨ l = Loc.bBool .InGuardedPage := by
    intro l hl
    rcases List.mem_append.mp (List.mem_filter.mp hl).1 with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.mp h)
  have kp : ∀ {l}, l ∈ TwoRun.cyclePubP → (∀ i, l ≠ .gpr i) →
      l ∈ (TwoRun.cyclePubP ++ [Loc.bBool .InGuardedPage]).filter pf := fun hl hn =>
    List.mem_filter.mpr ⟨List.mem_append_left _ hl, hpf _ hn⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl; rcases src hl with h | rfl
    · exact E.no l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.fpA l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.amb l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.cond l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.rest l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.vlow l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.fpE l h
    · decide
  · exact kp E.pc (by intro i h; cases h)
  · intro l hl; exact kp (E.reads l hl) (nongpr_reads.1 l hl)
  · intro l hl; exact kp (E.en l hl) (nongpr_reads.2 l hl)
  · exact kp E.ss (by intro i h; cases h)

end IsaWitness.Release.Export.CT0AluCard
