/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleDecAluShiftR
public import IsaWitness.Release.TwoRun.DecodeNoErrAlu
public import IsaWitness.Release.TwoRun.DecodeNoErr
public import IsaWitness.Release.TwoRun.ReadyCfgFrame
public import IsaWitness.Release.TwoRun.FetchReadyFrame
public import IsaWitness.Release.TwoRun.CoreFrame
public import IsaWitness.ModelIface.Step.Export.TwoRunHaltedOff

/-! # `Release.TwoRun.AluWord`: an ALU word's decode pairing from one closure record (D2122 E-alu)

`AluStepInv I d` bundles what an ALU word's decode step needs of the start label's `I` part: `I`
kept by the step's three single-run updates (choice occurrences, any `SEE` write, any `X[d]` write)
and the per-state readiness facts (`Debug.UserCtx`, `Debug.Off`, `BTYPE = 0`, implementation
parameters, census). From it and `SEE = -1` at the start, `aluWord_<form>` gives the pairing of
`__DecodeExecute` of the encoded word: the per-form rules of `CycleDecAluShiftR` with `UserReady`,
the decode's no-error premise (`DecodeNoErrAlu`) and `haltedAt` discharged. `aluBase_stepInv`: the
readiness base alone is a record for every destination. -/

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms IsaWitness.Forms.TwoRun
namespace IsaWitness.Release.TwoRun.AluWord
set_option autoImplicit false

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

/-- The readiness base: exactly the record's per-state facts. -/
def AluBase (s : State) : Prop :=
  Debug.UserCtx s ∧ Debug.Off s ∧ s.regs.PSTATE.BTYPE = 0#2 ∧
    ImplementationParametersWellFormed s.regs ∧ CensusReady s.regs

/-- `Debug.Off` depends on registers, memory, tags and events only. -/
private theorem off_occ {s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem)
    (ht : t.tags = s.tags) (he : t.events = s.events) (h : Debug.Off s) : Debug.Off t :=
  have ans : ∀ {α : Type} {q : SailM α} {v : α}, Debug.Answers q s v → Debug.Answers q t v :=
    fun h u hu => h u ⟨hu.1.trans hr, hu.2.1.trans hm, hu.2.2.1.trans ht, hu.2.2.2.trans he⟩
  ⟨hr ▸ h.mdscr,
   ⟨let ⟨w, ha, h1, h2, h3⟩ := h.noHalt.edscr
    ⟨w, ans ha, h1, h2, h3⟩, ans h.noHalt.edeccr, hr ▸ h.noHalt.edecr⟩,
   ans h.speOff, hr ▸ h.speIdle, hr ▸ ans h.brbeOff⟩

/-- E-frame: the base is a closure record for every destination. -/
theorem aluBase_stepInv (d : BitVec 5) : AluStepInv AluBase d where
  occ s f h := let ⟨a, b, c, d, e, g⟩ := h.1
    ⟨⟨a, b, c, d, e, g⟩, off_occ (s := s)
      (t := { s with choiceOcc := f s.choiceOcc }) rfl rfl rfl rfl h.2.1, h.2.2⟩
  see v s h := ⟨(userCtx_seeSet s v).2 h.1, debugOff_seeSet' v h.2.1, h.2.2.1,
    (implParams_seeSet v s.regs).2 h.2.2.2.1, (census_seeSet v s.regs).2 h.2.2.2.2⟩
  wx v s h := by
    refine ⟨(userCtx_writeX64 s d v).2 h.1, debugOff_writeX64' d v h.2.1, ?_,
      (implParams_writeX64 d v s.regs).2 h.2.2.2.1, (census_writeX64 d v s.regs).2 h.2.2.2.2⟩
    obtain ⟨g, hg⟩ := writeX64_eq d v s.regs
    show (Impl.Forms.AddSubShift.writeX64 d v s.regs).PSTATE.BTYPE = 0#2
    rw [hg]; exact h.2.2.1
  user _ h := h.1
  off _ h := h.2.1
  btype _ h := h.2.2.1
  impl _ h := h.2.2.2.1
  census _ h := h.2.2.2.2

/-- Conjoining a part closed under the three updates keeps the record. -/
theorem AluStepInv.and {I J : State → Prop} {d : BitVec 5} (hI : AluStepInv I d)
    (occ : SInvOccIndep J)
    (see : ∀ (v : Int) (s : State), J s → J { s with regs := Register.SEE.set v s.regs })
    (wx : ∀ (v : BitVec 64) (s : State), J s →
      J { s with regs := Impl.Forms.AddSubShift.writeX64 d v s.regs }) :
    AluStepInv (fun s => I s ∧ J s) d where
  occ s f h := ⟨hI.occ s f h.1, occ s f h.2⟩
  see v s h := ⟨hI.see v s h.1, see v s h.2⟩
  wx v s h := ⟨hI.wx v s h.1, wx v s h.2⟩
  user s h := hI.user s h.1
  off s h := hI.off s h.1
  btype s h := hI.btype s h.1
  impl s h := hI.impl s h.1
  census s h := hI.census s h.1

variable {I : State → Prop} {d : BitVec 5}

/-- `UserReady` at a start state with `SEE = -1`, for a form with `seeIndex > -1` and no floor. -/
theorem AluStepInv.ready {f : Form} (hI : AluStepInv I d) (hlt : (-1 : Int) < f.seeIndex)
    (hfl : f.seeFloor = none) {s : State} (h : I s) (hs : Register.SEE.get s.regs = -1) :
    UserReady f s := by
  have u := hI.user s h
  exact ⟨u.el0, u.aarch64, u.aa64el0, hs ▸ hlt, fun k hk => (by rw [hfl] at hk; cases hk),
    u.noAArch32Above, hI.impl s h, u.securityEncoding, hI.census s h⟩

theorem AluStepInv.halt (hI : AluStepInv I d) : ∀ s, I s → haltedAt s.regs = false :=
  fun s h => IsaWitness.ModelIface.Step.Export.TwoRunHaltedOff.haltedAt_false_of_debugOff
    (hI.off s h)

variable {real : Type} [SailReal real] [SailReal.Laws real]
variable {pub : List Loc} {pubMem : Nat → Prop} {R : State → Prop}

/-- `ADD` word: the decode pairing from the closure record and `SEE = -1`. -/
theorem aluWord_add (x : Impl.Forms.AddSubShift.Fields)
    (hx : Impl.Forms.AddSubShift.bad x = false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Add.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Add.data.encode x)) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  exact addShift_decodeExecute_spairR (er := Leak.eraseValue) hf hpc hI.occ hI.halt x
    (fun s h => hI.see _ s h) (fun v s h => hI.wx v s h)
    (fun s h hr => hI.ready (by decide) rfl h (hR s hr))
    (fun pc s e t h hr he => by
      obtain ⟨t', ht⟩ := addShift_decode_ok x hx pc (hI.ready (by decide) rfl h (hR s hr))
        (btiFault_of_btype (hI.btype s h))
      rw [ht] at he; cases he)

/-- `SUB` word: the decode pairing from the closure record and `SEE = -1`. -/
theorem aluWord_sub (x : Impl.Forms.AddSubShift.Fields)
    (hx : Impl.Forms.AddSubShift.bad x = false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Sub.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Sub.data.encode x)) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  exact subShift_decodeExecute_spairR (er := Leak.eraseValue) hf hpc hI.occ hI.halt x
    (fun s h => hI.see _ s h) (fun v s h => hI.wx v s h)
    (fun s h hr => hI.ready (by decide) rfl h (hR s hr))
    (fun pc s e t h hr he => by
      obtain ⟨t', ht⟩ := subShift_decode_ok x hx pc (hI.ready (by decide) rfl h (hR s hr))
        (btiFault_of_btype (hI.btype s h))
      rw [ht] at he; cases he)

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
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.And.data.encode x)) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  exact andShift_decodeExecute_spairR (er := Leak.eraseValue) hf hpc hI.occ hI.halt x
    (fun s h => hI.see _ s h) (fun v s h => hI.wx v s h)
    (fun s h hr => hI.ready (by decide) rfl h (hR s hr))
    (fun pc s e t h hr he => by
      obtain ⟨t', ht⟩ := andShift_decode_ok x hx pc (hI.ready (by decide) rfl h (hR s hr))
        (btiFault_of_btype (hI.btype s h))
      rw [ht] at he; cases he)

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
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Bic.data.encode x)) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  exact bicShift_decodeExecute_spairR (er := Leak.eraseValue) hf hpc hI.occ hI.halt x
    (fun s h => hI.see _ s h) (fun v s h => hI.wx v s h)
    (fun s h hr => hI.ready (by decide) rfl h (hR s hr))
    (fun pc s e t h hr he => by
      obtain ⟨t', ht⟩ := bicShift_decode_ok x hx pc (hI.ready (by decide) rfl h (hR s hr))
        (btiFault_of_btype (hI.btype s h))
      rw [ht] at he; cases he)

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
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Orn.data.encode x)) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  exact ornShift_decodeExecute_spairR (er := Leak.eraseValue) hf hpc hI.occ hI.halt x
    (fun s h => hI.see _ s h) (fun v s h => hI.wx v s h)
    (fun s h hr => hI.ready (by decide) rfl h (hR s hr))
    (fun pc s e t h hr he => by
      obtain ⟨t', ht⟩ := ornShift_decode_ok x hx pc (hI.ready (by decide) rfl h (hR s hr))
        (btiFault_of_btype (hI.btype s h))
      rw [ht] at he; cases he)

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
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Orr.data.encode x)) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  exact orrShift_decodeExecute_spairR (er := Leak.eraseValue) hf hpc hI.occ hI.halt x
    (fun s h => hI.see _ s h) (fun v s h => hI.wx v s h)
    (fun s h hr => hI.ready (by decide) rfl h (hR s hr))
    (fun pc s e t h hr he => by
      obtain ⟨t', ht⟩ := orrShift_decode_ok x hx pc (hI.ready (by decide) rfl h (hR s hr))
        (btiFault_of_btype (hI.btype s h))
      rw [ht] at he; cases he)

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
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Bitfield.Ubfm.data.encode x)) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  exact ubfmShift_decodeExecute_spairR (er := Leak.eraseValue) hf hpc hI.occ hI.halt x
    (fun s h => hI.see _ s h) (fun v s h => hI.wx v s h)
    (fun s h hr => hI.ready (by decide) rfl h (hR s hr))
    (fun pc s e t h hr he => by
      obtain ⟨t', ht⟩ := ubfm_decode_ok x hw hm pc (hI.ready (by decide) rfl h (hR s hr))
        (btiFault_of_btype (hI.btype s h))
      rw [ht] at he; cases he)

end IsaWitness.Release.TwoRun.AluWord
