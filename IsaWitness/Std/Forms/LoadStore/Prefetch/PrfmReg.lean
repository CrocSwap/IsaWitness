/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubImm.Core
public import IsaWitness.Std.Base.Decode.LdstSegments
public import IsaWitness.Std.Kit.LoadStore.Prefetch
public import IsaWitness.Std.Base.Inventory
public import IsaWitness.Std.Forms.LoadStore.Prefetch.PrfmReg.Defs
import all IsaWitness.Std.Forms.LoadStore.Prefetch.PrfmReg.Defs

@[expose] public section

/-! PRFM (register): a prefetch at `X[n] + extend(X[m]) << shift`, observable only as draws.

The pattern reserves `Rt<4:3> = 11` (RPRFM): the route of SEE 661 tests it inverted, and the decode asserts it away.
`Fields` splits `Rt` into `rtHi`/`rtLo` and carries `rtHi ≠ 11`; the binding certifies each of the three remaining
cubes (`bindingAt`), the reserved-cube method of `Forms/VectorLogical/ImmediateBinding` (there with a guard against an
earlier route, here with a refinement inside the route). The pattern fixes `option<1> = 1`, so the undefined-extension
branch does not arise. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.LdstSegments
open IsaWitness.Std.LdstKit IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubImm (bit1_cases)
open IsaWitness.Std.Forms.AddSubExtend (kind)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.LoadStore.PrfmReg

private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = 0b11#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : (encode x).extractLsb' 22 2 = 0b10#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rm (x : Fields) : (encode x).extractLsb' 16 5 = x.Rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opt (x : Fields) : (encode x).extractLsb' 13 3 = x.opt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, Fields.opt, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_optHi (x : Fields) : (encode x).extractLsb' 15 1 = x.optHi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_optLo (x : Fields) : (encode x).extractLsb' 13 1 = x.optLo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_S (x : Fields) : (encode x).extractLsb' 12 1 = x.S := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rn (x : Fields) : (encode x).extractLsb' 5 5 = x.Rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt (x : Fields) : (encode x).extractLsb' 0 5 = x.Rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, Fields.Rt, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rtHi (x : Fields) : (encode x).extractLsb' 3 2 = x.rtHi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rtLo (x : Fields) : (encode x).extractLsb' 0 3 = x.rtLo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFE04C00#32 = 0xF8A04800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_Rm := field_Rm x; rw [h, field_Rm] at h_Rm
  have h_optHi := field_optHi x; rw [h, field_optHi] at h_optHi
  have h_optLo := field_optLo x; rw [h, field_optLo] at h_optLo
  have h_S := field_S x; rw [h, field_S] at h_S
  have h_Rn := field_Rn x; rw [h, field_Rn] at h_Rn
  have h_rtHi := field_rtHi x; rw [h, field_rtHi] at h_rtHi
  have h_rtLo := field_rtLo x; rw [h, field_rtLo] at h_rtLo
  cases x; cases y; simp_all

theorem encode_onto (w : BitVec 32) (h : w &&& form.mask = form.value)
    (reserved : ∀ c ∈ form.reserved, w &&& c.1 ≠ c.2) : ∃ x, encode x = w := by
  replace h : w &&& 0xFFE04C00#32 = 0xF8A04800#32 := h
  have hne : w.extractLsb' 3 2 ≠ 0b11#2 := by
    intro top
    apply reserved (0xFFE04C18#32, 0xF8A04818#32) (by decide)
    have mt : w &&& ((BitVec.allOnes 2).setWidth 32 <<< 3) = ((0b11#2).setWidth 32 <<< 3) := maskOfSlice top
    change w &&& (0xFFE04C00#32 ||| ((BitVec.allOnes 2).setWidth 32 <<< 3)) =
      (0xF8A04800#32 ||| ((0b11#2).setWidth 32 <<< 3))
    rw [BitVec.and_or_distrib_left, h, mt]
  refine ⟨⟨w.extractLsb' 16 5, w.extractLsb' 15 1, w.extractLsb' 13 1, w.extractLsb' 12 1, w.extractLsb' 5 5,
    w.extractLsb' 3 2, w.extractLsb' 0 3, hne⟩, ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

/-- The binding within one allowed cube `encode x &&& 0xFFE04C18 = v` (`Rt<4:3>` pinned). -/
private theorem bindingAt (x : Fields) (v : BitVec 32) (pinned : encode x &&& 0xFFE04C18#32 = v)
    (certificate : certifiedSegment catalog 6 0xFFE04C18#32 v none 661 = true) :
    Binding (encode x) 661
      (decode_prfm_reg_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm 0b10#2 0b11#2) := by
  constructor
  intro real _ pc s ready
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨13, by change 13 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 661) = some arm := by
    rfl
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 661 arm pinned
    (LdstRouting.restrictTop (encode_mask x) (by decide) (by decide)) lower (of_decide_eq_true ready) certificate winner
  rw [exactCall]
  change decode_prfm_reg_aarch64_instrs_memory_single_general_register
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 12 1)
    (Sail.BitVec.slice (encode x) 13 3) (Sail.BitVec.slice (encode x) 16 5)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 661 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_S, field_opt, field_Rm, field_opc, field_size]

private theorem binding (x : Fields) : Binding (encode x) 661
    (decode_prfm_reg_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm 0b10#2 0b11#2) := by
  rcases x with ⟨Rm, optHi, optLo, S, Rn, rtHi, rtLo, allowed⟩
  rcases IsaWitness.Std.Regime.bit2_cases rtHi with rfl | rfl | rfl | rfl
  · refine bindingAt _ 0xF8A04800#32 ?_ (by decide +kernel)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  · refine bindingAt _ 0xF8A04808#32 ?_ (by decide +kernel)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  · refine bindingAt _ 0xF8A04810#32 ?_ (by decide +kernel)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  · exact absurd rfl allowed

theorem shiftOf_le (x : Fields) : shiftOf x ≤ 4 := by
  unfold shiftOf
  split <;> omega

/-- The decode's RPRFM test reads `Rt<4:3>`, which is `rtHi`. -/
private theorem rtTop (c : BitVec 2) (lo : BitVec 3) : Sail.BitVec.extractLsb (c +++ lo) 4 3 = c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb, BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeExtend (opt : BitVec 3) :
    DecodeRegExtend opt = (pure (kind opt) : SailM ExtendType) := by
  funext s
  exact IsaWitness.Std.Forms.AddSubExtend.decodeKind_run opt s

private theorem decodeBody (x : Fields) (s : State) : ∃ sg,
    decode_prfm_reg_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm 0b10#2 0b11#2 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x sg)
        (bumpState 4568 (bumpState 4567 (bumpState 4566 s))) := by
  rcases x with ⟨Rm, optHi, optLo, S, Rn, rtHi, rtLo, allowed⟩
  rcases IsaWitness.Std.Regime.bit2_cases rtHi with rfl | rfl | rfl | rfl
  rotate_left 3
  · exact absurd rfl allowed
  all_goals
    rcases bit1_cases S with rfl | rfl <;>
    rcases bit1_cases optHi with rfl | rfl <;>
    rcases bit1_cases optLo with rfl | rfl <;>
    dsimp only [execBody, shiftOf, Fields.opt, Fields.Rt] <;>
    (refine ⟨?_, ?_⟩; rotate_left
     simp (config := {decide := true}) [
        decode_prfm_reg_aarch64_instrs_memory_single_general_register, Fields.Rt, Fields.opt, undefined_MemOp,
        decodeExtend, ArmFull.assert, PreSail.assert, rtTop,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, shiftOf,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)
  all_goals exact false

private theorem exec (x : Fields) (sg : Bool) (u : State) (hm : MemReady u) :
    execBody x sg u = (regPrefetchProg x.Rn x.Rm false).run u := by
  unfold execBody
  exact prefetchR_run 64 32 x.Rn x.Rm _ _ (shiftOf_le x) sg x.Rt.toNat false u hm

theorem decode_eq : EodCases.DecodeEq form encode D [4566, 4567, 4568] := by
  intro b real _ x pc s ready hb
  obtain ⟨sg, hd⟩ := decodeBody x { s with regs := Register.SEE.set 661 s.regs }
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4566, 4567, 4568] (memReady_of ready)
  simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D]
  exact EodCases.eod_bind b _ _ _ hb hm.nRW hm.aa64el0 (exec x sg _ hm)

noncomputable def spec : FormSpec form :=
  EodCases.spec D [4566, 4567, 4568] ldstReads
    (fun b x => EodCases.eodW_reads ldstReads_bti b (regPrefetchProg_reads _ _ _)) encode encode_mask
    encode_inj encode_onto (by decide) rfl

theorem step : StepTheorem spec := EodCases.spec_step decode_eq

noncomputable def effects : FormEffects spec :=
  EodEffects.effects D [4566, 4567, 4568] ldstReads _ encode (fun b x => eodW_fx b (regPrefetchProg_fx _ _ _))

noncomputable def witness : FormWitness form where
  spec := spec
  step := step
  effects := effects

#isaw_lint spec

end IsaWitness.Std.Forms.LoadStore.PrfmReg
