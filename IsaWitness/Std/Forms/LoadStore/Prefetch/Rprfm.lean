/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubImm.Core
public import IsaWitness.Std.Base.Decode.LdstSegments
public import IsaWitness.Std.Kit.LoadStore.Prefetch
public import IsaWitness.Std.Base.Inventory
public import IsaWitness.Std.Forms.LoadStore.Prefetch.Rprfm.Defs
import all IsaWitness.Std.Forms.LoadStore.Prefetch.Rprfm.Defs

@[expose] public section

/-! RPRFM (register): a range prefetch from `X[n]` with metadata `X[m]`, observable only as draws. Its pattern is
the `Rt<4:3> = 11` cube that PRFM (register) reserves (`Forms/LoadStore/Prefetch/PrfmReg`). The decode has no draws
and cannot raise, so it is a `BtiStep` form; the execute is `rangePrefetch_run`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.LdstSegments
open IsaWitness.Std.LdstKit IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubImm (bit1_cases)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.LoadStore.Rprfm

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

private theorem field_rtLo (x : Fields) : (encode x).extractLsb' 0 3 = x.rtLo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFE04C18#32 = 0xF8A04818#32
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
  have h_rtLo := field_rtLo x; rw [h, field_rtLo] at h_rtLo
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) : ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 16 5, word.extractLsb' 15 1, word.extractLsb' 13 1, word.extractLsb' 12 1,
    word.extractLsb' 5 5, word.extractLsb' 0 3⟩, ?_⟩
  replace h : word &&& 0xFFE04C18#32 = 0xF8A04818#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 743
    (decode_rprfm_reg_aarch64_instrs_memory_single_general_range x.Rt x.Rn x.S x.opt x.Rm 0b10#2 0b11#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE04C18#32 = 0xF8A04818#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 7 < segments.length := by
    change 7 < 9
    decide
  let arm := List.get segments[7] ⟨19, by change 19 < 42; decide⟩
  have winner : segments[7].find? (fun entry => entry.route.see == 743) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 7 0xFFE04C18#32 0xF8A04818#32 none 743 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 7 segmentIndex none 743 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate winner
  rw [exactCall]
  change decode_rprfm_reg_aarch64_instrs_memory_single_general_range
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 12 1)
    (Sail.BitVec.slice (encode x) 13 3) (Sail.BitVec.slice (encode x) 16 5)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 743 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_S, field_opt, field_Rm, field_opc, field_size]

/-- The decode's operation reads `Rt<2:0>`, which is `rtLo`. -/
private theorem rtBot (lo : BitVec 3) : Sail.BitVec.extractLsb (0b11#2 +++ lo) 2 0 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb, BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeBody (x : Fields) (s : State) :
    decode_rprfm_reg_aarch64_instrs_memory_single_general_range x.Rt x.Rn x.S x.opt x.Rm 0b10#2 0b11#2 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x) s := by
  rcases x with ⟨Rm, optHi, optLo, S, Rn, rtLo⟩
  rcases bit1_cases S with rfl | rfl <;>
    rcases bit1_cases optHi with rfl | rfl <;>
    rcases bit1_cases optLo with rfl | rfl <;>
    (simp (config := {decide := true}) [
        decode_rprfm_reg_aarch64_instrs_memory_single_general_range, Fields.Rt, Fields.opt, rtBot, execBody,
        operation, Sail.BitVec.access, Sail.BitVec.join1, bind, EStateM.bind, pure, EStateM.pure,
        Sail.Int.toNatChecked, Int.toNatChecked] <;> rfl)

theorem decode_eq : BtiStep.DecodeEq encode execBody form.seeIndex [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready, decodeBody]
  rfl

theorem exec_eq : ExecEqM execBody execSpec := by
  intro x s hm
  change execBody x s = (rangePrefetchProg x.Rn x.Rm).run s
  exact rangePrefetch_run x.Rn x.Rm (operation x) s hm

noncomputable def spec : FormSpec form :=
  BtiStep.spec execSpec [] encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := MemStep.spec_step decode_eq exec_eq

noncomputable def effects : FormEffects spec :=
  BtiStep.effects execSpec [] encode ldstWrites (fun x => (rangePrefetchProg_fx x.Rn x.Rm).w) ldstCalls
    (fun x => (rangePrefetchProg_fx x.Rn x.Rm).c) ldstChoices (fun x => (rangePrefetchProg_fx x.Rn x.Rm).k) false
    (fun _ x => rangePrefetchProg_noRaise _ _)

noncomputable def witness : FormWitness form where
  spec := spec
  step := step
  effects := effects

#isaw_lint spec

end IsaWitness.Std.Forms.LoadStore.Rprfm
