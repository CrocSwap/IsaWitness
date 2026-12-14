/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FixedBits
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode

/-!
# `FormsStep` for `VectorLogical` modified-immediate forms (D934 / D937)

Proves the `__DecodeA64 = Prog.run` step equations for `BicImm`, `OrrImm`, `Movi`, and `Mvni`
using `SimdSegments.decodeCertified` / `decodeCertifiedWith` (with `Movi`'s reserved guard for
earlier clause `BicImm`) + `SimdKit.eodStep` + `VectorResult.Facts`.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ImmediateOp exception
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorLogicalImm

/-! ## Modified-immediate expansion & operation selection (matching `Forms.VectorLogical`) -/

def expandValue (op : BitVec 1) (cmode : BitVec 4) (imm8 : BitVec 8)
    (imm64 : BitVec 64) : BitVec 64 :=
  match BitVec.setWidth 3 (Sail.BitVec.extractLsb cmode 3 1) with
  | 0b000 => BitVec.replicateBits ((Zeros (n := 24)) +++ imm8) 2
  | 0b001 => BitVec.replicateBits (((Zeros (n := 16)) +++ imm8) +++ (Zeros (n := 8))) 2
  | 0b010 => BitVec.replicateBits (((Zeros (n := 8)) +++ imm8) +++ (Zeros (n := 16))) 2
  | 0b011 => BitVec.replicateBits (imm8 +++ (Zeros (n := 24))) 2
  | 0b100 => BitVec.replicateBits ((Zeros (n := 8)) +++ imm8) 4
  | 0b101 => BitVec.replicateBits (imm8 +++ (Zeros (n := 8))) 4
  | 0b110 =>
    if (BitVec.setWidth 1 (BitVec.join1 [BitVec.access cmode 0]) == 0#1) = true then
      BitVec.replicateBits (((Zeros (n := 16)) +++ imm8) +++ (Ones (n := 8))) 2
    else BitVec.replicateBits (((Zeros (n := 8)) +++ imm8) +++ (Ones (n := 16))) 2
  | _ =>
    let imm64 : BitVec 64 :=
      if (BitVec.setWidth 1 (BitVec.join1 [BitVec.access cmode 0]) == 0#1 && op == 0#1) = true then
        BitVec.replicateBits imm8 8
      else imm64
    let imm64 : BitVec 64 :=
      if (BitVec.setWidth 1 (BitVec.join1 [BitVec.access cmode 0]) == 0#1 && op == 1#1) = true then
        let b7 := BitVec.setWidth 1 (BitVec.join1 [BitVec.access imm8 7])
        let b6 := BitVec.setWidth 1 (BitVec.join1 [BitVec.access imm8 6])
        let b5 := BitVec.setWidth 1 (BitVec.join1 [BitVec.access imm8 5])
        let b4 := BitVec.setWidth 1 (BitVec.join1 [BitVec.access imm8 4])
        let b3 := BitVec.setWidth 1 (BitVec.join1 [BitVec.access imm8 3])
        let b2 := BitVec.setWidth 1 (BitVec.join1 [BitVec.access imm8 2])
        let b1 := BitVec.setWidth 1 (BitVec.join1 [BitVec.access imm8 1])
        let b0 := BitVec.setWidth 1 (BitVec.join1 [BitVec.access imm8 0])
        BitVec.replicateBits b7 8 +++ BitVec.replicateBits b6 8 +++
          BitVec.replicateBits b5 8 +++ BitVec.replicateBits b4 8 +++
          BitVec.replicateBits b3 8 +++ BitVec.replicateBits b2 8 +++
          BitVec.replicateBits b1 8 +++ BitVec.replicateBits b0 8
      else imm64
    let imm64 : BitVec 64 :=
      if (BitVec.setWidth 1 (BitVec.join1 [BitVec.access cmode 0]) == 1#1 && op == 0#1) = true then
        let imm32 : BitVec 32 :=
          BitVec.setWidth 1 (BitVec.join1 [BitVec.access imm8 7]) +++
            Complement.complement (BitVec.setWidth 1 (BitVec.join1 [BitVec.access imm8 6])) +++
            BitVec.replicateBits (BitVec.setWidth 1 (BitVec.join1 [BitVec.access imm8 6])) 5 +++
            Sail.BitVec.extractLsb imm8 5 0 +++ Zeros (n := 19)
        BitVec.replicateBits imm32 2
      else imm64
    if (BitVec.setWidth 1 (BitVec.join1 [BitVec.access cmode 0]) == 1#1 && op == 1#1) = true then
      BitVec.setWidth 1 (BitVec.join1 [BitVec.access imm8 7]) +++
        Complement.complement (BitVec.setWidth 1 (BitVec.join1 [BitVec.access imm8 6])) +++
        BitVec.replicateBits (BitVec.setWidth 1 (BitVec.join1 [BitVec.access imm8 6])) 8 +++
        Sail.BitVec.extractLsb imm8 5 0 +++ Zeros (n := 48)
    else imm64

def expanded (op : BitVec 1) (cmode : BitVec 4) (imm8 : BitVec 8) : BitVec 64 :=
  expandValue op cmode imm8 0

def expansionSites : List Nat := [827, 828, 829, 830, 831, 832, 833, 834, 835, 836]

def selectOp (cmode : BitVec 4) (op q : BitVec 1) : Option ImmediateOp :=
  if cmode == 15#4 && op == 1#1 && q == 0#1 then none
  else if cmode.toNat < 12 && cmode.toNat % 2 == 1 then
    some (if op == 0#1 then .ImmediateOp_ORR else .ImmediateOp_BIC)
  else if cmode.toNat < 14 then
    some (if op == 0#1 then .ImmediateOp_MOVI else .ImmediateOp_MVNI)
  else some .ImmediateOp_MOVI

def immSites (site : Nat) (cmode : BitVec 4) (op q : BitVec 1) : List Nat :=
  site :: if (selectOp cmode op q).isSome then expansionSites else []

def repeatImm (wide : Bool) (imm : BitVec 64) : BitVec (dataSize wide) :=
  Sail.BitVec.castWidth (BitVec.replicateBits imm (dataSize wide / 64))

def arithmetic (kind : ImmediateOp) (wide : Bool) (imm : BitVec 64) (dest : Fin 32) (r : Regs) :
    BitVec (dataSize wide) :=
  let bits := repeatImm wide imm
  match kind with
  | .ImmediateOp_MOVI => bits
  | .ImmediateOp_MVNI => ~~~bits
  | .ImmediateOp_ORR => SimdReg.readV dest _ r ||| bits
  | .ImmediateOp_BIC => SimdReg.readV dest _ r &&& ~~~bits

def execSites : List Nat := [3991, 3992]

def immProg (op q : BitVec 1) (cmode : BitVec 4) (imm8 : BitVec 8) (dst : Fin 32) : Prog :=
  if (selectOp cmode op q).isSome then
    VectorResult.prog execSites dst
      (arithmetic ((selectOp cmode op q).getD .ImmediateOp_MOVI) (q == 1#1)
        (expanded op cmode imm8) dst)
  else .raise (fun _ => .Error_Undefined ())

/-! ## Expansion & execution kernels -/

private theorem bit1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have h : x.toNat < 2 := x.isLt
  have : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases this with h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h1)

private theorem mode4_cases (x : BitVec 4) :
    x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨ x = 7#4 ∨
    x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨ x = 12#4 ∨ x = 13#4 ∨ x = 14#4 ∨ x = 15#4 := by
  have h : x.toNat < 16 := x.isLt
  have xs : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 ∨ x.toNat = 4 ∨ x.toNat = 5 ∨
      x.toNat = 6 ∨ x.toNat = 7 ∨ x.toNat = 8 ∨ x.toNat = 9 ∨ x.toNat = 10 ∨ x.toNat = 11 ∨
      x.toNat = 12 ∨ x.toNat = 13 ∨ x.toNat = 14 ∨ x.toNat = 15 := by omega
  rcases xs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    · have hx : x = BitVec.ofNat 4 x.toNat := by simp
      rw [hx, h]; decide

private theorem expand_run [hEnd : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    (op : BitVec 1) (cmode : BitVec 4) (imm8 : BitVec 8) (s : State)
    (nrw : s.regs.PSTATE.nRW = 0#1) (aa : featureAt s.regs .FEAT_AA64EL0 = true) :
    AdvSIMDExpandImm op cmode imm8 s =
      .ok (expanded op cmode imm8) (BtiStep.bumpsState expansionSites s) := by
  have hregs : (BtiStep.bumpsState expansionSites s).regs = s.regs := rfl
  have hua : UsingAArch32 () (BtiStep.bumpsState expansionSites s) =
      .ok false (BtiStep.bumpsState expansionSites s) :=
    hEnd.usingAArch32_run _ (by rw [hregs]; exact nrw) (by rw [hregs]; exact aa)
  simp only [expansionSites, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil] at hua ⊢
  unfold AdvSIMDExpandImm expanded expandValue
  simp only [bind, EStateM.bind, occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  rcases mode4_cases cmode with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit1_cases op with rfl | rfl <;>
    simp (config := { decide := true }) only [hua, BitVec.reduceBEq, Bool.and_true, Bool.and_false,
      Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure,
      EStateM.pure] <;> rfl

theorem execute_run (kind : ImmediateOp) (wide : Bool) (imm : BitVec 64) (dest : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_logical (dataSize wide) (repeatImm wide imm) kind dest.val)
      execSites dest (arithmetic kind wide imm dest) := by
  intro s
  have read (u : State) := readV_run dest (dataSize wide) (dataSize_legal wide) u
  have regs (site : Nat) (u : State) : (bumpState site u).regs = u.regs := rfl
  cases enabled : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t =>
    simp only [execute_aarch64_instrs_vector_logical, CheckFPAdvSIMDEnabled64, bind, EStateM.bind,
      enabled]
  | ok unused t =>
    cases kind <;> simp only [execute_aarch64_instrs_vector_logical, CheckFPAdvSIMDEnabled64,
      bind, EStateM.bind, enabled, Functor.map, EStateM.map, Sail.BitVec.castWidth_eq,
      occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, pure, EStateM.pure, read, regs, arithmetic, execSites,
      BtiStep.bumpsState, List.foldl_cons, List.foldl_nil] <;> rfl

private theorem drawImmOp (site : Nat) (s : State) :
    ∃ a, ((do (undefined_ImmediateOp (← PreSail.occLabel site) ())) : SailM ImmediateOp) s =
      .ok a (bumpState site s) := ⟨_, rfl⟩

private theorem invoke_eq (rd : BitVec 5) (q : BitVec 1) (k : ImmediateOp) (imm64 : BitVec 64) :
    execute_aarch64_instrs_vector_logical
      (Sail.Int.toNatChecked (if (q == 1#1) then 128 else 64))
      (Sail.BitVec.castWidth (Sail.BitVec.castWidth
        (m := Sail.Int.toNatChecked (if (q == 1#1) then 128 else 64))
        (BitVec.replicateBits imm64
          (Sail.Int.toNatChecked ((Int.ediv
            (Sail.Int.toNatChecked (if (q == 1#1) then 128 else 64)) 64))))))
      k (Sail.Int.toNatChecked (rd.toNat : Int)) =
    execute_aarch64_instrs_vector_logical (dataSize (q == 1#1))
      (repeatImm (q == 1#1) imm64) k rd.toNat := by
  rcases bit1_cases q with rfl | rfl <;> rfl

private theorem immBody_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (site : Nat) (op q : BitVec 1) (cmode : BitVec 4) (imm8 : BitVec 8) (dst : Fin 32) :
    (match selectOp cmode op q with
      | some k => execute_aarch64_instrs_vector_logical (dataSize (q == 1#1))
          (repeatImm (q == 1#1) (expanded op cmode imm8)) k dst.val
      | none => sailThrow (.Error_Undefined ()))
      (BtiStep.bumpsState (immSites site cmode op q)
        { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (immProg op q cmode imm8 dst).run
      (BtiStep.bumpsState (immSites site cmode op q)
        { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsel : selectOp cmode op q with
  | none =>
    simp only [immProg, hsel, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rfl
  | some k =>
    simp only [immProg, hsel, Option.isSome_some, ↓reduceIte, Option.getD_some]
    exact hVR.result_run (dataSize_legal (q == 1#1))
      (execute_run k (q == 1#1) (expanded op cmode imm8) dst) _
      (hRdy.preparedConfig ready form.seeIndex (immSites site cmode op q))

/-! ## Step theorems for `BicImm`, `OrrImm`, `Mvni`, `Movi` -/

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hEnd : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]

/-- `BIC` (vector, immediate) — plain route (seg 0, arm 31, SEE 82). -/
theorem step_bicImm {real : Type} [Sail.SailReal real]
    (q a b c d e f g h : BitVec 1) (mode_hi : BitVec 3) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.bic_advsimd_imm_aarch64_instrs_vector_logical s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.bic_advsimd_imm_aarch64_instrs_vector_logical.mask =
      Form.bic_advsimd_imm_aarch64_instrs_vector_logical.value)
    (hq : fld word 30 1 = q) (ha : fld word 18 1 = a) (hb : fld word 17 1 = b)
    (hc : fld word 16 1 = c) (hcm : fld word 12 4 = mode_hi +++ 1#1)
    (hd : fld word 9 1 = d) (he : fld word 8 1 = e) (hf : fld word 7 1 = f)
    (hg : fld word 6 1 = g) (hh : fld word 5 1 = h) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.bic_advsimd_imm_aarch64_instrs_vector_logical.seeIndex r) [.bInt .SEE]
        (BtiStep.bumps (immSites 3993 (mode_hi +++ 1#1) 1#1 q)
          (EodCases.eodW bti
            (immProg 1#1 q (mode_hi +++ 1#1) (a +++ b +++ c +++ d +++ e +++ f +++ g +++ h)
              ⟨rd.toNat, rd.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (immBody_run ready 3993 1#1 q (mode_hi +++ 1#1)
      (a +++ b +++ c +++ d +++ e +++ f +++ g +++ h) ⟨rd.toNat, rd.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨31, by change 31 < 39; decide⟩
  have hp : word &&& 0xBFF81C00#32 = 0x2F001400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none 82 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_bic_advsimd_imm_aarch64_instrs_vector_logical (fld word 0 5) (fld word 5 1)
    (fld word 6 1) (fld word 7 1) (fld word 8 1) (fld word 9 1) (fld word 12 4) (fld word 16 1)
    (fld word 17 1) (fld word 18 1) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hh, hg, hf, he, hd, hcm, hc, hb, ha, hop, hq]
  let st := { s with regs := Register.SEE.set 82 s.regs }
  change decode_bic_advsimd_imm_aarch64_instrs_vector_logical rd h g f e d (mode_hi +++ 1#1) c b a
    1#1 q st = EStateM.bind (__ArmCertEndOfDecode ()) _
      (BtiStep.bumpsState (immSites 3993 (mode_hi +++ 1#1) 1#1 q) st)
  obtain ⟨_, hdraw⟩ := drawImmOp 3993 st
  unfold decode_bic_advsimd_imm_aarch64_instrs_vector_logical
  have hbind : ∀ {α β : Type} {c : SailM α} {nxt : α → SailM β} {u t : State} {v : α},
      c u = .ok v t → (c >>= nxt) u = nxt v t := fun hc => by simp only [bind, EStateM.bind, hc]
  apply Eq.trans (hbind hdraw)
  generalize mode_hi +++ 1#1 = cmode
  have hexp := expand_run 1#1 cmode (a +++ b +++ c +++ d +++ e +++ f +++ g +++ h)
    (bumpState 3993 st) ready.aarch64 ready.aa64el0
  rcases mode4_cases cmode with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit1_cases q with rfl | rfl <;>
    (simp (config := { decide := true }) only [
      bind, EStateM.bind, pure, EStateM.pure, hexp, invoke_eq,
      selectOp, immSites, expansionSites, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil,
      Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      BitVec.reduceBEq]
     first | rfl | (cases __ArmCertEndOfDecode () (bumpState 3993 st) <;> rfl))

/-- `ORR` (vector, immediate) — floored route (seg 0, arm 34, SEE 85, floor 83). -/
theorem step_orrImm {real : Type} [Sail.SailReal real]
    (q a b c d e f g h : BitVec 1) (mode_hi : BitVec 3) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.orr_advsimd_imm_aarch64_instrs_vector_logical s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.orr_advsimd_imm_aarch64_instrs_vector_logical.mask =
      Form.orr_advsimd_imm_aarch64_instrs_vector_logical.value)
    (hq : fld word 30 1 = q) (ha : fld word 18 1 = a) (hb : fld word 17 1 = b)
    (hc : fld word 16 1 = c) (hcm : fld word 12 4 = mode_hi +++ 1#1)
    (hd : fld word 9 1 = d) (he : fld word 8 1 = e) (hf : fld word 7 1 = f)
    (hg : fld word 6 1 = g) (hh : fld word 5 1 = h) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.orr_advsimd_imm_aarch64_instrs_vector_logical.seeIndex r) [.bInt .SEE]
        (BtiStep.bumps (immSites 3996 (mode_hi +++ 1#1) 0#1 q)
          (EodCases.eodW bti
            (immProg 0#1 q (mode_hi +++ 1#1) (a +++ b +++ c +++ d +++ e +++ f +++ g +++ h)
              ⟨rd.toNat, rd.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (immBody_run ready 3996 0#1 q (mode_hi +++ 1#1)
      (a +++ b +++ c +++ d +++ e +++ f +++ g +++ h) ⟨rd.toNat, rd.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨34, by change 34 < 39; decide⟩
  have hp : word &&& 0xBFF81C00#32 = 0x0F001400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg (some 83) 85 arm hp
    (restrictTop hp (by decide) (by decide)) ready.seeGe ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_orr_advsimd_imm_aarch64_instrs_vector_logical (fld word 0 5) (fld word 5 1)
    (fld word 6 1) (fld word 7 1) (fld word 8 1) (fld word 9 1) (fld word 12 4) (fld word 16 1)
    (fld word 17 1) (fld word 18 1) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hh, hg, hf, he, hd, hcm, hc, hb, ha, hop, hq]
  let st := { s with regs := Register.SEE.set 85 s.regs }
  obtain ⟨_, hdraw⟩ := drawImmOp 3996 st
  unfold decode_orr_advsimd_imm_aarch64_instrs_vector_logical
  have hbind : ∀ {α β : Type} {c : SailM α} {nxt : α → SailM β} {u t : State} {v : α},
      c u = .ok v t → (c >>= nxt) u = nxt v t := fun hc => by simp only [bind, EStateM.bind, hc]
  apply Eq.trans (hbind hdraw)
  generalize mode_hi +++ 1#1 = cmode
  have hexp := expand_run 0#1 cmode (a +++ b +++ c +++ d +++ e +++ f +++ g +++ h)
    (bumpState 3996 st) ready.aarch64 ready.aa64el0
  rcases mode4_cases cmode with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit1_cases q with rfl | rfl <;>
    (simp (config := { decide := true }) only [
      bind, EStateM.bind, pure, EStateM.pure, hexp, invoke_eq,
      selectOp, immSites, expansionSites, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil,
      Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      BitVec.reduceBEq]
     first | rfl | (cases __ArmCertEndOfDecode () (bumpState 3996 st) <;> rfl))

/-- `MVNI` (vector, immediate) — floored route (seg 0, arm 33, SEE 84, floor 83). -/
theorem step_mvni {real : Type} [Sail.SailReal real]
    (q a b c d e f g h : BitVec 1) (cmode : BitVec 4) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.mvni_advsimd_aarch64_instrs_vector_logical s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mvni_advsimd_aarch64_instrs_vector_logical.mask =
      Form.mvni_advsimd_aarch64_instrs_vector_logical.value)
    (hq : fld word 30 1 = q) (ha : fld word 18 1 = a) (hb : fld word 17 1 = b)
    (hc : fld word 16 1 = c) (hcm : fld word 12 4 = cmode)
    (hd : fld word 9 1 = d) (he : fld word 8 1 = e) (hf : fld word 7 1 = f)
    (hg : fld word 6 1 = g) (hh : fld word 5 1 = h) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.mvni_advsimd_aarch64_instrs_vector_logical.seeIndex r) [.bInt .SEE]
        (BtiStep.bumps (immSites 3995 cmode 1#1 q)
          (EodCases.eodW bti
            (immProg 1#1 q cmode (a +++ b +++ c +++ d +++ e +++ f +++ g +++ h)
              ⟨rd.toNat, rd.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (immBody_run ready 3995 1#1 q cmode
      (a +++ b +++ c +++ d +++ e +++ f +++ g +++ h) ⟨rd.toNat, rd.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨33, by change 33 < 39; decide⟩
  have hp : word &&& 0xBFF80C00#32 = 0x2F000400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg (some 83) 84 arm hp
    (restrictTop hp (by decide) (by decide)) ready.seeGe ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_mvni_advsimd_aarch64_instrs_vector_logical (fld word 0 5) (fld word 5 1)
    (fld word 6 1) (fld word 7 1) (fld word 8 1) (fld word 9 1) (fld word 12 4) (fld word 16 1)
    (fld word 17 1) (fld word 18 1) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hh, hg, hf, he, hd, hcm, hc, hb, ha, hop, hq]
  let st := { s with regs := Register.SEE.set 84 s.regs }
  change decode_mvni_advsimd_aarch64_instrs_vector_logical rd h g f e d cmode c b a 1#1 q st =
    EStateM.bind (__ArmCertEndOfDecode ()) _ (BtiStep.bumpsState (immSites 3995 cmode 1#1 q) st)
  obtain ⟨_, hdraw⟩ := drawImmOp 3995 st
  unfold decode_mvni_advsimd_aarch64_instrs_vector_logical
  have hbind : ∀ {α β : Type} {c : SailM α} {nxt : α → SailM β} {u t : State} {v : α},
      c u = .ok v t → (c >>= nxt) u = nxt v t := fun hc => by simp only [bind, EStateM.bind, hc]
  apply Eq.trans (hbind hdraw)
  have hexp := expand_run 1#1 cmode (a +++ b +++ c +++ d +++ e +++ f +++ g +++ h)
    (bumpState 3995 st) ready.aarch64 ready.aa64el0
  rcases mode4_cases cmode with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit1_cases q with rfl | rfl <;>
    (simp (config := { decide := true }) only [
      bind, EStateM.bind, pure, EStateM.pure, hexp, invoke_eq,
      selectOp, immSites, expansionSites, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil,
      Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      BitVec.reduceBEq]
     first | rfl | (cases __ArmCertEndOfDecode () (bumpState 3995 st) <;> rfl))

/-- Earlier-clause guard of `BicImm` (SEE 82) excluded by `Movi`'s reserved cube. -/
def bicImmGuard : Guard :=
  .both (.slice 31 1 0#1) (.both (.slice 19 11 1504#11) (.slice 10 3 5#3))

/-- `MOVI` (vector, immediate) — reserved-guarded route (seg 0, arm 32, SEE 83). -/
theorem step_movi {real : Type} [Sail.SailReal real]
    (q op a b c d e f g h : BitVec 1) (cmode : BitVec 4) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.movi_advsimd_aarch64_instrs_vector_logical s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.movi_advsimd_aarch64_instrs_vector_logical.mask =
      Form.movi_advsimd_aarch64_instrs_vector_logical.value)
    (hres : bicImmGuard.test word = false)
    (hq : fld word 30 1 = q) (hop : fld word 29 1 = op) (ha : fld word 18 1 = a)
    (hb : fld word 17 1 = b) (hc : fld word 16 1 = c) (hcm : fld word 12 4 = cmode)
    (hd : fld word 9 1 = d) (he : fld word 8 1 = e) (hf : fld word 7 1 = f)
    (hg : fld word 6 1 = g) (hh : fld word 5 1 = h) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.movi_advsimd_aarch64_instrs_vector_logical.seeIndex r) [.bInt .SEE]
        (BtiStep.bumps (immSites 3994 cmode op q)
          (EodCases.eodW bti
            (immProg op q cmode (a +++ b +++ c +++ d +++ e +++ f +++ g +++ h)
              ⟨rd.toNat, rd.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (immBody_run ready 3994 op q cmode
      (a +++ b +++ c +++ d +++ e +++ f +++ g +++ h) ⟨rd.toNat, rd.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨32, by change 32 < 39; decide⟩
  have hp : word &&& 0x9FF80C00#32 = 0x0F000400#32 := pinned
  have hrej : Rejects word [bicImmGuard] := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact hres
  have hroute := decodeCertifiedWith (real := real) pc s 0 hseg none 83 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    [bicImmGuard] hrej (by decide +kernel) rfl
  rw [hroute]
  change decode_movi_advsimd_aarch64_instrs_vector_logical (fld word 0 5) (fld word 5 1)
    (fld word 6 1) (fld word 7 1) (fld word 8 1) (fld word 9 1) (fld word 12 4) (fld word 16 1)
    (fld word 17 1) (fld word 18 1) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hh, hg, hf, he, hd, hcm, hc, hb, ha, hop, hq]
  let st := { s with regs := Register.SEE.set 83 s.regs }
  change decode_movi_advsimd_aarch64_instrs_vector_logical rd h g f e d cmode c b a op q st =
    EStateM.bind (__ArmCertEndOfDecode ()) _ (BtiStep.bumpsState (immSites 3994 cmode op q) st)
  obtain ⟨_, hdraw⟩ := drawImmOp 3994 st
  unfold decode_movi_advsimd_aarch64_instrs_vector_logical
  have hbind : ∀ {α β : Type} {c : SailM α} {nxt : α → SailM β} {u t : State} {v : α},
      c u = .ok v t → (c >>= nxt) u = nxt v t := fun hc => by simp only [bind, EStateM.bind, hc]
  apply Eq.trans (hbind hdraw)
  have hexp := expand_run op cmode (a +++ b +++ c +++ d +++ e +++ f +++ g +++ h)
    (bumpState 3994 st) ready.aarch64 ready.aa64el0
  rcases mode4_cases cmode with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit1_cases op with rfl | rfl <;>
    rcases bit1_cases q with rfl | rfl <;>
    (simp (config := { decide := true }) only [
      bind, EStateM.bind, pure, EStateM.pure, hexp, invoke_eq,
      selectOp, immSites, expansionSites, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil,
      Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      BitVec.reduceBEq]
     first | rfl | (cases __ArmCertEndOfDecode () (bumpState 3994 st) <;> rfl))

end IsaWitness.ModelIface.Decode.FormsStep.VectorLogicalImm
