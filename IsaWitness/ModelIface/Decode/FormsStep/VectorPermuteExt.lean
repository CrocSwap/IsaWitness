/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical

/-!
# `FormsStep` for `VectorPermute.Ext` (D934 / D937)

Proves the `__DecodeA64 = Prog.run` step equation for `EXT` (SIMD) using `SimdSegments` certified
routing + `SimdKit.eodStep` + `VectorResult.Facts`.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorPermuteExt

def joined {n : Nat} (a b : BitVec n) : BitVec (n * 2) := Sail.BitVec.castWidth (b +++ a)

def extOffset (imm4 : BitVec 4) : Nat := imm4.toNat * 8

def extInRange (q : BitVec 1) (imm4 : BitVec 4) : Bool :=
  decide (extOffset imm4 < dataSize (q == 1#1))

def extValue (q : BitVec 1) (imm4 : BitVec 4) (n m : Fin 32) (r : Regs) :
    BitVec (dataSize (q == 1#1)) :=
  let width := dataSize (q == 1#1)
  let hi := SimdReg.readV m width r
  let lo := SimdReg.readV n width r
  Sail.BitVec.castWidth (Sail.BitVec.extractLsb (joined lo hi)
    (Sail.Int.toNatChecked ((extOffset imm4 : Int) + width - 1))
    (Sail.Int.toNatChecked (extOffset imm4 : Int)))

def extProg (q : BitVec 1) (imm4 : BitVec 4) (d n m : Fin 32) : Prog :=
  if extInRange q imm4 then VectorResult.prog [] d (extValue q imm4 n m)
  else .raise (fun _ => .Error_Undefined ())

private def extConcrete (q : BitVec 1) (imm4 : BitVec 4) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_transfer_vector_extract d.val
    (dataSize (q == 1#1)) m.val n.val (extOffset imm4)

private def extModel (q : BitVec 1) (imm4 : BitVec 4) (d n m : Fin 32) : SailM Unit :=
  if extInRange q imm4 then extConcrete q imm4 d n m else sailThrow (.Error_Undefined ())

private theorem concrete_run (q : BitVec 1) (imm4 : BitVec 4) (d n m : Fin 32)
    (inBounds : extOffset imm4 < dataSize (q == 1#1)) :
    VectorResult.ResultEquation (extConcrete q imm4 d n m) [] d (extValue q imm4 n m) := by
  intro s
  have read (i : Fin 32) (u : State) :=
    readV_run i (dataSize (q == 1#1)) (dataSize_legal (q == 1#1)) u
  have nonnegative : 0 ≤ (extOffset imm4 : Int) := by omega
  have fit : (extOffset imm4 : Int) + dataSize (q == 1#1) - 1 <
      (dataSize (q == 1#1) : Int) * 2 := by omega
  have fitBool : ((extOffset imm4 : Int) + dataSize (q == 1#1) - 1 <b
      (dataSize (q == 1#1) : Int) * 2) = true := decide_eq_true fit
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u =>
    simp only [extConcrete, execute_aarch64_instrs_vector_transfer_vector_extract,
      CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok unused u =>
    simp only [extConcrete, execute_aarch64_instrs_vector_transfer_vector_extract,
      CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map, EStateM.map,
      read, Sail.BitVec.castWidth_eq, ArmFull.assert, PreSail.assert, nonnegative, fitBool,
      decide_true, Bool.and_self, ↓reduceIte, pure, EStateM.pure, extValue, joined,
      BtiStep.bumpsState]
    rfl

private theorem extModel_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (q : BitVec 1) (imm4 : BitVec 4) (d n m : Fin 32) :
    extModel q imm4 d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (extProg q imm4 d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases permitted : extInRange q imm4 with
  | false =>
    simp only [extModel, extProg, permitted, Bool.false_eq_true, ↓reduceIte]
    rfl
  | true =>
    simp only [extModel, extProg, permitted, ↓reduceIte]
    exact hVR.result_run (dataSize_legal (q == 1#1))
      (concrete_run q imm4 d n m (of_decide_eq_true permitted)) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem bit1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have h : x.toNat < 2 := x.isLt
  have : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases this with h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h1)

private theorem imm4_cases (x : BitVec 4) :
    x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨ x = 7#4 ∨
    x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨ x = 12#4 ∨ x = 13#4 ∨ x = 14#4 ∨ x = 15#4 := by
  have h : x.toNat < 16 := x.isLt
  have xs : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 ∨ x.toNat = 4 ∨ x.toNat = 5 ∨
      x.toNat = 6 ∨ x.toNat = 7 ∨ x.toNat = 8 ∨ x.toNat = 9 ∨ x.toNat = 10 ∨ x.toNat = 11 ∨
      x.toNat = 12 ∨ x.toNat = 13 ∨ x.toNat = 14 ∨ x.toNat = 15 := by omega
  rcases xs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    · have hx : x = BitVec.ofNat 4 x.toNat := by simp
      rw [hx, h]; decide

theorem step_ext
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (rm : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.ext_advsimd_aarch64_instrs_vector_transfer_vector_extract s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.ext_advsimd_aarch64_instrs_vector_transfer_vector_extract.mask =
      Form.ext_advsimd_aarch64_instrs_vector_transfer_vector_extract.value)
    (hq : fld word 30 1 = q) (hrm : fld word 16 5 = rm) (himm : fld word 11 4 = imm4)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.ext_advsimd_aarch64_instrs_vector_transfer_vector_extract.seeIndex r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (extProg q imm4 ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
            ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (extModel_run ready q imm4 ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨29, by change 29 < 41; decide⟩
  have hp : word &&& 0xBFE08400#32 = 0x2E000000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 205 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  change decode_ext_advsimd_aarch64_instrs_vector_transfer_vector_extract
    (fld word 0 5) (fld word 5 5) (fld word 11 4) (fld word 16 5) (fld word 30 1) _ = _
  rw [hrd, hrn, himm, hrm, hq]
  have reg (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases imm4_cases imm4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_ext_advsimd_aarch64_instrs_vector_transfer_vector_extract,
      extModel, extInRange, extConcrete, extOffset, dataSize, BtiStep.bumpsState, List.foldl_nil,
      BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, reg, bind, EStateM.bind] <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.VectorPermuteExt
