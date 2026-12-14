/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdStructureSingleKit
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.RangedBtiStep.Defs

/-! # `FormsStep` shared single-structure decode equations (D1005 / D1006) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.LdstKit
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
open IsaWitness.ModelIface.Decode.FormsStep.SimdStructureMultKit
open IsaWitness.ModelIface.Decode.FormsStep.SimdStructureSingleKit
open IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts
open IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Sequence.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFP.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructure.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructureLane.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructureLane.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.SimdReg.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1
open IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1
open IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdStructureSingleDecode

variable
  [IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Sequence.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFP.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructure.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructureLane.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructureLane.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.SimdReg.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]

theorem ranged_bti_eod_run {F : Type} {form : Form} {encode : F → BitVec 32}
    {execBody : F → SailM Unit} {execSpec : F → Prog} {occs : List Nat}
    (hdec : RangedBtiStep.DecodeEq encode execBody form occs)
    (hexec : ExecEqM execBody execSpec) :
    EodDecodeEq form encode (fun b x => btiProg b (execSpec x)) occs := by
  intro b real _ x pc s ready hb
  rw [hdec real x pc s ready]
  have hm := memReady_decode form.seeIndex occs (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, btiProg]
  have hb' : featureAt (BtiStep.bumpsState occs
      { s with regs := Register.SEE.set form.seeIndex s.regs }).regs .FEAT_BTI = b := by
    simpa [bumpsState_regs, featureAt] using hb
  exact eod_bind b (execBody x) (execSpec x) _ hb' hm.nRW hm.aa64el0 (hexec x _ hm)

def singleStructureFormat (load : Bool) (scale size : BitVec 2) (s q : BitVec 1) :
    Option (SingleStructureFormat load) :=
  if scale == 0#2 then
    let index := (q +++ s) +++ size
    some (.lane .byte ⟨index.toNat, index.isLt⟩)
  else if scale == 1#2 then
    if size.extractLsb' 0 1 == 1#1 then none
    else
      let index := (q +++ s) +++ size.extractLsb' 1 1
      some (.lane .half ⟨index.toNat, index.isLt⟩)
  else if scale == 2#2 then
    if size == 0#2 then
      let index := q +++ s
      some (.lane .word ⟨index.toNat, index.isLt⟩)
    else if size == 1#2 && s == 0#1 then some (.lane .double ⟨q.toNat, q.isLt⟩)
    else none
  else if h : load = true then
    if s == 0#1 then
      let width : StructureLaneSize :=
        if size == 0#2 then .byte
        else if size == 1#2 then .half
        else if size == 2#2 then .word
        else .double
      some (h ▸ .replicate ⟨q == 1#1, width⟩)
    else none
  else none

def singleModelN (selem : Nat) (load : Bool) (rt rn : BitVec 5) (post : Option (BitVec 5))
    (format : Option (SingleStructureFormat load)) : SailM Unit :=
  match format with
  | none => sailThrow (.Error_Undefined ())
  | some fmt => singleStructureNModel selem load fmt rn post (target rt)

def singleProgN (selem : Nat) (load : Bool) (rt rn : BitVec 5) (post : Option (BitVec 5))
    (format : Option (SingleStructureFormat load)) : Prog :=
  match format with
  | none => .raise (fun _ => .Error_Undefined ())
  | some fmt => singleStructureNProg selem load fmt rn post (target rt)

theorem singleModelN_run (selem : Nat) (load : Bool) (rt rn : BitVec 5)
    (post : Option (BitVec 5)) (format : Option (SingleStructureFormat load))
    (s : State) (ready : MemReady s) :
    singleModelN selem load rt rn post format s =
      (singleProgN selem load rt rn post format).run s := by
  cases format with
  | none => rfl
  | some fmt => exact singleStructureN_run selem load fmt rn post (target rt) s ready

abbrev RawSingleExec :=
  Nat → Nat → Int → Int → MemOp → Nat → Bool → Bool → Nat → Nat → Bool → Bool → SailM Unit

private theorem tagRN (r : BitVec 5) : ((r.toNat : Int) != 31) = (r.toNat != 31) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne]
  omega

private theorem toIndex5 (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by
  simp

private theorem selemVal (opc0 R : BitVec 1) (scale : BitVec 2) :
    Sail.Int.toNatChecked
      (((BitVec.setWidth 1 (BitVec.join1 [BitVec.access (scale +++ opc0) 0])) +++ R).toNat + 1) =
      (opc0 +++ R).toNat + 1 := by
  rcases bit2_cases scale with rfl | rfl | rfl | rfl <;>
    rcases bit1_cases opc0 with rfl | rfl <;>
    rcases bit1_cases R with rfl | rfl <;> decide

private theorem scaleExtract0 (opc0 : BitVec 1) :
    ((Sail.BitVec.extractLsb (0#2 +++ opc0) 2 1).toNat : Int) = 0 := by
  rcases bit1_cases opc0 with rfl | rfl <;> rfl
private theorem scaleExtract1 (opc0 : BitVec 1) :
    ((Sail.BitVec.extractLsb (1#2 +++ opc0) 2 1).toNat : Int) = 1 := by
  rcases bit1_cases opc0 with rfl | rfl <;> rfl
private theorem scaleExtract2 (opc0 : BitVec 1) :
    ((Sail.BitVec.extractLsb (2#2 +++ opc0) 2 1).toNat : Int) = 2 := by
  rcases bit1_cases opc0 with rfl | rfl <;> rfl
private theorem scaleExtract3 (opc0 : BitVec 1) :
    ((Sail.BitVec.extractLsb (3#2 +++ opc0) 2 1).toNat : Int) = 3 := by
  rcases bit1_cases opc0 with rfl | rfl <;> rfl
private theorem sizeInt0 : ((0#2).toNat : Int) = 0 := rfl
private theorem sizeInt1 : ((1#2).toNat : Int) = 1 := rfl
private theorem sizeInt2 : ((2#2).toNat : Int) = 2 := rfl
private theorem sizeInt3 : ((3#2).toNat : Int) = 3 := rfl

private theorem elementWidth0 : _shl_int_general 8 0 = 8 := by decide +kernel
private theorem elementWidth1 : _shl_int_general 8 1 = 16 := by decide +kernel
private theorem elementWidth2 : _shl_int_general 8 2 = 32 := by decide +kernel
private theorem elementWidth3 : _shl_int_general 8 3 = 64 := by decide +kernel

private noncomputable def rawSingleOpt (exec : RawSingleExec) (selem : Nat) (quad load : Bool)
    (rt rn : BitVec 5) (post : Option (BitVec 5))
    (format : Option (SingleStructureFormat load)) (unused ignoredIndex : Int) : SailM Unit :=
  let m := post.elim unused (fun rm => (rm.toNat : Int))
  match format with
  | none => sailThrow (.Error_Undefined ())
  | some (.lane width index) =>
    exec (StructureSize.bits ⟨quad, width⟩) width.bits index.val m (structureOp load)
      rn.toNat false false selem rt.toNat (structureTag rn post) post.isSome
  | some (.replicate sz) =>
    exec sz.bits sz.lane.bits ignoredIndex m .MemOp_LOAD
      rn.toNat false true selem rt.toNat (structureTag rn post) post.isSome

private theorem rawSingleOpt_eq (selem : Nat) (hselem : 1 ≤ selem) (quad load : Bool)
    (rt rn : BitVec 5) (post : Option (BitVec 5))
    (format : Option (SingleStructureFormat load)) (unused ignoredIndex : Int) :
    rawSingleOpt execute_aarch64_instrs_memory_vector_single_no_wb selem quad load rt rn post
        format unused ignoredIndex =
      singleModelN selem load rt rn post format := by
  cases format with
  | none => rfl
  | some fmt =>
    cases fmt with
    | lane w idx =>
      exact singleRawN_eq selem hselem quad load (.lane w idx) rn post (target rt) unused
        ignoredIndex
    | replicate sz =>
      exact singleRawN_eq selem hselem quad true (.replicate sz) rn post (target rt) unused
        ignoredIndex

noncomputable def sourceDecodeCore (exec : RawSingleExec) (site : Nat)
    (assertLocation : String) (Rt Rn : BitVec 5) (size : BitVec 2) (S : BitVec 1)
    (opcode : BitVec 3) (R L Q : BitVec 1) (m : Int) (wback : Bool) : SailM Unit := do
  let t : Int := (BitVec.toNat Rt)
  let n : Int := (BitVec.toNat Rn)
  let nontemporal : Bool := false
  let tagchecked : Bool := (wback || (n != 31))
  let init_scale : Int := (BitVec.toNat (Sail.BitVec.extractLsb opcode 2 1))
  let scale : Int := init_scale
  let selem : Int :=
    ((BitVec.toNat ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access opcode 0)])) +++ R)) +i 1)
  let replicate : Bool := false
  let index ← (( do (undefined_int_at (← occLabel site) ()) ) : SailM Int )
  let (index, replicate, scale) ← (( do
    match scale with
    | 3 =>
      (do
        let (replicate, scale) ← (( do
          if (((L == 0#1) || (S == 1#1)) : Bool) then
            (do (__ArmCertEndOfDecode ()); sailThrow (.Error_Undefined ()))
          else
            (let scale : Int := (BitVec.toNat size)
            let replicate : Bool := true
            (pure ((replicate, scale)))) ) : SailM (Bool × Int) )
        (pure ((index, replicate, scale))))
    | 0 =>
      (let index : Int := (BitVec.toNat ((Q +++ S) +++ size)); (pure ((index, replicate, scale))))
    | 1 =>
      (do
        let index ← (( do
          if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access size 0)])) == 1#1) : Bool) then
            (do (__ArmCertEndOfDecode ()); sailThrow (.Error_Undefined ()))
          else
            (let index : Int :=
              (BitVec.toNat
                ((Q +++ S) +++ (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access size 1)]))))
            (pure (index))) ) : SailM Int )
        (pure ((index, replicate, scale))))
    | 2 =>
      (do
        let (index, scale) ← (( do
          if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access size 1)])) == 1#1) : Bool) then
            (do (__ArmCertEndOfDecode ()); sailThrow (.Error_Undefined ()))
          else
            (do
              if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access size 0)])) == 0#1) : Bool) then
                (let index : Int := (BitVec.toNat (Q +++ S)); (pure ((index, scale))))
              else
                (do
                  if ((S == 1#1) : Bool) then
                    (do (__ArmCertEndOfDecode ()); sailThrow (.Error_Undefined ()))
                  else
                    (let index : Int := (BitVec.toNat Q)
                    let scale : Int := 3
                    (pure ((index, scale)))))) ) : SailM (Int × Int) )
        (pure ((index, replicate, scale))))
    | _ => (pure ((index, replicate, scale))) ) : SailM (Int × Bool × Int) )
  let scale : Int := scale
  let index : Int := index
  let memop : MemOp := if ((L == 1#1) : Bool) then MemOp.MemOp_LOAD else MemOp.MemOp_STORE
  let datasize : Int := if ((Q == 1#1) : Bool) then 128 else 64
  let esize : Int := (_shl_int_general 8 scale)
  ArmFull.assert ((((esize == 8) || (esize == 16)) || (esize == 32)) || (esize == 64))
    assertLocation
  (__ArmCertEndOfDecode ())
  (exec (Sail.Int.toNatChecked (datasize)) (Sail.Int.toNatChecked (esize)) index m memop
    (Sail.Int.toNatChecked (n)) nontemporal replicate (Sail.Int.toNatChecked (selem))
    (Sail.Int.toNatChecked (t)) tagchecked wback)

noncomputable def sourceDecodeBase (exec : RawSingleExec) (site : Nat) (assertLocation : String)
    (Rt Rn : BitVec 5) (size : BitVec 2) (S : BitVec 1) (opcode : BitVec 3) (_o2 : BitVec 1)
    (R L Q : BitVec 1) : SailM Unit := do
  let m ← (( do (__UNKNOWN_integer ()) ) : SailM Int )
  sourceDecodeCore exec site assertLocation Rt Rn size S opcode R L Q m false

noncomputable def sourceDecodePost (exec : RawSingleExec) (site : Nat) (assertLocation : String)
    (Rt Rn : BitVec 5) (size : BitVec 2) (S : BitVec 1) (opcode : BitVec 3) (Rm : BitVec 5)
    (R L Q : BitVec 1) : SailM Unit :=
  sourceDecodeCore exec site assertLocation Rt Rn size S opcode R L Q (BitVec.toNat Rm) true

set_option maxHeartbeats 800000 in
private theorem sourceDecodeCore_eq (exec : RawSingleExec) (site : Nat) (loc : String)
    (rt rn : BitVec 5) (size : BitVec 2) (S : BitVec 1) (scale : BitVec 2)
    (opc0 R L Q : BitVec 1) (post : Option (BitVec 5)) (unused : Int) :
    sourceDecodeCore exec site loc rt rn size S (scale +++ opc0) R L Q
        (post.elim unused (fun rm => (rm.toNat : Int))) post.isSome =
      (do
        let idx ← undefined_int_at (← occLabel site) ()
        __ArmCertEndOfDecode ()
        rawSingleOpt exec ((opc0 +++ R).toNat + 1) (Q == 1#1) (L == 1#1) rt rn post
          (singleStructureFormat (L == 1#1) scale size S Q) unused idx : SailM Unit) := by
  have hq : Sail.Int.toNatChecked (if (Q == 1#1) = true then 128 else 64) =
      StructureSize.bits ⟨Q == 1#1, .byte⟩ := by rcases bit1_cases Q with rfl | rfl <;> rfl
  have hq_eq (w : StructureLaneSize) :
      StructureSize.bits ⟨Q == 1#1, w⟩ = StructureSize.bits ⟨Q == 1#1, .byte⟩ := rfl
  rcases bit2_cases scale with rfl | rfl | rfl | rfl
  · simp (config := {decide := true}) only [sourceDecodeCore, rawSingleOpt, singleStructureFormat,
      scaleExtract0, scaleExtract1, scaleExtract2, scaleExtract3, sizeInt0, sizeInt1,
      sizeInt2, sizeInt3, selemVal, structureOp, structureTag, StructureSize.bits,
      StructureLaneSize.bits, elementWidth0, ArmFull.assert, PreSail.assert, bind_assoc,
      pure_bind, bind_pure_unit, Bool.true_eq, Bool.false_eq_true, Bool.false_or, Bool.true_or,
      ↓reduceIte, toIndex5, tagRN, hq]
    rfl
  · rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [sourceDecodeCore, rawSingleOpt,
        singleStructureFormat, scaleExtract0, scaleExtract1, scaleExtract2, scaleExtract3,
        sizeInt0, sizeInt1,
        sizeInt2, sizeInt3, selemVal, structureOp, structureTag,
        StructureSize.bits, StructureLaneSize.bits, elementWidth1, ArmFull.assert,
        PreSail.assert, bind_assoc, pure_bind, bind_pure_unit, Bool.true_eq, Bool.false_eq_true,
        Bool.false_or, Bool.true_or, ↓reduceIte, toIndex5, tagRN, hq] <;> rfl
  · rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
      rcases bit1_cases S with rfl | rfl <;>
      simp (config := {decide := true}) only [sourceDecodeCore, rawSingleOpt,
        singleStructureFormat, scaleExtract0, scaleExtract1, scaleExtract2, scaleExtract3,
        sizeInt0, sizeInt1,
        sizeInt2, sizeInt3, selemVal, structureOp, structureTag,
        StructureSize.bits, StructureLaneSize.bits, elementWidth2, elementWidth3, ArmFull.assert,
        PreSail.assert, bind_assoc, pure_bind, bind_pure_unit, Bool.true_eq, Bool.false_eq_true,
        Bool.false_or, Bool.true_or, ↓reduceIte, toIndex5, tagRN, hq] <;> rfl
  · rcases bit1_cases L with rfl | rfl <;>
      rcases bit1_cases S with rfl | rfl <;>
      rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [sourceDecodeCore, rawSingleOpt,
        singleStructureFormat, scaleExtract0, scaleExtract1, scaleExtract2, scaleExtract3,
        sizeInt0, sizeInt1,
        sizeInt2, sizeInt3, selemVal, structureOp, structureTag,
        StructureSize.bits, StructureLaneSize.bits, elementWidth0, elementWidth1, elementWidth2,
        elementWidth3, ArmFull.assert, PreSail.assert, bind_assoc, pure_bind, bind_pure_unit,
        Bool.true_eq, Bool.false_eq_true, Bool.false_or, Bool.true_or, ↓reduceIte, toIndex5,
        tagRN, hq] <;> rfl

theorem decodeSingleNoWb_eq (site : Nat) (loc : String) (rt rn : BitVec 5) (size : BitVec 2)
    (S : BitVec 1) (scale : BitVec 2) (opc0 o2 R L Q : BitVec 1) (s : State) :
    sourceDecodeBase execute_aarch64_instrs_memory_vector_single_no_wb site loc rt rn size S
        (scale +++ opc0) o2 R L Q s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => singleModelN ((opc0 +++ R).toNat + 1) (L == 1#1) rt rn none
          (singleStructureFormat (L == 1#1) scale size S Q))
        (BtiStep.bumpsState [7, site] s) := by
  have h (u : Int) := sourceDecodeCore_eq execute_aarch64_instrs_memory_vector_single_no_wb site
    loc rt rn size S scale opc0 R L Q none u
  dsimp only [Option.elim, Option.isSome] at h
  simp only [sourceDecodeBase, h, __UNKNOWN_integer, Bind.bind, EStateM.bind, occLabel_run,
    PreSail.undefined_int_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
    BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, rawSingleOpt_eq _ (Nat.succ_pos _)]
  rfl

theorem decodeSinglePost_eq (site : Nat) (loc : String) (rt rn : BitVec 5) (size : BitVec 2)
    (S : BitVec 1) (scale : BitVec 2) (opc0 : BitVec 1) (rm : BitVec 5) (R L Q : BitVec 1)
    (s : State) :
    sourceDecodePost execute_aarch64_instrs_memory_vector_single_no_wb site loc rt rn size S
        (scale +++ opc0) rm R L Q s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => singleModelN ((opc0 +++ R).toNat + 1) (L == 1#1) rt rn (some rm)
          (singleStructureFormat (L == 1#1) scale size S Q))
        (BtiStep.bumpsState [site] s) := by
  have h := sourceDecodeCore_eq execute_aarch64_instrs_memory_vector_single_no_wb site
    loc rt rn size S scale opc0 R L Q (some rm) 0
  dsimp only [Option.elim, Option.isSome] at h
  simp only [sourceDecodePost, h, Bind.bind, EStateM.bind, occLabel_run,
    PreSail.undefined_int_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
    BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, rawSingleOpt_eq _ (Nat.succ_pos _)]
  rfl

end IsaWitness.ModelIface.Decode.FormsStep.SimdStructureSingleDecode
