/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.LdstSegments
public import IsaWitness.ModelIface.Decode.FixedBits
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.LoadStoreKits
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.AccDescAtomicOp

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.LdstKit
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.LdstSegments IsaWitness.ModelIface.Decode.LdstRouting
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit

variable
  [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts]

open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1
open IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts

abbrev EodDecodeEq {F : Type} (form : Form) (encode : F → BitVec 32)
    (D : Bool → F → Prog) (occs : List Nat) : Prop :=
  ∀ (b : Bool) (real : Type) [Sail.SailReal real] (x : F) (pc : Int) (s : State),
    UserReady form s → featureAt s.regs .FEAT_BTI = b →
    (__DecodeA64 (real := real) pc (encode x)) s =
      (BtiStep.decodePrefix form.seeIndex occs (D b x)).run s

abbrev btiProg (b : Bool) (p : Prog) : Prog := EodCases.eodW b p


abbrev ExecEqM {F : Type} (execBody : F → SailM Unit) (execSpec : F → Prog) : Prop :=
  ∀ (x : F) (s : State), MemReady s → execBody x s = (execSpec x).run s

theorem bti_eod_run {F : Type} {form : Form} {encode : F → BitVec 32}
    {execBody : F → SailM Unit} {execSpec : F → Prog} {occs : List Nat}
    (hdec : DecodeEq encode execBody form.seeIndex occs)
    (hexec : ExecEqM execBody execSpec) :
    EodDecodeEq form encode (fun b x => btiProg b (execSpec x)) occs := by
  intro b real _ x pc s ready hb
  rw [hdec real x pc s (ready_see form s ready)]
  have hm := memReady_decode form.seeIndex occs (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, btiProg]
  have hb' : featureAt (BtiStep.bumpsState occs
      { s with regs := Register.SEE.set form.seeIndex s.regs }).regs .FEAT_BTI = b := by
    simpa [bumpsState_regs, featureAt] using hb
  exact eod_bind b (execBody x) (execSpec x) _ hb' hm.nRW hm.aa64el0 (hexec x _ hm)

theorem bit_join1_eq_one {w : BitVec 32} (i : Nat) (hi : i < 32) (h : w.extractLsb' i 1 = 1#1) :
    BitVec.setWidth 1 (BitVec.join1 [BitVec.access w i]) = 1#1 := by
  have h1 : w.getLsbD i = true := by
    have := congrArg (fun v : BitVec 1 => v.getLsbD 0) h
    simpa [BitVec.getLsbD_extractLsb'] using this
  have h2 : w[i]! = true := by
    simpa [getElem!, decidableGetElem?, hi] using h1
  simp only [BitVec.access, BitVec.join1]
  rw [h2]; rfl

theorem int_bne31 (n : Nat) : ((n : Int) != 31) = (n != 31) := by
  rw [bne, bne]; congr 1
  exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)

theorem ldstTopOfMask {word mask value : BitVec 32} (h : word &&& mask = value)
    (hm : mask &&& LdstRouting.topMask = LdstRouting.topMask)
    (hv : value &&& LdstRouting.topMask = LdstRouting.topValue) :
    word &&& LdstRouting.topMask = LdstRouting.topValue :=
  LdstRouting.restrictTop h hm hv

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
