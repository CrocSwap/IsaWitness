/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4Stmt
public import IsaWitness.ModelIface.Arch.DecodeLocal

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

omit hMF in
private def ntSet : BitVec 64 := BitVec.ofNat 64 (1 <<< 16)

omit hMF in
private def ntFaultAt (r : Regs) : Bool :=
  featureAt r .FEAT_BBM &&
    (Register.__block_bbm_implemented.get r == 1 || Register.__block_bbm_implemented.get r == 2)

-- CORE: cfgAt uses a bit-16-set descriptor. Every other descriptor uses the same register policy.
set_option maxRecDepth 8192 in
private theorem nt_eval (d : BitVec 64) (s : State) :
    AArch64_BlocknTFaults 0#1 d s = .ok (d.getLsbD 16 && ntFaultAt s.regs) s := by
  have bit := Decode.singletonAccess d 16 (by decide)
  have pass :
      ArmFull.assert (16 <b Sail.BitVec.length d) "sail-inputs/03-v8_base.sail:24866.34-24866.35" =
        (pure () : SailM Unit) := rfl
  have policy : __IMPDEF_boolean "BBM level 1 or 2 support nT bit causes Translation Fault" s =
      .ok true s := rfl
  have levels :
      __IMPDEF_integer "Block BBM support level" s =
        .ok (Register.__block_bbm_implemented.get s.regs) s := rfl
  cases feature : featureAt s.regs .FEAT_BBM <;>
    simp only [AArch64_BlocknTFaults, HaveBlockBBM, feature_run, feature, ntFaultAt,
      AArch64_BlockBBMSupportLevel, levels, policy, pass, bind, EStateM.bind, pure, EStateM.pure,
      BitVec.reduceBEq, bit, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.true_and, Bool.and_true] <;>
    cases d.getLsbD 16 <;>
    cases (Register.__block_bbm_implemented.get s.regs == 1 ||
      Register.__block_bbm_implemented.get s.regs == 2) <;> rfl

theorem nt_ok : StNT := by
  intro s s0 va c wp0 w hyp d t ht
  have ref : runVal (AArch64_BlocknTFaults 0#1 ntSet) s = some c.nTFault := hyp.facts.nT
  have reference : ntFaultAt s.regs = c.nTFault := by
    unfold runVal at ref
    rw [nt_eval] at ref
    simpa only [show ntSet.getLsbD 16 = true from rfl, Bool.true_and, Option.some.injEq] using ref
  refine ⟨d.getLsbD 16 && c.nTFault, t, ?_, Frame.refl t, rfl⟩
  rw [nt_eval, ht, ← hyp.regs, reference]


end IsaWitness.Std.Translate.Proof
