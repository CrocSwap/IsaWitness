/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.LoadStore.PairOverlap
public import IsaWitness.ModelIface.Step.Kit.Memory.Internal.MemFeatureGate
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# LOAD/STORE kit: Exclusive Store CONSTRAINED UNPREDICTABLE overlap (`STXR*`, `STLXR*`)

Models `Unpredictable_DATAOVERLAP` (`Rs = Rt`, site `1193`) followed by `Unpredictable_BASEOVERLAP`
(`Rs = Rn ∧ Rn ≠ 31`, site `1190`) before `__ArmCertEndOfDecode ()`, producing an `EodCases`-ready
program and exact run theorem for all 6 single-register exclusive stores.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.MemStep IsaWitness.Std.EodCases
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit.ExclStoreCU

@[expose]
def cuStep (site : Nat) (overlap : Bool) (bti : Bool) (k : Bool → Prog) : Prog :=
  if overlap then
    .choose site (.range 0 2) fun rank =>
      match pairAction rank with
      | .stop => eodW bti (.raise fun _ => .Error_ExceptionTaken ())
      | .undefined => eodW bti (.raise fun _ => .Error_Undefined ())
      | .transfer unk => k unk
  else k false

@[expose]
def exclStoreCUProg (bti : Bool) (acqrel : Bool) (dsz : Nat) (Rn Rs Rt : BitVec 5) : Prog :=
  cuStep 1193 (Rs.toNat == Rt.toNat) bti fun rt_unk =>
  cuStep 1190 ((Rs.toNat == Rn.toNat) && (Rn.toNat != 31)) bti fun rn_unk =>
    eodW bti (exclStoreSingleProg acqrel dsz rn_unk rt_unk Rn Rs Rt)

end IsaWitness.Std.LdstKit.ExclStoreCU
