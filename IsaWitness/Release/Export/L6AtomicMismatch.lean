/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6AtomicReached
public import IsaWitness.Release.Export.L6AtomicTrace

public import IsaWitness.ModelIface.Step.Export.L6DataAtomic
public import IsaWitness.ModelIface.Step.Export.L6CasCut
public import IsaWitness.Release.L6.L4B.AtomicCasAligned

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.L6.L3A (ReadDescDisjoint ReadPAInjOn)
open IsaWitness.Release.L6.L4B IsaWitness.Std.Release
namespace IsaWitness.Std.Leak
open StoreLoop TypedMem
open IsaWitness.Cycle.Proof.L6.L3A (data_backed_at_call)
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TypedMem
variable [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
variable [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
variable [IsaWitness.ModelIface.Step.S3DcKit.Facts]
variable [IsaWitness.ModelIface.Step.S3Straddle.Facts]
variable [IsaWitness.ModelIface.Arch.S3Straddle.Facts]



variable [IsaWitness.ModelIface.Step.S3WriteP.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
variable {W : Footprint} {sX s t : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} {n : Nat} {old cmp op : BitVec (8*n)}
    (back : DataMemoryBacked sX) (inv : ExecInvW W sX s) (entry : MemPremises sX)
    (host : runVal (TranslationRegime EL0) sX = some .Regime_EL20) (wb : WBMap sX)
    (scope : InScope s va acc c) (atom : Atomic.AtomicAcc acc)
    (mso : featureAt s.regs .FEAT_MTE_STORE_ONLY = false)
    (width : SizeOK n) (aligned : IsAligned__1 va (n : Int) = true)
    (sep : ReadDescDisjoint sX)
include back inv entry host wb scope atom mso width aligned sep

theorem cas_mismatch_cut (cas : acc.modop = .MemAtomicOp_CAS) (ne : cmp ≠ old)
    (hr : (Mem.Call.atomic va cmp op acc).run s = .ok old t) :
    MemFaultCutV3 s t [(false, va, n)] (accBytes [(false, va, n)]).length [] := by
  obtain ⟨ax,post,path,_⟩ := atomic_reached back inv entry scope atom mso width aligned hr
  have fail := atomicCmpFail_cas_ne cas ne
  have frame := atomic_mismatch_frame inv scope.cfg atom sep post
    ((atomicCmpFail_eq_result _ _ _ op).symm.trans fail)
  obtain ⟨pref,t3,t2,_⟩ := atomic_path_events back inv wb host ax path
  simp only [fail, ↓reduceIte] at t3 t2
  exact (atomicFail_cutV3_of_trace pref t3 t2 frame).1

end TypedMem
end IsaWitness.Std.Leak
