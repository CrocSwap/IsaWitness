/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.MemAll
public import IsaWitness.ModelIface.Arch.Proof.SveV1.L.Access
public noncomputable section
open Lean Elab Command IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Direct in
run_cmd do
  ensureRef.set ensureLemma
  let _ ← proveIn ``ArmFull.Functions.AArch64_Abort (eT, eF)

/-!
# D2731 / D2739 / D2753: Hook all memory leaves into `Origins.Gen`
-/

open ArmFull ArmFull.Functions
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins

theorem orig_undef_bv (l : Sail.ConcurrencyInterfaceV1.ChoiceLabel) (n : Nat) :
    Orig OEL0 OEL0 (undefined_bitvector_at l n) := by
  unfold undefined_bitvector_at; exact orig_chooseAt _ l ors_EE

theorem orig_undef_bool (l : Sail.ConcurrencyInterfaceV1.ChoiceLabel) :
    Orig OEL0 OEL0 (undefined_bool_at l ()) := by
  unfold undefined_bool_at; exact orig_chooseAt _ l ors_EE

theorem memSingleReadDeps : MemSingleReadDeps where
  origUndefBV := orig_undef_bv
  origUndefBool := orig_undef_bool
  origUndefStatus l := Gen.ArmFull.Functions.undefined_PhysMemRetStatus l ()
  origHaveLSE2 := Gen.ArmFull.Functions.HaveLSE2Ext ()
  origAbort := GenN.ArmFull.Functions.AArch64_Abort
  origAlignFault := Gen.ArmFull.Functions.AlignmentFault
  origCU := Gen.ArmFull.Functions.ConstrainUnpredictableBool
  origImpdef := Gen.ArmFull.Functions.__IMPDEF_boolean
  origExtRead := Gen.ArmFull.Functions.HandleExternalReadAbort
  mrTagChecked va acc := (RLDirect.ArmFull.Functions.AArch64_AccessIsTagChecked va acc).1
  mrFailTx f b := (RLDirect.ArmFull.Functions.FailTransaction f b).1
  mrCheckTag d acc pt := (RLDirect.ArmFull.Functions.AArch64_CheckTag d acc pt).1
  mrTagFault va acc := (RLDirect.ArmFull.Functions.AArch64_TagCheckFault va acc).1
  mrSpeLS l acc d := (RLDirect.ArmFull.Functions.SPESampleLoadStore l acc d).1
  mrMemHasTx ma := (RLDirect.ArmFull.Functions.MemHasTransactionalAccess ma).1

theorem memSingleSetDeps : MemSingleSetDeps where
  origUndefBV := orig_undef_bv
  origUndefBool := orig_undef_bool
  origUndefStatus l := Gen.ArmFull.Functions.undefined_PhysMemRetStatus l ()
  origHaveLSE2 := Gen.ArmFull.Functions.HaveLSE2Ext ()
  origAbort := GenN.ArmFull.Functions.AArch64_Abort
  origAlignFault := Gen.ArmFull.Functions.AlignmentFault
  origCU := Gen.ArmFull.Functions.ConstrainUnpredictableBool
  origImpdef := Gen.ArmFull.Functions.__IMPDEF_boolean
  origExtWrite := Gen.ArmFull.Functions.HandleExternalWriteAbort
  mrTagChecked va acc := (RLDirect.ArmFull.Functions.AArch64_AccessIsTagChecked va acc).1
  mrFailTx f b := (RLDirect.ArmFull.Functions.FailTransaction f b).1
  mrCheckTag d acc pt := (RLDirect.ArmFull.Functions.AArch64_CheckTag d acc pt).1
  mrTagFault va acc := (RLDirect.ArmFull.Functions.AArch64_TagCheckFault va acc).1
  mrSpeLS l acc d := (RLDirect.ArmFull.Functions.SPESampleLoadStore l acc d).1
  mrMemHasTx ma := (RLDirect.ArmFull.Functions.MemHasTransactionalAccess ma).1

theorem memAtomicDeps : MemAtomicDeps where
  origUndefBV := orig_undef_bv
  origUndefStatus l := Gen.ArmFull.Functions.undefined_PhysMemRetStatus l ()
  origHaveLSE2 := Gen.ArmFull.Functions.HaveLSE2Ext ()
  origAlignEnf := Gen.ArmFull.Functions.AlignmentEnforced ()
  origUnaligned := Gen.ArmFull.Functions.AArch64_UnalignedAccessFaults
  origAbort := GenN.ArmFull.Functions.AArch64_Abort
  origAlignFault := Gen.ArmFull.Functions.AlignmentFault
  origExtRead := Gen.ArmFull.Functions.HandleExternalReadAbort
  origExtWrite := Gen.ArmFull.Functions.HandleExternalWriteAbort
  origBigEndian := Gen.ArmFull.Functions.BigEndian
  origHaveMTEStoreOnly := Gen.ArmFull.Functions.HaveMTEStoreOnlyExt ()
  origStoreOnlyTC := Gen.ArmFull.Functions.StoreOnlyTagCheckingEnabled
  origCU := Gen.ArmFull.Functions.ConstrainUnpredictableBool
  mrTagChecked va acc := (RLDirect.ArmFull.Functions.AArch64_AccessIsTagChecked va acc).1
  mrCheckTag d acc pt := (RLDirect.ArmFull.Functions.AArch64_CheckTag d acc pt).1
  mrTagFault va acc := (RLDirect.ArmFull.Functions.AArch64_TagCheckFault va acc).1
  mrSpeLS l acc d := (RLDirect.ArmFull.Functions.SPESampleLoadStore l acc d).1

theorem dataMemZeroDeps : DataMemZeroDeps where
  setDeps := memSingleSetDeps
  origIsDebug := Gen.ArmFull.Functions.IsDebugException
  mrTagAccess el := (RLDirect.ArmFull.Functions.AArch64_AllocationTagAccessIsEnabled el).1
  mrTagFault va acc := (RLDirect.ArmFull.Functions.AArch64_TagCheckFault va acc).1
  mrMemTx ma := (RLDirect.ArmFull.Functions.MemHasTransactionalAccess ma).1

namespace Gen.ArmFull.Functions

theorem AArch64_MemSingle_read__1 (address : BitVec 64) (size : Nat) (accdesc_in : AccessDescriptor)
    (aligned ispair : Bool) (hacc : accDataReadB accdesc_in = true) :
    Orig OEL0 OEL0 (ArmFull.Functions.AArch64_MemSingle_read__1 address size accdesc_in aligned ispair) :=
  orig_memSingle_read_b IsaWitness.Std.Translate.Proof.translateEquivV2 memSingleReadDeps
    address size accdesc_in aligned ispair hacc

theorem AArch64_MemSingle_set__1 (address : BitVec 64) (size : Nat) (accdesc_in : AccessDescriptor)
    (aligned ispair : Bool) (value_name : BitVec (size * 8)) (hacc : accDataWriteB accdesc_in = true) :
    Orig OEL0 OEL0 (ArmFull.Functions.AArch64_MemSingle_set__1 address size accdesc_in aligned ispair value_name) :=
  orig_memSingle_set_b IsaWitness.Std.Translate.Proof.translateEquivV2 memSingleSetDeps
    address size accdesc_in aligned ispair value_name hacc

theorem MemAtomic {k_size : Nat} (address : BitVec 64) (cmpoperand operand : BitVec k_size)
    (accdesc_in : AccessDescriptor) (hacc : accDataWriteB accdesc_in = true) :
    Orig OEL0 OEL0 (ArmFull.Functions.MemAtomic address cmpoperand operand accdesc_in) :=
  orig_memAtomic_b IsaWitness.Std.Translate.Proof.translateEquivV2 memAtomicDeps
    address cmpoperand operand accdesc_in hacc

theorem MemNF_read (address : BitVec 64) (size : Nat) (accdesc : AccessDescriptor)
    (hacc : accReadOrFetchNFB accdesc = true) :
    Orig OEL0 OEL0 (ArmFull.Functions.MemNF_read address size accdesc) :=
  orig_memNF_read address size accdesc hacc

theorem AArch64_MemZero (regval : BitVec 64) (cachetype : CacheType) :
    Orig OEL0 OEL0 (ArmFull.Functions.AArch64_MemZero regval cachetype) :=
  orig_memZero dataMemZeroDeps regval cachetype

end Gen.ArmFull.Functions
end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
