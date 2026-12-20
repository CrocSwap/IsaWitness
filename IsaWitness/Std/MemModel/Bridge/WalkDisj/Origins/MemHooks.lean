/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.MemAll
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.MemNoSEE
public noncomputable section
open Lean Elab Command IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Direct in
run_cmd do
  ensureRef.set ensureLemma
  let _ ← proveIn ``ArmFull.Functions.AArch64_Abort (eT, eF)

/-!
# D2758: Hook all 5 memory leaves (`OrigS OEL0S OEL0S OEL0S`) into `Origins.Gen`

Zero `ModelIface` internal/export imports: unpacks `OriginsSupply` from `OEL0S` via
`origS_oel0S_of_supply'` and pairs with `MemNoSEE`.
-/

open ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M)
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
open IsaWitness.ModelIface.Arch.Interface.OriginsSupply

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins

private abbrev toOrig (hSup : OriginsSupply) {α : Type} {p : M α}
    (h : OrigS OEL0S OEL0S OEL0S p) : Orig OEL0 OEL0 p :=
  orig_oel0_of_oel0S hSup (orig_of_origS h)

theorem orig_undef_bv (l : Sail.ConcurrencyInterfaceV1.ChoiceLabel) (n : Nat) :
    Orig OEL0 OEL0 (undefined_bitvector_at l n) := by
  unfold undefined_bitvector_at; exact orig_chooseAt _ l ors_EE

theorem orig_undef_bool (l : Sail.ConcurrencyInterfaceV1.ChoiceLabel) :
    Orig OEL0 OEL0 (undefined_bool_at l ()) := by
  unfold undefined_bool_at; exact orig_chooseAt _ l ors_EE

theorem memSingleReadDeps (hSup : OriginsSupply) : MemSingleReadDeps where
  origUndefBV := orig_undef_bv
  origUndefBool := orig_undef_bool
  origUndefStatus l := toOrig hSup (Gen.ArmFull.Functions.undefined_PhysMemRetStatus l ())
  origHaveLSE2 := toOrig hSup (Gen.ArmFull.Functions.HaveLSE2Ext ())
  origAbort va f := orig_of_origS (GenN.ArmFull.Functions.AArch64_Abort va f)
  origAlignFault acc := toOrig hSup (Gen.ArmFull.Functions.AlignmentFault acc)
  origCU u := toOrig hSup (Gen.ArmFull.Functions.ConstrainUnpredictableBool u)
  origImpdef s := toOrig hSup (Gen.ArmFull.Functions.__IMPDEF_boolean s)
  origExtRead st d sz acc := toOrig hSup (Gen.ArmFull.Functions.HandleExternalReadAbort st d sz acc)
  mrTagChecked va acc := (RLDirect.ArmFull.Functions.AArch64_AccessIsTagChecked va acc).1
  mrFailTx f b := (RLDirect.ArmFull.Functions.FailTransaction f b).1
  mrCheckTag d acc pt := (RLDirect.ArmFull.Functions.AArch64_CheckTag d acc pt).1
  mrTagFault va acc := (RLDirect.ArmFull.Functions.AArch64_TagCheckFault va acc).1
  mrSpeLS l acc d := (RLDirect.ArmFull.Functions.SPESampleLoadStore l acc d).1
  mrMemHasTx ma := (RLDirect.ArmFull.Functions.MemHasTransactionalAccess ma).1

theorem memSingleSetDeps (hSup : OriginsSupply) : MemSingleSetDeps where
  origUndefBV := orig_undef_bv
  origUndefBool := orig_undef_bool
  origUndefStatus l := toOrig hSup (Gen.ArmFull.Functions.undefined_PhysMemRetStatus l ())
  origHaveLSE2 := toOrig hSup (Gen.ArmFull.Functions.HaveLSE2Ext ())
  origAbort va f := orig_of_origS (GenN.ArmFull.Functions.AArch64_Abort va f)
  origAlignFault acc := toOrig hSup (Gen.ArmFull.Functions.AlignmentFault acc)
  origCU u := toOrig hSup (Gen.ArmFull.Functions.ConstrainUnpredictableBool u)
  origImpdef s := toOrig hSup (Gen.ArmFull.Functions.__IMPDEF_boolean s)
  origExtWrite st d sz acc := toOrig hSup (Gen.ArmFull.Functions.HandleExternalWriteAbort st d sz acc)
  mrTagChecked va acc := (RLDirect.ArmFull.Functions.AArch64_AccessIsTagChecked va acc).1
  mrFailTx f b := (RLDirect.ArmFull.Functions.FailTransaction f b).1
  mrCheckTag d acc pt := (RLDirect.ArmFull.Functions.AArch64_CheckTag d acc pt).1
  mrTagFault va acc := (RLDirect.ArmFull.Functions.AArch64_TagCheckFault va acc).1
  mrSpeLS l acc d := (RLDirect.ArmFull.Functions.SPESampleLoadStore l acc d).1
  mrMemHasTx ma := (RLDirect.ArmFull.Functions.MemHasTransactionalAccess ma).1

theorem memAtomicDeps (hSup : OriginsSupply) : MemAtomicDeps where
  origUndefBV := orig_undef_bv
  origUndefStatus l := toOrig hSup (Gen.ArmFull.Functions.undefined_PhysMemRetStatus l ())
  origHaveLSE2 := toOrig hSup (Gen.ArmFull.Functions.HaveLSE2Ext ())
  origAlignEnf := toOrig hSup (Gen.ArmFull.Functions.AlignmentEnforced ())
  origUnaligned acc va sz := toOrig hSup (Gen.ArmFull.Functions.AArch64_UnalignedAccessFaults acc va sz)
  origAbort va f := orig_of_origS (GenN.ArmFull.Functions.AArch64_Abort va f)
  origAlignFault acc := toOrig hSup (Gen.ArmFull.Functions.AlignmentFault acc)
  origExtRead st d sz acc := toOrig hSup (Gen.ArmFull.Functions.HandleExternalReadAbort st d sz acc)
  origExtWrite st d sz acc := toOrig hSup (Gen.ArmFull.Functions.HandleExternalWriteAbort st d sz acc)
  origBigEndian el := toOrig hSup (Gen.ArmFull.Functions.BigEndian el)
  origHaveMTEStoreOnly := toOrig hSup (Gen.ArmFull.Functions.HaveMTEStoreOnlyExt ())
  origStoreOnlyTC acc := toOrig hSup (Gen.ArmFull.Functions.StoreOnlyTagCheckingEnabled acc)
  origCU u := toOrig hSup (Gen.ArmFull.Functions.ConstrainUnpredictableBool u)
  mrTagChecked va acc := (RLDirect.ArmFull.Functions.AArch64_AccessIsTagChecked va acc).1
  mrCheckTag d acc pt := (RLDirect.ArmFull.Functions.AArch64_CheckTag d acc pt).1
  mrTagFault va acc := (RLDirect.ArmFull.Functions.AArch64_TagCheckFault va acc).1
  mrSpeLS l acc d := (RLDirect.ArmFull.Functions.SPESampleLoadStore l acc d).1

theorem dataMemZeroDeps (hSup : OriginsSupply) : DataMemZeroDeps where
  setDeps := memSingleSetDeps hSup
  origIsDebug f := toOrig hSup (Gen.ArmFull.Functions.IsDebugException f)
  mrTagAccess el := (RLDirect.ArmFull.Functions.AArch64_AllocationTagAccessIsEnabled el).1
  mrTagFault va acc := (RLDirect.ArmFull.Functions.AArch64_TagCheckFault va acc).1
  mrMemTx ma := (RLDirect.ArmFull.Functions.MemHasTransactionalAccess ma).1

namespace Gen.ArmFull.Functions

theorem AArch64_MemSingle_read__1 (address : BitVec 64) (size : Nat) (accdesc_in : AccessDescriptor)
    (aligned ispair : Bool) (hacc : accDataReadB accdesc_in = true) :
    OrigS OEL0S OEL0S OEL0S (_root_.ArmFull.Functions.AArch64_MemSingle_read__1 address size accdesc_in aligned ispair) :=
  origS_oel0S_of_supply
    (RLDirect.ArmFull.Functions.AArch64_MemSingle_read__1 address size accdesc_in aligned ispair).1
    (fun hSup => orig_memSingle_read_b hSup.1 (memSingleReadDeps hSup)
      address size accdesc_in aligned ispair hacc)
    (nosee_memSingle_read__1 address size accdesc_in aligned ispair)

theorem AArch64_MemSingle_set__1 (address : BitVec 64) (size : Nat) (accdesc_in : AccessDescriptor)
    (aligned ispair : Bool) (value_name : BitVec (size * 8)) (hacc : accDataWriteB accdesc_in = true) :
    OrigS OEL0S OEL0S OEL0S (_root_.ArmFull.Functions.AArch64_MemSingle_set__1 address size accdesc_in aligned ispair value_name) :=
  origS_oel0S_of_supply
    (RLDirect.ArmFull.Functions.AArch64_MemSingle_set__1 address size accdesc_in aligned ispair value_name).1
    (fun hSup => orig_memSingle_set_b hSup.1 (memSingleSetDeps hSup)
      address size accdesc_in aligned ispair value_name hacc)
    (nosee_memSingle_set__1 address size accdesc_in aligned ispair value_name)

theorem MemAtomic {k_size : Nat} (address : BitVec 64) (cmpoperand operand : BitVec k_size)
    (accdesc_in : AccessDescriptor) (hacc : accDataWriteB accdesc_in = true) :
    OrigS OEL0S OEL0S OEL0S (_root_.ArmFull.Functions.MemAtomic address cmpoperand operand accdesc_in) :=
  origS_oel0S_of_supply
    (RLDirect.ArmFull.Functions.MemAtomic address cmpoperand operand accdesc_in).1
    (fun hSup => orig_memAtomic_b hSup.1 (memAtomicDeps hSup)
      address cmpoperand operand accdesc_in hacc)
    (nosee_memAtomic address cmpoperand operand accdesc_in)

theorem MemNF_read (address : BitVec 64) (size : Nat) (accdesc : AccessDescriptor)
    (hacc : accReadOrFetchNFB accdesc = true) :
    OrigS OEL0S OEL0S OEL0S (_root_.ArmFull.Functions.MemNF_read address size accdesc) :=
  origS_oel0S_of_supply
    (RLDirect.ArmFull.Functions.MemNF_read address size accdesc).1
    (fun hSup => orig_memNF_read hSup address size accdesc hacc)
    (nosee_memNF_read address size accdesc)

theorem AArch64_MemZero (regval : BitVec 64) (cachetype : CacheType) :
    OrigS OEL0S OEL0S OEL0S (_root_.ArmFull.Functions.AArch64_MemZero regval cachetype) :=
  origS_oel0S_of_supply
    (RLDirect.ArmFull.Functions.AArch64_MemZero regval cachetype).1
    (fun hSup => orig_memZero hSup (dataMemZeroDeps hSup) regval cachetype)
    (nosee_memZero regval cachetype)

end Gen.ArmFull.Functions
end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
