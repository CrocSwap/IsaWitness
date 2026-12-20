/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.NoSEEGen
public noncomputable section
/-!
# D2758: Automatic `NoSEE` proofs for the 5 hand-proved memory leaves
-/

set_option Elab.async false
set_option maxRecDepth 100000

#nosee_direct_range ArmFull.Functions.AArch64_MemSingle_read__1 0 100000
#nosee_direct_range ArmFull.Functions.AArch64_MemSingle_set__1 0 100000
#nosee_direct_range ArmFull.Functions.MemAtomic 0 100000
#nosee_direct_range ArmFull.Functions.MemNF_read 0 100000
#nosee_direct_range ArmFull.Functions.AArch64_MemZero 0 100000

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
open ArmFull ArmFull.Functions

theorem nosee_memSingle_read__1 (address : BitVec 64) (size : Nat) (accdesc_in : AccessDescriptor)
    (aligned ispair : Bool) :
    NoSEE (AArch64_MemSingle_read__1 address size accdesc_in aligned ispair) :=
  NoSEEGen.ArmFull.Functions.AArch64_MemSingle_read__1 address size accdesc_in aligned ispair

theorem nosee_memSingle_set__1 (address : BitVec 64) (size : Nat) (accdesc_in : AccessDescriptor)
    (aligned ispair : Bool) (value_name : BitVec (size * 8)) :
    NoSEE (AArch64_MemSingle_set__1 address size accdesc_in aligned ispair value_name) :=
  NoSEEGen.ArmFull.Functions.AArch64_MemSingle_set__1 address size accdesc_in aligned ispair value_name

theorem nosee_memAtomic {k_size : Nat} (address : BitVec 64) (cmpoperand operand : BitVec k_size)
    (accdesc_in : AccessDescriptor) :
    NoSEE (MemAtomic address cmpoperand operand accdesc_in) :=
  NoSEEGen.ArmFull.Functions.MemAtomic address cmpoperand operand accdesc_in

theorem nosee_memNF_read (address : BitVec 64) (size : Nat) (accdesc : AccessDescriptor) :
    NoSEE (MemNF_read address size accdesc) :=
  NoSEEGen.ArmFull.Functions.MemNF_read address size accdesc

theorem nosee_memZero (regval : BitVec 64) (cachetype : CacheType) :
    NoSEE (AArch64_MemZero regval cachetype) :=
  NoSEEGen.ArmFull.Functions.AArch64_MemZero regval cachetype

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
