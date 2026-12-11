module
public import IsaWitness.Std.Cycle.Proof.S3CallNoSee
public import IsaWitness.Std.Cycle.Proof.S3NoSee21

/-! # `ModelCallsNoSee` proved (decision 235)

The system-register / system-instruction dispatchers and the memory-access roots never end in `Error_See`: every
field is the `NoUserSum` summary of its model function (`S3NoSee*`), and `MemAtomic` / `MemAtomicRCW` (implicit
width) are walked here. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Tools.NoUser IsaWitness.Std.Cycle.Proof.CallNoSee
namespace IsaWitness.Std.Cycle.Proof.CallNoSee
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
public section

source_no_user2 memAtomic_noSee : fun (k : Nat) (va : BitVec 64) (cmp op : BitVec k) acc => MemAtomic va cmp op acc allowing NotSee
source_no_user2 memAtomicRCW_noSee : fun (k : Nat) (va : BitVec 64) (cmp op : BitVec k) acc => MemAtomicRCW va cmp op acc allowing NotSee

open IsaWitness.Std.Cycle.Proof.NoUserSum.ArmFull.Functions in
theorem modelCallsNoSee : ModelCallsNoSee where
  sysRegRead := AArch64_SysRegRead
  sysRegWrite := AArch64_SysRegWrite
  sysRegRead128 := AArch64_SysRegRead128
  sysRegWrite128 := AArch64_SysRegWrite128
  sysInstr := AArch64_SysInstr
  sysInstrWithResult := AArch64_SysInstrWithResult
  sysInstr128 := AArch64_SysInstr128
  sysops := execute_aarch64_instrs_system_sysops
  registerSystem := execute_aarch64_instrs_system_register_system
  memRead := Mem_read
  memReadP := Mem_read__1
  memSet := Mem_set
  memSetP := Mem_set__1
  memSetPO := Mem_set__2
  memAtomic := fun va cmp op acc => memAtomic_noSee _ va cmp op acc
  memAtomicRCW := fun va cmp op acc => memAtomicRCW_noSee _ va cmp op acc
  memTagRead := AArch64_MemTag_read
  memTagSet := AArch64_MemTag_set
  memLoad64B := MemLoad64B
  memStore64B := MemStore64B
  memStore64BWithRet := MemStore64BWithRet
  setExclusiveMonitors := AArch64_SetExclusiveMonitors
  exclusiveMonitorsPass := AArch64_ExclusiveMonitorsPass
  addGCSRecord := AddGCSRecord
  loadCheckGCSRecord := LoadCheckGCSRecord

end
end IsaWitness.Std.Cycle.Proof.CallNoSee
