/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CallNoSee
public import IsaWitness.ModelIface.Step.Cycle.Internal.NoSee.P21

/-! # `ModelCallsNoSee` proved (D812 / decision 235)

Discharges `IsaWitness.ModelIface.Step.CallNoSee.ModelCallsNoSee` from `NoSee.P21` plus
`MemAtomic` / `MemAtomicRCW`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Tools.NoUser IsaWitness.ModelIface.Step.CallNoSee
namespace IsaWitness.ModelIface.Step.CallNoSee
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
public section

source_no_user2 memAtomic_noSee :
  fun (k : Nat) (va : BitVec 64) (cmp op : BitVec k) acc =>
    MemAtomic va cmp op acc allowing NotSee

source_no_user2 memAtomicRCW_noSee :
  fun (k : Nat) (va : BitVec 64) (cmp op : BitVec k) acc =>
    MemAtomicRCW va cmp op acc allowing NotSee

open IsaWitness.ModelIface.Step.NoUserSum.ArmFull.Functions in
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
end IsaWitness.ModelIface.Step.CallNoSee
