/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Tools.NoUser

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Tools.NoUser
namespace IsaWitness.ModelIface.Step.CallNoSee

@[expose] def NotSee : exception → Prop
  | .Error_See _ => False
  | _ => True

set_option autoImplicit false
/-- Named residual (D812): system-register / system-instruction dispatchers and memory-access roots
never end in `Error_See` (owned by `modsys`). -/
structure ModelCallsNoSee : Prop where
  sysRegRead : ∀ a b c d e t, NoUserBut NotSee (AArch64_SysRegRead a b c d e t)
  sysRegWrite : ∀ a b c d e t, NoUserBut NotSee (AArch64_SysRegWrite a b c d e t)
  sysRegRead128 : ∀ a b c d e t t2, NoUserBut NotSee (AArch64_SysRegRead128 a b c d e t t2)
  sysRegWrite128 : ∀ a b c d e t t2, NoUserBut NotSee (AArch64_SysRegWrite128 a b c d e t t2)
  sysInstr : ∀ a b c d e t, NoUserBut NotSee (AArch64_SysInstr a b c d e t)
  sysInstrWithResult : ∀ a b c d e t, NoUserBut NotSee (AArch64_SysInstrWithResult a b c d e t)
  sysInstr128 : ∀ a b c d e t t2, NoUserBut NotSee (AArch64_SysInstr128 a b c d e t t2)
  sysops : ∀ r a b c d e t, NoUserBut NotSee (execute_aarch64_instrs_system_sysops r a b c d e t)
  registerSystem : ∀ r a b c d e t,
    NoUserBut NotSee (execute_aarch64_instrs_system_register_system r a b c d e t)
  memRead : ∀ va size acc, NoUserBut NotSee (Mem_read va size acc)
  memReadP : ∀ va size acc p, NoUserBut NotSee (Mem_read__1 va size acc p)
  memSet : ∀ va size acc v, NoUserBut NotSee (Mem_set va size acc v)
  memSetP : ∀ va size acc p v, NoUserBut NotSee (Mem_set__1 va size acc p v)
  memSetPO : ∀ va size acc p hi v, NoUserBut NotSee (Mem_set__2 va size acc p hi v)
  memAtomic : ∀ {k : Nat} (va : BitVec 64) (cmp op : BitVec k) acc,
    NoUserBut NotSee (MemAtomic va cmp op acc)
  memAtomicRCW : ∀ {k : Nat} (va : BitVec 64) (cmp op : BitVec k) acc,
    NoUserBut NotSee (MemAtomicRCW va cmp op acc)
  memTagRead : ∀ va acc, NoUserBut NotSee (AArch64_MemTag_read va acc)
  memTagSet : ∀ va acc tag, NoUserBut NotSee (AArch64_MemTag_set va acc tag)
  memLoad64B : ∀ va acc, NoUserBut NotSee (MemLoad64B va acc)
  memStore64B : ∀ va v acc, NoUserBut NotSee (MemStore64B va v acc)
  memStore64BWithRet : ∀ va v acc, NoUserBut NotSee (MemStore64BWithRet va v acc)
  setExclusiveMonitors : ∀ va size, NoUserBut NotSee (AArch64_SetExclusiveMonitors va size)
  exclusiveMonitorsPass : ∀ va size, NoUserBut NotSee (AArch64_ExclusiveMonitorsPass va size)
  addGCSRecord : ∀ v, NoUserBut NotSee (AddGCSRecord v)
  loadCheckGCSRecord : ∀ v kind, NoUserBut NotSee (LoadCheckGCSRecord v kind)

end IsaWitness.ModelIface.Step.CallNoSee
