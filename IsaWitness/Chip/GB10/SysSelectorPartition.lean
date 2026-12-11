/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SysRctxOutcome
public import IsaWitness.Chip.GB10.SysGcsOutcome
public import IsaWitness.Chip.GB10.SysUnallocatedOutcome
public import IsaWitness.Chip.GB10.SysUndefinedOutcome
import all IsaWitness.Chip.GB10.SysRctxOutcome
import all IsaWitness.Chip.GB10.SysGcsOutcome
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SysInstructionKeys
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SysUndefinedKeys
public section
open IsaWitness.Std IsaWitness.Std.UserView.Decode
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The allocated EL0 SYS cache-maintenance selectors remaining after immediate Undefined, RCTX, and GCS. -/
def sysCacheKeys : List (BitVec 3 × BitVec 4 × BitVec 4 × BitVec 3) := [
  (3,7,4,1), (3,7,4,3), (3,7,4,4), (3,7,5,1), (3,7,10,1), (3,7,10,3), (3,7,10,5),
  (3,7,11,1), (3,7,12,1), (3,7,12,3), (3,7,12,5), (3,7,13,1), (3,7,13,3), (3,7,13,5),
  (3,7,14,1), (3,7,14,3), (3,7,14,5)]

/-- The four disjoint families exhaust the 220 allocated branches of the source dispatcher. -/
theorem gb10_sys_selector_audit :
    let families := sysEl0UndefinedKeys ++ (sysRctxKeys ++ (sysGcsKeys ++ sysCacheKeys))
    sysEl0UndefinedKeys.length = 197 ∧ sysRctxKeys.length = 4 ∧ sysGcsKeys.length = 2 ∧
      sysCacheKeys.length = 17 ∧ families.Nodup ∧ sysAllocatedKeys.Nodup ∧ sysAllocatedKeys.length = 220 ∧
      sysAllocatedKeys.all families.contains = true ∧ families.all sysAllocatedKeys.contains = true := by
  decide +kernel

theorem gb10_sys_allocated_cases {key : BitVec 3 × BitVec 4 × BitVec 4 × BitVec 3}
    (allocated : key ∈ sysAllocatedKeys) :
    key ∈ sysEl0UndefinedKeys ∨ key ∈ sysRctxKeys ∨ key ∈ sysGcsKeys ∨ key ∈ sysCacheKeys := by
  have yes := List.all_eq_true.mp gb10_sys_selector_audit.2.2.2.2.2.2.2.1 key allocated
  simpa only [List.contains_iff_mem, List.mem_append] using yes

end IsaWitness.Chip.GB10
end
