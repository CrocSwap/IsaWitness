/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveWordImage
public import IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Kit.Translate.Internal.View

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Std.Mem.Store
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.SveLate
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The first byte store does not map the missing page at VA 4096. -/
private theorem wrWalkMissing :
    ∃ k l, (wCfg.walkFrom
      (fun a => if a == 0x20ffe then 0xab#8 else memOf (SveWordExample.st 0xe400e000#32) a)
      4096#64 4 wCfg.startLevel wCfg.tableBase0 {}).2 = .error (k, l) := by
  rw [SveWordExample.memOf_st]
  have missing : (match (wCfg.walkFrom
      (fun a => if a == 0x20ffe then 0xab#8 else (lookupList (SveWordExample.descs 0xe400e000#32) a).getD 0)
      4096#64 4 wCfg.startLevel wCfg.tableBase0 {}).2 with
    | .error _ => true | .ok _ => false) = true := by decide +kernel
  split at missing
  · rename_i pair eq
    exact ⟨pair.1,pair.2,eq⟩
  · contradiction

end IsaWitness.Chip.GB10.SveLate
