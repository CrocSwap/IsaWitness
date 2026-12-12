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

private def wrAccess : Access := {fetch := false, read := false, write := true, aligned := true}
private theorem wrMapped : okResult (translate wCfg (memOf (SveWordExample.st 0xe400e000#32)) wrAccess 4094#64) =
    some (0x20ffe, none) := by
  have h : (match okResult (translate wCfg (memOf (SveWordExample.st 0xe400e000#32)) wrAccess 4094#64) with
    | some (pa, none) => pa == 0x20ffe | _ => false) = true := by rw [SveWordExample.memOf_st]; decide +kernel
  generalize okResult (translate wCfg (memOf (SveWordExample.st 0xe400e000#32)) wrAccess 4094#64) = o at h ⊢
  cases o with
  | none => cases h
  | some p =>
    obtain ⟨pa, u⟩ := p
    cases u with
    | some _ => cases h
    | none =>
      change (pa == 0x20ffe) = true at h
      rw [beq_iff_eq.mp h]

private theorem wrMissing : (translate wCfg
    (fun a => if a == 0x20ffe then 0xab#8 else memOf (SveWordExample.st 0xe400e000#32) a) wrAccess 4096#64).alts.all
    (fun a => match a.outcome, a.update with | .fault .., none => true | _, _ => false) = true := by
  rw [SveWordExample.memOf_st]
  decide +kernel

private theorem zeroBefore : (SveWordExample.st 0xe400e000#32).mem.get? 0x20ffe = some 0#8 := by
  change (memOfList (SveWordExample.descs 0xe400e000#32)).get? _ = _
  rw [get?_memOfList]
  decide +kernel

end IsaWitness.Chip.GB10.SveLate
