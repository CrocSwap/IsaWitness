/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Kit.Translate.Internal.View

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Std.Mem.Store
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem host_sve : runVal (TranslationRegime EL0) (st false) = some .Regime_EL20 := by
  have h : (match runVal (TranslationRegime EL0) (st false) with
    | some .Regime_EL20 => true | _ => false) = true := by decide +kernel
  generalize runVal (TranslationRegime EL0) (st false) = o at h ⊢
  cases o with
  | none => cases h
  | some r => cases r <;> first | rfl | cases h

private theorem mapped : okResult (translate wCfg (memOf (st false)) readAccess 4094#64) =
    some (0x20ffe, none) := by
  have h : (match okResult (translate wCfg (memOf (st false)) readAccess 4094#64) with
    | some (pa, none) => pa == 0x20ffe | _ => false) = true := by rw [memOf_st]; decide +kernel
  generalize okResult (translate wCfg (memOf (st false)) readAccess 4094#64) = o at h ⊢
  cases o with
  | none => cases h
  | some p =>
    obtain ⟨pa, u⟩ := p
    cases u with
    | some _ => cases h
    | none =>
      change (pa == 0x20ffe) = true at h
      rw [beq_iff_eq.mp h]

private theorem missing : (translate wCfg (memOf (st false)) readAccess 4096#64).alts.all
    (fun a => match a.outcome with | .fault .. => true | _ => false) = true := by
  rw [memOf_st]
  decide +kernel

end IsaWitness.Chip.GB10
