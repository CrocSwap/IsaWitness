/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.S3StoreByteCrossValueSat
import all IsaWitness.Chip.GB10.S3StoreByteCrossValueSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3ReadCrossValueSat
import all IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import IsaWitness.Std.Arch.Translate.Internal.Facts
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.Chip.GB10.SplitStore
open S3StoreOkSat S3StoreByteCrossValueSat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem host : c1.regime = .Regime_EL20 := by
  have h := (cfgAt_facts MappedRW.cfg_eq).choose_spec.regime
  have r : runVal (TranslationRegime EL0) s1 = some .Regime_EL20 := by rfl
  exact Option.some.inj (h.symm.trans r)

private theorem lowScope : InScope s1 0xff8#64 dacc c1 :=
  scopeAt _ (S3ReadCrossValueSat.cfgLow _ (by decide)) (by decide +kernel)
private theorem highScope : InScope s1 0x1000#64 dacc c1 :=
  scopeAt _ (S3ReadCrossValueSat.cfgLow _ (by decide)) (by decide +kernel)

end IsaWitness.Chip.GB10.SplitStore
