/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiLateFaultTransfer
public import IsaWitness.Chip.GB10.Ld1bBiTakenPost
public import IsaWitness.Chip.GB10.SveSparseLoadTerminal
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Chip.GB10.Ld1bBiDrawCut
public import IsaWitness.Chip.GB10.Ld1bRegistryMemory
public import IsaWitness.Chip.GB10.SveFirstLoadFault
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Forms.Sve.Ld1bBi
namespace IsaWitness.Chip.GB10.Ld1bRegistry
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

public theorem late_fault_release {real : Type} [SailReal real] :
    (decoder Empty).select query = some ld1bBiKey ∧
    (∃ e, lookup inventory ld1bBiKey = some e ∧ WordResult e query.word (start 0x25 4094)) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 query.word) (start 0x25 4094) ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 query.word) (start 0x25 4094) := by
  exact selected_transfer 0x25 4094 late_fault_post

end IsaWitness.Chip.GB10.Ld1bRegistry
