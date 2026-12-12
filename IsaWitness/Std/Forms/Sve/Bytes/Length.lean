/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Std.Kit.Core.SuccessFrame
import IsaWitness.Std.Kit.Tools.ProjectionFrame

public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

open SimdLength

theorem length_occ (site : Nat) :
    Kit.Core.SuccessFrame.Preserves (fun s : State => lengthAt s.regs)
      (PreSail.occLabel site : SailM ChoiceLabel) := by
  intro s a t h
  cases h
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Forms.Sve.Bytes.length_occ" in
source_success_projection_frame read_length :
  (fun (va : BitVec 64) (acc : AccessDescriptor) => Mem_read va 1 acc)
    using (fun (s : SequentialState Regs oracleChoiceSource) => lengthAt s.regs)

end IsaWitness.Std.Forms.Sve.Bytes
end
