/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Model
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1.Bytes
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

open SimdLength

theorem length_occ (site : Nat) :
    Kit.Core.SuccessFrame.Preserves (fun s : State => lengthAt s.regs)
      (PreSail.occLabel site : SailM ChoiceLabel) := by
  intro s a t h
  cases h
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.SveV1.Bytes.length_occ" in
source_success_projection_frame read_length :
  (fun (va : BitVec 64) (acc : AccessDescriptor) => Mem_read va 1 acc)
    using (fun (s : SequentialState Regs oracleChoiceSource) => lengthAt s.regs)

end IsaWitness.Std.SveV1.Bytes
