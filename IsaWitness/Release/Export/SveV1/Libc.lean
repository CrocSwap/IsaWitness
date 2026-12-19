/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.Site
public import IsaWitness.Release.Export.SveV1.P

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1.Libc
open IsaWitness.ModelIface.Decode.SveV1
set_option autoImplicit false

theorem selectedAt {w : BitVec 32} {k : DeltaKey} (site : Site w k) :
    select w (some (-1)) = some (.extra k) := site.1

theorem bindingAt {w : BitVec 32} {k : DeltaKey} (site : Site w k) :
    IsaWitness.ModelIface.Decode.Binding w k.desc.see (handler w k) :=
  routes k w (maskOfSelection (selectedAt site))

theorem wordAt {bytes : BytePrograms} (mem : ByteFacts (inventory bytes))
    {w : BitVec 32} {k : DeltaKey} (site : Site w k)
    {s : State} (ready : Ready k s) : WordResult (inventory bytes k) w s :=
  wordOfSelection (registerFacts bytes) mem (selectedAt site) ready

end IsaWitness.Std.SveV1.Libc
