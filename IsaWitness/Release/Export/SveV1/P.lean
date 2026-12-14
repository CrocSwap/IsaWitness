/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.P.Cntb
public import IsaWitness.Release.Export.SveV1.P.Dup
public import IsaWitness.Release.Export.SveV1.P.Ptrue
public import IsaWitness.Release.Export.SveV1.P.Whilelo

public section
namespace IsaWitness.Std.SveV1
set_option autoImplicit false

theorem registerFacts (bytes : BytePrograms) : RegFacts (inventory bytes) :=
  ⟨cntbFacts, dupFacts, ptrueFacts, whileloFacts⟩

end IsaWitness.Std.SveV1
