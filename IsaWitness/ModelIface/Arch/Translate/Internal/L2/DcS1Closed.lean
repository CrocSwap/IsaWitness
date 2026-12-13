module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcS1
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcAlignment
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcPerms
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcAlt
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

namespace IsaWitness.Std.Translate.Proof

/-- The stage-one cache translation run, including real fault fields and descriptor updates. -/
public theorem s1translate_cache : StDcS1 :=
  s1translate_cache_of dc_checkPerms_ok dc_alignment_ok dc_leaf_alt

end IsaWitness.Std.Translate.Proof
