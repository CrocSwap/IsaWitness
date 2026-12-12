module
public import IsaWitness.Std.Arch.Translate.Internal.L2.DcS1
import IsaWitness.Std.Arch.Translate.Internal.L2.DcAlignment
import IsaWitness.Std.Arch.Translate.Internal.L2.DcPerms
import IsaWitness.Std.Arch.Translate.Internal.L2.DcAlt

namespace IsaWitness.Std.Translate.Proof

/-- The stage-one cache translation run, including real fault fields and descriptor updates. -/
public theorem s1translate_cache : StDcS1 :=
  s1translate_cache_of dc_checkPerms_ok dc_alignment_ok dc_leaf_alt

end IsaWitness.Std.Translate.Proof
