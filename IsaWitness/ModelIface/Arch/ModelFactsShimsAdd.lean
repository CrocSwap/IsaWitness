/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Shim.Part4
public import IsaWitness.ModelIface.Arch.ModelFactsShims
@[expose] public section

/-! Arch private (D850): the v10 names Arch's Pair and LS64 cones cite for the additive
`ModelFacts.Add.PairReads` fields, as export aliases of `IsaWitness.Shim.<name>` (as in
`Arch.ModelFactsShims`). -/

namespace IsaWitness.Std.UserView
export IsaWitness.Shim.IsaWitness.Std.UserView (memRead_readCfg okResult_singleton)
end IsaWitness.Std.UserView
namespace IsaWitness.Std.LdstKit
export IsaWitness.Shim.IsaWitness.Std.LdstKit (setX_reads baseProg_reads)
end IsaWitness.Std.LdstKit
namespace IsaWitness.Std.Translate.Proof
export IsaWitness.Shim.IsaWitness.Std.Translate.Proof (EvalTo.ofDetH el2Enabled_det)
end IsaWitness.Std.Translate.Proof
