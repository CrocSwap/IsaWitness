/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Classified
public import IsaWitness.Std.Cycle.RegistryV2.Bind.PairAgreement
public import IsaWitness.Std.Cycle.RegistryV2.Bind.RetryEdges

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.Cycle IsaWitness.Std.RegistryV2.Sve
namespace Bind

def scopedRetry : Retry (X := Classified) (fun k : Key model => Entry k) where
  edge x k y j := (keyedRetry pinnedGroup true (agreement pinnedGroup)).edge x.query k y.query j
  ready x k e y j t := agreement pinnedGroup x.query k e y.query j t

end Bind

end
end IsaWitness.Std.RegistryV2
