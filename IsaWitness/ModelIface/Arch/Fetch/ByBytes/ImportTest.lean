/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.FetchByBytes
import IsaWitness.ModelIface.Core.P.Model.Closure.Core
import IsaWitness.ModelIface.Core.P.Model.Closure.CS

/-!
# Import test

`FetchByBytes` can be imported together with the closure modules. This file compiles only if no
two of them hold the same generated declaration in a form that Lean refuses to merge.
-/
