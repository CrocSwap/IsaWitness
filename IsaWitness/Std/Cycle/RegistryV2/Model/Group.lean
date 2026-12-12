/- SPDX-License-Identifier: Apache-2.0 -/
module

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

/-- Ordered source groups of the pinned A64 decoder. -/
inductive Group where
  | reserved
  | sme
  | unallocated1
  | sve
  | unallocated2
  | dataProcImm
  | branchExcSys
  | loadStore
  | dataProcReg
  | dataProcFPSIMD
  deriving DecidableEq

end
end IsaWitness.Std.Cycle.RegistryV2.Model
