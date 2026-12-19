/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.UserView.Interface.Abi

/-! EL0 register, permission and memory projections for instruction clients. -/
public section
namespace IsaWitness.UserView.Export.RawAbi
export _root_.IsaWitness.Std.UserView.Abi (VA View addr readLE read64 Readable MemAgree)
end IsaWitness.UserView.Export.RawAbi
