/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.PlainForm
public import IsaWitness.Release.TwoRun.Simd.VectorStorePages
public import IsaWitness.Release.TwoRun.Simd.VectorWrite

/-! The bank of vector registers, for a proof about a function: what an instruction reads and writes there
(`SimdBank`, `VectorWriteCore`, `VectorWrite`), which instructions touch registers alone (`PlainForm`), and what
one store of a vector register can do to the page tables (`VectorStorePages`). -/

public section
namespace IsaWitness.Release.Export.TwoRunSimdBank
export _root_.IsaWitness.Std.Cycle (plainForm_registerOnly)
export _root_.IsaWitness.Std.Cycle (registerOnly_of_classified)
export _root_.IsaWitness.Std.Simd (read_put)
export _root_.IsaWitness.Std.Simd (read_other)
export _root_.IsaWitness.Std.Simd.Enabled (of_regs)
export _root_.IsaWitness.Std.Simd (enabled_iff_access)
export _root_.IsaWitness.Std.Simd.Enabled (checkFpen)
export _root_.IsaWitness.Std.Simd.Enabled (checkAdvSimd)
export _root_.IsaWitness.Std.Simd.Enabled (see)
export _root_.IsaWitness.Std.Simd (vectorRun)
export _root_.IsaWitness.Std.Simd (caseRun)
export _root_.IsaWitness.Std.Simd (writeBank)
export _root_.IsaWitness.Std.Simd (writeBankRd)
export _root_.IsaWitness.Std.Simd (writeTaken)
export _root_.IsaWitness.Std.Simd (s1Same)
export _root_.IsaWitness.Std.Simd (sameSeparation)
end IsaWitness.Release.Export.TwoRunSimdBank
