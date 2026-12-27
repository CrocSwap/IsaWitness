/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.PlainForm
public import IsaWitness.Release.TwoRun.Simd.VectorStorePages
public import IsaWitness.Release.TwoRun.Simd.VectorWrite

/-! The bank of vector registers, for a proof about a function: what an instruction reads and writes there
(`SimdBank`, `VectorWriteCore`, `VectorWrite`), which instructions touch registers alone (`PlainForm`), and what
one store of a vector register can do to the page tables (`VectorStorePages`). -/
