/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.LoadDefs
public import IsaWitness.Release.TwoRun.Simd.PairDefs

@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.Simd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

open IsaWitness.Std.TwoRun IsaWitness.Std.LdstKit

/-- The register and state invariant must survive SIMD memory sampling.
Only the two sampling inputs must be public. -/
structure SampleStable (S : SLab) : Prop where
  flight : Loc.bBool .SPESampleInFlight ∈ S.lab.pub
  subclass : Loc.bBitVec_8 .SPESampleSubclass ∈ S.lab.pub
  reg : ∀ r, S.lab.inv r → S.lab.inv (speSIMDFP r)
  state : ∀ s, S.sinv s → S.sinv { s with regs := speSIMDFP s.regs }

end IsaWitness.Release.TwoRun.Simd
