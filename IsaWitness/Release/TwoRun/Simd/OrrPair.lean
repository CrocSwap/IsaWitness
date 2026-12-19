/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.Orr
public import IsaWitness.Release.TwoRun.Simd.Pair

public section
namespace IsaWitness.Release.TwoRun.Simd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

open IsaWitness.Std.TwoRun
open IsaWitness.Forms.Impl.Forms.VectorLogical.OrrReg

/-- The source vectors may be secret. Each side independently clears the access
checks. Only the destination Z register leaves the public footprint. -/
theorem orr_pair {real : Type} [SailReal real] (er : Event → Event) (S : SLab)
    (x : Fields) (pc : Int) {s t : State}
    (h : Stable S form.seeIndex (dst x)) (hp : ∀ l ∈ controls, l ∈ S.lab.pub)
    (hr : UserReady form s) (hr' : UserReady form t)
    (he : Enabled form.seeIndex s) (he' : Enabled form.seeIndex t) (hs : SLow S s t) :
    SPairAt er S (S.drop [.z (dst x)]) Eq
      (__DecodeA64 (real := real) pc (encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (encode x)) s t := by
  unfold SPairAt
  rw [orr_step x pc hr he, orr_step x pc hr' he']
  refine ⟨rfl, SameObs.nil ?_ ?_, slow_write h hp _ _
    (slow_sites h.occ _ (slow_access h.occ hp (slow_seen h hs)))⟩
  all_goals rw [events_write, events_sites, accessEnd, events_sites] <;> rfl

end IsaWitness.Release.TwoRun.Simd
