/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.OrrPair
public import IsaWitness.Release.Export.TwoRunSimdAndPair
public import IsaWitness.Release.Export.TwoRunSimdOrr
import IsaWitness.ModelIface.Core.Export.RealCarrier

public section
namespace IsaWitness.Release.Export.TwoRunSimd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Release.TwoRun.Simd
open IsaWitness.Forms.Impl.Forms.VectorLogical.OrrReg
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

export _root_.IsaWitness.Release.TwoRun.Simd (orr_pair)

theorem w_orr_pair :
    ∃ (real : Type) (_ : SailReal real) (_ : Event → Event) (S : SLab)
      (x : Fields) (_ : Int) (s t : State),
      Stable S form.seeIndex (dst x) ∧ (∀ l ∈ controls, l ∈ S.lab.pub) ∧
      UserReady form s ∧ UserReady form t ∧
      Enabled form.seeIndex s ∧ Enabled form.seeIndex t ∧ SLow S s t := by
  obtain ⟨R, ⟨inst⟩⟩ := IsaWitness.ModelIface.Core.Export.realCarrier
  obtain ⟨S, s, t, _, _, _, _, h, hp, _, hr, he, hs⟩ := vector_inputs 1 2
  exact ⟨R, inst, id, S, ⟨0, 1, 1, 3⟩, 4096, s, t, h _ _, hp,
    (hr _ orr_ready).1, (hr _ orr_ready).2, (he _).1, (he _).2, hs⟩

end IsaWitness.Release.Export.TwoRunSimd
