/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.Load
public import IsaWitness.Release.TwoRun.Simd.Sample

public section
namespace IsaWitness.Release.TwoRun.Simd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

open IsaWitness.Std.TwoRun
open IsaWitness.Forms.Impl.Forms.SimdFpImmediate (target)
open IsaWitness.Forms.Impl.Forms.SimdFpImmediate.Ldur
open IsaWitness.Forms.Impl.Forms.SimdFpUnsigned (transferSize)

theorem events_readStart (rn : BitVec 5) (s : State) :
    (readStart rn s).events = s.events := by
  have hs (ks u) : (skipState ks u).events = u.events := events_sites ks u
  have hd : (descriptorStart s).events = s.events := events_sites _ s
  unfold readStart
  split
  · unfold LdstKit.spCheckState
    rw [show ∀ n u, (bumpState n u).events = u.events from fun _ _ => rfl,
      hs, show ∀ n u, (bumpState n u).events = u.events from fun _ _ => rfl, hs]
    exact hd
  · rw [hs]
    exact hd

/-- Transfer the relation on the two actual memory calls through the decoder.
The read supplier need not equate values, and controls the error label.
The call arguments and both entry states are fixed by the two input states. -/
theorem ldur_pair {real : Type} [SailReal real] (er : Event → Event) (Se S : SLab)
    (x : Fields) (pc : Int) (w : IsaWitness.Forms.Impl.LdstKit.VectorTransferSize) {s t : State}
    (hw : transferSize x.high x.size = some w)
    (hr : UserReady form s) (hr' : UserReady form t)
    (he : LoadEnabled form.seeIndex x.rn s) (he' : LoadEnabled form.seeIndex x.rn t)
    (h : Stable S form.seeIndex (target x.rt)) (hp : ∀ l ∈ controls, l ∈ S.lab.pub)
    (hc : SampleStable S)
    (hread : SPairAt er Se S (fun _ _ => True)
      (loadRead w.bytes x.rn x.imm (seen form.seeIndex s))
      (loadRead w.bytes x.rn x.imm (seen form.seeIndex t))
      (readStart x.rn (seen form.seeIndex s)) (readStart x.rn (seen form.seeIndex t))) :
    SPairAt er Se (S.drop [.z (target x.rt)]) Eq
      (__DecodeA64 (real := real) pc (encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (encode x)) s t := by
  unfold SPairAt at hread ⊢
  rw [ldur_step x pc w hw hr he, ldur_step x pc w hw hr' he']
  cases hl : loadRead w.bytes x.rn x.imm (seen form.seeIndex s)
      (readStart x.rn (seen form.seeIndex s)) <;>
    cases hk : loadRead w.bytes x.rn x.imm (seen form.seeIndex t)
      (readStart x.rn (seen form.seeIndex t)) <;>
    rw [hl, hk] at hread
  · obtain ⟨_, ho, hs⟩ := hread
    refine ⟨rfl, ?_, slow_sample (sample_drop _ hc) (slow_write h hp _ _ hs)⟩
    simp only [SameObs, events_readStart, seen, events_load] at ho ⊢
    exact ho
  · exact False.elim hread
  · exact False.elim hread
  · obtain ⟨ee, ho, hs⟩ := hread
    refine ⟨ee, ?_, hs⟩
    simp only [SameObs, events_readStart, seen] at ho
    exact ho

end IsaWitness.Release.TwoRun.Simd
