/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.LoadPair
public import IsaWitness.Release.Export.TwoRunSimdLoad
import IsaWitness.ModelIface.Core.Export.InstrFrameFacts
import IsaWitness.ModelIface.Core.Export.RealCarrier

public section
namespace IsaWitness.Release.Export.TwoRunSimd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.Release.TwoRun.Simd
open IsaWitness.Forms.Impl.Forms.SimdFpImmediate.Ldur
open IsaWitness.Forms.Impl.Forms.SimdFpUnsigned (transferSize)
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

open IsaWitness.Std.TwoRun
open IsaWitness.Forms.Impl.Forms.SimdFpImmediate (target)
export _root_.IsaWitness.Release.TwoRun.Simd (ldur_pair load_lanes)

/-- The same synthetic memory call supplies a paired outcome on either branch.
This checks joint inhabitation, independently of how a client proves a paired read. -/
theorem w_ldur_pair :
    ∃ (real : Type) (_ : SailReal real) (er : Event → Event) (Se S : SLab)
      (x : Fields) (_ : Int) (w : IsaWitness.Forms.Impl.LdstKit.VectorTransferSize) (s t : State),
      transferSize x.high x.size = some w ∧ UserReady form s ∧ UserReady form t ∧
      LoadEnabled form.seeIndex x.rn s ∧ LoadEnabled form.seeIndex x.rn t ∧
      Stable S form.seeIndex (target x.rt) ∧ (∀ l ∈ controls, l ∈ S.lab.pub) ∧
      SampleStable S ∧ SPairAt er Se S (fun _ _ => True)
        (loadRead w.bytes x.rn x.imm (seen form.seeIndex s))
        (loadRead w.bytes x.rn x.imm (seen form.seeIndex t))
        (readStart x.rn (seen form.seeIndex s)) (readStart x.rn (seen form.seeIndex t)) := by
  obtain ⟨R, ⟨inst⟩⟩ := IsaWitness.ModelIface.Core.Export.realCarrier
  let S : SLab := SLab.ofLab { pub := controls ++ [.bBool .SPESampleInFlight,
      .bBitVec_8 .SPESampleSubclass, .field ._PC, .vlow 3], pubMem := fun _ => True }
  have self (u : State) : SLow S u u :=
    ⟨⟨fun l _ => IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_refl
        (r := u.regs) (l := l) l (List.mem_singleton_self _),
      rfl, rfl, fun _ _ => rfl, trivial, trivial⟩, trivial, trivial⟩
  refine ⟨R, inst, id, S, S, ⟨3, 0, 0, 0, 3⟩, 4096, .double, start, start,
    rfl, ldur_ready, ldur_ready, ldur_enabled, ldur_enabled,
    ⟨fun _ _ h => h, fun _ h => h, fun _ h => h, fun _ _ h => h, fun _ _ h => h⟩,
    fun _ hl => List.mem_append_left _ hl,
    ⟨by decide, by decide, fun _ h => h, fun _ h => h⟩, ?_⟩
  let u := readStart 0 (seen form.seeIndex start)
  have obs (t : State) : SameObs id u t u t := by
    have empty : u.events.toList = [] := by
      unfold u
      rw [events_readStart]
      rfl
    exact ⟨t.events.toList, t.events.toList, by rw [empty, List.nil_append],
      by rw [empty, List.nil_append], rfl⟩
  let m := loadRead 8 0 0 (seen form.seeIndex start)
  change SPairAt id S S (fun _ _ => True) m m u u
  unfold SPairAt
  cases m u with
  | ok v t => exact ⟨trivial, obs t, self t⟩
  | error e t => exact ⟨rfl, obs t, self t⟩

end IsaWitness.Release.Export.TwoRunSimd
