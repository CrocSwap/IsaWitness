/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunStpOffset
public import IsaWitness.Release.Export.TwoRunStpPre
public import IsaWitness.Release.Export.TwoRunStur
public import IsaWitness.Release.TwoRun.StoreReplayDefs
import IsaWitness.Release.TwoRun.StoreReplayWrite
import IsaWitness.Release.TwoRun.StorePreWrite
import IsaWitness.Release.Export.DrawsPure

public section
namespace IsaWitness.Release.TwoRun.Store
open IsaWitness.ModelIface.Model IsaWitness.Std
open IsaWitness.Forms.Impl.Forms.LoadStore
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
noncomputable section

open Replay StpOffset in
private theorem lanes (real : Type) [SailReal real] (pc : Int) :
    ∃ t, (__DecodeA64 (real := real) pc (data.encode ex) : SailM Unit) (Single.source 0) =
      .ok () t ∧ t.mem.get? 0x20000 = some 0 ∧ t.mem.get? 0x20004 = some 8 ∧
      t.mem.get? 0x2000c = some 0 := by
  have hd : ∃ d, draw (pairStart (seen form (Single.source 0))) d :=
    Export.DrawsPure.pure_AccessDescriptor _ _
  obtain ⟨d,h⟩ := hd
  obtain ⟨t,hw,hr,a,b,c⟩ := writes d
  have quiet : Register.SPESampleInFlight.get t.regs = false := by
    rw [hr]
    exact (scope0 d).noSPE
  refine ⟨t,?_,a,b,c⟩
  have finish (m : SailM Unit) (s : State) (ok : m s = .ok () t) :
      (m >>= fun _ => IsaWitness.Forms.Impl.LdstKit.speTail.run) s = .ok () t := by
    simp only [bind, EStateM.bind, ok]
    change (if Register.SPESampleInFlight.get t.regs then _ else Prog.done.run) t = _
    rw [quiet]
    rfl
  exact (stpOffsetStep ex _ _ _ _ _ (input d h) real pc).trans (finish _ _ hw)

open Pre StpPre in
private theorem updated (real : Type) [SailReal real] (pc : Int) :
    base ex.Rn (Single.source 0) = 8 ∧ ∃ t,
      (__DecodeA64 (real := real) pc (data.encode ex) : SailM Unit) (Single.source 0) =
        .ok () t ∧ base ex.Rn t = 0 := by
  have hd : ∃ d, draw (pairStart (seen form (Single.source 0))) d :=
    Export.DrawsPure.pure_AccessDescriptor _ _
  obtain ⟨d,h⟩ := hd
  obtain ⟨t,hw,hr⟩ := Pre.write d
  have qt : Register.SPESampleInFlight.get t.regs = false := by
    rw [hr]
    exact (scope0 d).noSPE
  have hi : Register.SPESampleInFlight.get (writeback ex.Rn 0 t).regs = false := qt
  refine ⟨by decide +kernel,writeback ex.Rn 0 t,?_,(stpPreWriteback ex.Rn 0).2 t⟩
  change preCall ex 0 (acc0 d) false (Single.source 0) (preState ex (Single.source 0)) =
    .ok () t at hw
  rw [stpPreStep _ _ _ _ _ _ (input d h), hw]
  simp only [preEnd, hi, Bool.false_eq_true, ↓reduceIte]

/-- Synthetic decoder checks for both pair lanes, an adjacent untouched address,
a changed pre-index base and a scalar store abort. -/
theorem storeReplay (real : Type) [SailReal real] (pc : Int) :
    (∃ t, (__DecodeA64 (real := real) pc (StpOffset.data.encode Replay.ex) : SailM Unit)
      (Single.source 0) = .ok () t ∧ t.mem.get? 0x20000 = some 0 ∧
      t.mem.get? 0x20004 = some 8 ∧ t.mem.get? 0x2000c = some 0) ∧
    (base Pre.ex.Rn (Single.source 0) = 8 ∧ ∃ t,
      (__DecodeA64 (real := real) pc (StpPre.data.encode Pre.ex) : SailM Unit)
        (Single.source 0) = .ok () t ∧ base Pre.ex.Rn t = 0) ∧
    (∃ t, (__DecodeA64 (real := real) pc (Stur.data.encode Single.ex) : SailM Unit)
        (Single.source 4096) = .error (.User (.Error_ExceptionTaken ())) t) := by
  obtain ⟨d,a,h,t,he⟩ := sturAbortInputs
  exact ⟨lanes real pc, updated real pc, t, (sturFault _ _ _ _ _ h real pc _ t).mpr he⟩
end
end IsaWitness.Release.TwoRun.Store
