/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Trace
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Reading
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Stores
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.HeapMirror
/-! The seven writes of the warm trace as stores on any mirrored entry map. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export.CalleeSummary.Alloc Rep
open Push.Ent (le wr)
set_option autoImplicit false

theorem Ent.view27 (e : Ent) : e.viewAt 27 =
    wr (wr (wr (wr (wr (wr (wr e.V (e.sp - 32#64) 16 (le (e.g0[30] ++ e.g0[29])))
      (e.sp - 16#64) 8 (le e.g0[19])) (e.tls + 32#64) 8 (le (e.counter + 1#64)))
      e.base 8 (le 0#64)) (e.pg + 8#64) 8 (le e.next))
      (e.pg + 16#64) 4 (le (e.used + 1#32))) (e.base + 4#64) 2 (le (e.size.setWidth 16)) := rfl

theorem mirror27 {M : Mach} {sp tls x lb : BitVec 64} {V : BitVec 64 → Option (BitVec 8)}
    (h : (reading M sp tls V lb).Ok) (hx : V x = some (M.mem x)) :
    (reading M sp tls V lb).viewAt 27 x = some (warmMap M sp tls x) := by
  have spb := h.spLo
  have tb := h.tlsLo
  have pb := h.pgLo
  have bb := h.baseLo
  have nz := h.warm
  simp only [reading] at spb tb pb bb nz
  have h1 : (sp - 32#64).toNat + 16 ≤ 2^64 := by bv_omega
  have h2 : (sp - 16#64).toNat + 8 ≤ 2^64 := by bv_omega
  have h3 : (tls + 32#64).toNat + 8 ≤ 2^64 := by omega
  have h4 : (readLE M.mem (page M tls + 8#64) 8).toNat + 8 ≤ 2^64 := by omega
  have h5 : (page M tls + 8#64).toNat + 8 ≤ 2^64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h6 : (page M tls + 16#64).toNat + 4 ≤ 2^64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h7 : (readLE M.mem (page M tls + 8#64) 8 + 4#64).toNat + 2 ≤ 2^64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have cnt : (reading M sp tls V lb).counter = (threadPair M tls).truncate 64 := by
    apply BitVec.eq_of_toNat_eq
    simp [Ent.counter, reading, BitVec.extractLsb'_toNat]
  have sz : (reading M sp tls V lb).size.setWidth 16 = (inputSize M).truncate 16 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [Ent.size, reading, inputSize, hi]
    rfl
  rw [Ent.view27, cnt, sz]
  simp only [reading, warmMap, bodyMap, prefixMap, nz, ↓reduceIte]
  refine Push.wr_writeLE h7 (fun _ _ => rfl) (fun _ => ?_)
  refine Push.wr_writeLE h6 (fun _ _ => rfl) (fun _ => ?_)
  refine Push.wr_writeLE h5 (fun _ _ => rfl) (fun _ => ?_)
  refine Push.wr_writeLE h4 (fun _ _ => rfl) (fun _ => ?_)
  refine Push.wr_writeLE h3 (fun _ _ => rfl) (fun _ => ?_)
  refine Push.wr_writeLE h2 (fun _ _ => rfl) (fun _ => ?_)
  exact Push.wr_writeLE h1 (fun _ _ => rfl) (fun _ => hx)

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
