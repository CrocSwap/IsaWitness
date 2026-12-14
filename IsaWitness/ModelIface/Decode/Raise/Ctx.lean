module
public import IsaWitness.ModelIface.Decode.Raise.First
public import IsaWitness.ModelIface.Decode.Raise.Pattern
public import IsaWitness.ModelIface.Decode.Raise.Kit
public import IsaWitness.Base.Interface.Classify
public import IsaWitness.ModelIface.Decode.Interface.NonInventory
public import IsaWitness.ModelIface.Decode.Defs.NonInventoryData

/-! S7c: the context of a word outside the inventory and outside every enabled non-inventory root,
and the facts every decode clause proof uses. -/
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Decode.SimdRouting

namespace IsaWitness.ModelIface.Decode.Raise

public instance instNonInventoryDataDecode : IsaWitness.Std.Cycle.NonInventoryData :=
  IsaWitness.Std.Cycle.nonInventoryDataInst

/-- The S7c hypotheses on a word and a state. -/
public structure Ctx (w : BitVec 32) (s : State) : Prop where
  none : classifyForm w = none
  scope : OutsideInventoryEnabled s.regs w = false
  ready : DecodeReady s

/-- A non-inventory root whose pattern holds for `w` (and has no reserved cubes) is disabled. -/
public theorem disabled_of_scope {w : BitVec 32} {r : Regs}
    (scope : OutsideInventoryEnabled r w = false) (R : NonInvRoot) (hR : R ∈ nonInventoryRoots)
    (hm : w &&& R.mask = R.value) (hres : R.reserved = []) : R.enabled r = false := by
  have := List.any_eq_false.1 scope _ hR
  simpa [NonInvRoot.matches, hm, hres] using this

/-- No inventory form without reserved cubes has a pattern that holds for a word classified
`none`. -/
public theorem form_contra {w : BitVec 32} (hnone : classifyForm w = none) (f : Form)
    (hf : f ∈ allForms) (hm : w &&& f.mask = f.value) (hres : f.reserved = []) : False := by
  have := List.find?_eq_none.1 hnone f hf
  simp [matchesForm, hm, hres] at this

/-- A form whose pattern holds and that lies outside its reserved cubes contradicts `none`. -/
public theorem form_contra_res {w : BitVec 32} (hnone : classifyForm w = none) (f : Form)
    (hf : f ∈ allForms) (hm : w &&& f.mask = f.value)
    (hres : f.reserved.all (fun c => w &&& c.1 != c.2) = true) : False := by
  have := List.find?_eq_none.1 hnone f hf
  simp [matchesForm, hm, hres] at this

/-- A passing guard whose positive pattern is `(m, v)` puts the word in it. -/
public theorem pat_of {w : BitVec 32} (g : Guard) (m v : BitVec 32) (hp : Guard.pos g = (m, v))
    (hf : Guard.fits g = true) (test : g.test w = true) : w &&& m = v := by
  have := Guard.pos_sound w g hf test
  rw [hp] at this
  exact this

/-- A non-inventory root whose pattern holds for `w` and whose reserved cubes all miss `w` is
disabled. -/
public theorem disabled_of_scope_res {w : BitVec 32} {r : Regs}
    (scope : OutsideInventoryEnabled r w = false) (R : NonInvRoot) (hR : R ∈ nonInventoryRoots)
    (hm : w &&& R.mask = R.value) (hres : R.reserved.all (fun c => w &&& c.1 != c.2) = true) :
    R.enabled r = false := by
  have := List.any_eq_false.1 scope _ hR
  simpa [NonInvRoot.matches, hm, hres] using this

/-- Two patterns that hold join into one. -/
public theorem pat_join {w A B X Y : BitVec 32} (h1 : w &&& A = X) (h2 : w &&& B = Y) :
    w &&& (A ||| B) = X ||| Y := by
  rw [BitVec.and_or_distrib_left, h1, h2]

/-- A pattern whose fixed bits lie inside those of a pattern that holds also holds. -/
public theorem sub_pat {w A X M V : BitVec 32} (h : w &&& A = X) (hM : M &&& A = M)
    (hV : X &&& M = V) : w &&& M = V := by
  calc w &&& M = w &&& (A &&& M) := by rw [BitVec.and_comm A M, hM]
    _ = X &&& M := by rw [← BitVec.and_assoc, h]
    _ = V := hV

/-- A cube that disagrees with a pattern that holds on some bits `K` that both fix misses. -/
public theorem miss_cube {w A X : BitVec 32} (h : w &&& A = X) (K : BitVec 32) {m v : BitVec 32}
    (hKA : K &&& A = K) (hKm : K &&& m = K) (hk : X &&& K ≠ v &&& K) : (w &&& m != v) = true := by
  rw [bne_iff_ne]
  intro hw
  apply hk
  calc X &&& K = (w &&& A) &&& K := by rw [h]
    _ = w &&& K := by rw [BitVec.and_assoc, BitVec.and_comm A K, hKA]
    _ = (w &&& m) &&& K := by rw [BitVec.and_assoc, BitVec.and_comm m K, hKm]
    _ = v &&& K := by rw [hw]

variable [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [hAe : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
  [hVl : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
  [hBs : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [hRg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
include hEod hAe hVl hBs hRg

/-- The terminal fallback ends: `Error_Undefined`, or the pending branch-target exception. -/
public theorem fallback_ends_ready {s : State} (hr : DecodeReady s) :
    Ends terminalFallback s := by
  cases hq : (btiFault s && featureAt s.regs .FEAT_BTI)
  · refine Or.inl ⟨.Error_Undefined (), s, ?_, rfl⟩
    simp only [terminalFallback, bind, EStateM.bind, eod_quiet s hr.aarch64 hr.aa64el0 hq]
    rfl
  · obtain ⟨x, t, e0, b0⟩ := eod_bte s hr.aarch64 hr.aa64el0 hq
    have hb : btiFault s = true := by
      simp only [Bool.and_eq_true] at hq
      exact hq.1
    refine Or.inr ⟨hb, s, latched_self s, x, t, ?_, b0⟩
    simp only [terminalFallback, bind, EStateM.bind, e0]

public theorem fallback_ends {w : BitVec 32} {s : State} (c : Ctx w s) : Ends terminalFallback s :=
  fallback_ends_ready c.ready

end IsaWitness.ModelIface.Decode.Raise
