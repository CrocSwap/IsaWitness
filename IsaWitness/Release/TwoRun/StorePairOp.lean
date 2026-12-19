/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.StorePrefix

public section
namespace IsaWitness.Release.TwoRun.Store
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (Prog Form State Undef UserReady btiFault featureAt)
open IsaWitness.Forms.TwoRun IsaWitness.ModelIface LdstKit
set_option autoImplicit false
noncomputable section

theorem frontRegs (rn : BitVec 5) (s : State) : (front rn s).regs = s.regs := by
  unfold front
  split <;> simp only [advRegs]

theorem frontEvents (rn : BitVec 5) (s : State) : (front rn s).events = s.events := by
  unfold front
  split <;> simp only [advEvents]

theorem pairEvents (rn : BitVec 5) (s : State) : (pairState rn s).events = s.events := by
  simp only [pairState, pairStart, advEvents, frontEvents]

theorem pairRun (n : Nat) (rn rt rt2 : BitVec 5) (off : BitVec 64) (wb tc : Bool)
    (s : State) (D : AccessDescriptor) (hd : draw (pairStart s) D)
    (sp : rn.toNat = 31 → spBad s.regs = false)
    (lse : featureAt s.regs .FEAT_LSE2 = true) :
    (pairStoreProg n rn rt rt2 off false wb false false tc).run s =
      (do let _ ← pairCall n rt rt2 (base rn s + off) (descriptor tc D s) (bigEnd s.regs) s
          (wbTail rn wb false (base rn s + off)).run : SailM Unit) (pairState rn s) := by
  have sp' : rn.toNat = 31 → spBad (pairStart s).regs = false := sp
  unfold pairStoreProg
  rw [bumpRun, bumpRun, bumpRun]
  erw [accessRun rn tc (pairStart s) D hd sp']
  simp only [storeDataProg, Bool.false_and, Bool.false_eq_true, ↓reduceIte, peekRun,
    testRun, frontRegs, pairStart, advRegs, lse, bumpRun, bigEndProg, skipRun]
  rfl

theorem eodRun (b : Bool) (k : Prog) (s : State) (h : btiFault s = false) :
    (EodCases.eodW b k).run s = k.run s := by
  cases b
  · rfl
  · change (Prog.test btiFault _ k).run s = _
    rw [testRun, h]
    rfl

open Forms.LoadStore.StpOffset in
theorem offsetOp (b : Bool) (x : Fields) (s : State) (d : AccessDescriptor)
    (va : BitVec 64) (acc : AccessDescriptor) (be : Bool) (h : OffsetInput x s d va acc be) :
    (D b x).run (seen form s) =
      (do let _ ← offsetCall x va acc be s
          speTail.run : SailM Unit) (offsetState x s) := by
  change (EodCases.eodW b
    (pairStoreProg (dsz x) x.Rn x.Rt x.Rt2 (offset x) false false false false (tc x))).run _ = _
  rw [eodRun _ _ _ h.bti, pairRun _ _ _ _ _ _ _ _ d h.drawn h.sp h.lse,
    h.address, h.access, h.endian]
  rfl

end
end IsaWitness.Release.TwoRun.Store
