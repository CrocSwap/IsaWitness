/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.St1bBrModel
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Base
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Descriptor
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Store

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1.St1bBr
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 220000
set_option linter.unusedSectionVars false

variable [hZ : IsaWitness.ModelIface.ModelFacts.Kit.SimdReg.Facts]
variable [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hReg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
variable [hRun : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
variable [hSimd : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hAe : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hEnd : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hBti : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hTrap : IsaWitness.ModelIface.ModelFacts.Kit.SveAccess.Trap.Facts]
variable [hLen : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
variable [hGprRes : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hProg : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
variable [hAS : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts]
variable [hModel : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Add1.Facts]
variable [hSp : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
variable [hAlign : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
variable [hRange : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]

open Bytes

open MemStep SimdLength SimdAccess

theorem width_valid (x : Fields) : width x ∈ [8,16,32,64] := by
  have h : ∀ a : BitVec 2, Sail.Int.toNatChecked (Int.shiftl 8 a.toNat) ∈ [8,16,32,64] := by decide
  exact h x.size

theorem access_run {p vl : Nat} (x : Fields) (mask : BitVec p) (init : BitVec vl)
    (b off : BitVec 64) (s : State) (h : MemReady s)
    (len : (vl : Int) = lengthAt s.regs) (hp : p = Sail.Int.toNatChecked (Int.ediv vl 8)) :
    modelAccess x mask init b off s = (access x mask init b off).run s := by
  let run := fun (d : AccessDescriptor) (v : BitVec 64 × BitVec 64 × BitVec vl) =>
    modelStore mask v.2.2 (width x) (lanes x vl) (address (v.1, v.2.1)) d
  refine descriptor_run mask (width x) .MemOp_STORE true
    (fun d active => modelBase x.rn active (b, off, init) (fetch x vl) >>= run d)
    (fun d active => selectBase x.rn active (transfer x mask d (b,off) init)
      (.peek (base x.rn) fun ptr => .peek (offset x.rm) fun v =>
        readSized (zValue (zt x) vl) (transfer x mask d (ptr,v))))
    s h (width_valid x) ?_
  intro d active t ht
  obtain ⟨bound,bits⟩ := store_bounds vl (width x) p hp (width_valid x)
  have ok (ptr : BitVec 64 × BitVec 64) (src : BitVec vl) (u : State) :=
    store_run mask src (width x) (lanes x vl) (address ptr)
      d u (width_valid x) bound bits
  refine base_run x.rn active (b,off,init) (fetch x vl) (run d)
    _ _ t (config (ready h ht)) (fun u _ => ok (b,off) init u) ?_
  intro u hu
  have cfg := config (ready h (hu.trans ht))
  have hr := zRead_run (zt x) vl u cfg (by rw [hu, ht]; exact len)
  simp only [fetch, bind, EStateM.bind, readBase_run x.rn u cfg,
      hGpr.x_read64_total_spec _ _ x.rm.isLt,
    hProg.run_peek, readSized_run,
    Functor.map, EStateM.map, hr, Sail.BitVec.castWidth_eq, pure, EStateM.pure]
  exact ok (base x.rn u.regs, offset x.rm u.regs) (zValue (zt x) vl u.regs) _

private theorem checked (n : Nat) : Sail.Int.toNatChecked (n : Int) = n := by
  unfold Sail.Int.toNatChecked
  rw [ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]

private theorem after_run (x : Fields) (vl n p q : Nat) (mask : BitVec p) (b : BitVec 64)
    (s : State) (h : MemReady s) (len : (vl : Int) = lengthAt s.regs) (plen : p =
        Sail.Int.toNatChecked (Int.ediv vl 8))
    (hn : n = vl) (hq : q = p) :
    modelAfter x vl n (Sail.BitVec.castWidth mask : BitVec q) b s =
      (Prog.choose 6551 (.bits 64) fun off =>
        .choose 6552 (.bits vl) fun init => access x mask init b off).run s := by
  subst n q
  let r := bumpState 6551 s
  let t := bumpState 6552 r
  obtain ⟨off,ho⟩ := hDraw.undef_pure (.bits 64) trivial (nextLabel 6551 s) r
  obtain ⟨init, hi⟩ := hDraw.undef_pure (.bits vl) trivial (nextLabel 6552 r) t
  simp only [Undef.run, t, r] at hi ho
  simp only [modelAfter, hProg.run_choose, Undef.run, bind, EStateM.bind, hRun.occLabel_run,
    Functor.map, EStateM.map, hi, ho, Sail.BitVec.castWidth_eq]
  exact access_run x mask init b off t (ready h rfl) len plen

theorem finish_run (x : Fields) (vl : Nat) (s : State) (h : MemReady s)
    (len : (vl : Int) = lengthAt s.regs) :
    modelFinish x vl s = (finish x vl).run s := by
  let p := Sail.Int.toNatChecked (Int.ediv vl 8)
  have hp : (p : Int) = Int.ediv (Sail.Int.toNatChecked (lengthAt s.regs)) 8 := by
    rw [← len, checked]
    change (Sail.Int.toNatChecked ((vl : Int) / 8) : Int) = (vl : Int) / 8
    unfold Sail.Int.toNatChecked
    rw [ite_eq_left (by omega), Int.toNat_of_nonneg (by omega)]
  let t := bumpState 6550 s
  let u := BtiStep.bumpsState (lengthSites (streaming t.regs) t.regs) t
  have same : u.regs = s.regs := hBti.bumpsState_regs _ _
  obtain ⟨b,hb⟩ := hDraw.undef_pure (.bits 64) trivial (nextLabel 6550 s) t
  have read := pRead_run (pg x) p t (config (ready h rfl)) hp
  simp only [Undef.run, t, p] at hb read
  unfold finish
  rw [hProg.run_choose]
  simp only [modelFinish, Undef.run, readSized_run, bind, EStateM.bind,
    hRun.occLabel_run, Functor.map, EStateM.map, hb, read]
  exact after_run x vl (Sail.Int.toNatChecked vl) p (Sail.Int.toNatChecked p) (pValue
      (pg x) p t.regs) b u (ready h same)
    (by rw [same]; exact len) rfl (checked vl) (checked p)

end IsaWitness.Std.SveV1.St1bBr
