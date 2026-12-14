/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Ld1bBrModel
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Base
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Descriptor
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Store

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1.Ld1bBr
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
variable [hPair : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
variable [hOk : IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1]

open Bytes

open MemStep SimdLength SimdAccess

theorem access_run {p vl : Nat} (x : Fields) (mask : BitVec p) (init : BitVec vl)
    (data : BitVec 8) (b off : BitVec 64) (s : State) (h : MemReady s)
    (len : (vl : Int) = lengthAt s.regs) (bound : p * 8 ≤ vl) :
    modelAccess x p mask init data b off s = (access x mask init data b off).run s := by
  let fetch : SailM (BitVec 64 × BitVec 64) := do
    let ptr ← modelReadBase x.rn
    let v ← X_read x.rm.toNat 64
    pure (ptr, v)
  let run := fun (d : AccessDescriptor) (v : BitVec 64 × BitVec 64) =>
    modelLoadPair mask (zt x) p (address v) d data init
  refine descriptor_run mask 8 .MemOp_LOAD true
    (fun d active => modelBase x.rn active (b, off) fetch >>= run d)
    (fun d active => selectBase x.rn active (transfer x mask init data d (b, off))
      (.peek (base x.rn) fun ptr => .peek (offset x.rm) fun v => transfer x mask init
          data d (ptr,v)))
    s h (by decide) ?_
  intro d active t ht
  have ok (ptr : BitVec 64 × BitVec 64) (u : State) (hu : u.regs = t.regs) :=
    pair_run mask (zt x) (address ptr) d data init u
      (config (ready h (hu.trans ht))) (by rw [hu, ht]; exact len) bound
  refine base_run x.rn active (b, off) fetch (run d)
    _ _ t (config (ready h ht)) (ok (b,off)) ?_
  intro u hu
  simp only [fetch, bind, EStateM.bind, readBase_run x.rn u (config (ready h (hu.trans ht))),
    hGpr.x_read64_total_spec _ _ x.rm.isLt, pure, EStateM.pure, hProg.run_peek]
  exact ok (base x.rn u.regs, offset x.rm u.regs) u hu

private theorem checked (n : Nat) : Sail.Int.toNatChecked (n : Int) = n := by
  unfold Sail.Int.toNatChecked
  rw [ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]

private theorem after_run (x : Fields) (vl n p q : Nat) (mask : BitVec p) (b : BitVec 64)
    (s : State) (h : MemReady s) (len : (vl : Int) = lengthAt s.regs) (bound : p * 8 ≤ vl)
    (hn : n = vl) (hq : q = p) :
    modelAfter x vl n p (Sail.BitVec.castWidth mask : BitVec q) b s =
      (Prog.choose 5924 (.bits vl) fun init =>
        .choose 5925 (.bits 8) fun data =>
          .choose 5926 (.bits 64) fun off => access x mask init data b off).run s := by
  subst n q
  let t := bumpState 5924 s
  let u := bumpState 5925 t
  let v := bumpState 5926 u
  obtain ⟨init, hi⟩ := hDraw.undef_pure (.bits vl) trivial (nextLabel 5924 s) t
  obtain ⟨data, hd⟩ := hDraw.undef_pure (.bits 8) trivial (nextLabel 5925 t) u
  obtain ⟨off, ho⟩ := hDraw.undef_pure (.bits 64) trivial (nextLabel 5926 u) v
  simp only [Undef.run, t, u, v] at hi hd ho
  simp only [modelAfter, hProg.run_choose, Undef.run, bind, EStateM.bind, hRun.occLabel_run,
    Functor.map, EStateM.map, hi, hd, ho, Sail.BitVec.castWidth_eq]
  exact access_run x mask init data b off v (ready h rfl) len bound

theorem finish_run (x : Fields) (vl : Nat) (s : State) (h : MemReady s)
    (len : (vl : Int) = lengthAt s.regs) :
    modelFinish x vl s = (finish x vl).run s := by
  let p := Sail.Int.toNatChecked (Int.ediv vl 8)
  have hp : (p : Int) = Int.ediv (Sail.Int.toNatChecked (lengthAt s.regs)) 8 := by
    rw [← len, checked]
    change (Sail.Int.toNatChecked ((vl : Int) / 8) : Int) = (vl : Int) / 8
    unfold Sail.Int.toNatChecked
    rw [ite_eq_left (by omega), Int.toNat_of_nonneg (by omega)]
  have bound : p * 8 ≤ vl := by
    rw [← len, checked] at hp
    change (p : Int) = (vl : Int) / 8 at hp
    omega
  let t := bumpState 5923 s
  let u := BtiStep.bumpsState (lengthSites (streaming t.regs) t.regs) t
  have same : u.regs = s.regs := hBti.bumpsState_regs _ _
  obtain ⟨b,hb⟩ := hDraw.undef_pure (.bits 64) trivial (nextLabel 5923 s) t
  have read := pRead_run (pg x) p t (config (ready h rfl)) hp
  simp only [Undef.run, t, p] at hb read
  unfold finish
  rw [hProg.run_choose]
  simp only [modelFinish, Undef.run, readSized_run, bind, EStateM.bind,
    hRun.occLabel_run, Functor.map, EStateM.map, hb, read]
  exact after_run x vl (Sail.Int.toNatChecked vl) p (Sail.Int.toNatChecked p) (pValue
      (pg x) p t.regs) b u (ready h same)
    (by rw [same]; exact len) bound (checked vl) (checked p)

end IsaWitness.Std.SveV1.Ld1bBr
