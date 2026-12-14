/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Fill
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Vector
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1.Dup
open SimdAccess SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
variable [hZ : IsaWitness.ModelIface.ModelFacts.Kit.SimdReg.Facts]
variable [hSp : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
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

def decodeBody (x : Fields) : SailM Unit :=
  decode_DUP_Z_R__ x.size x.rn x.zd

def finish (zd : Fin 32) (vl w : Nat) (rn : BitVec 5) : Prog :=
  .bump 5406 <| .peek (operand rn) fun v =>
    .choose 5407 (.bits vl) fun init =>
      Write.writeZ zd (Fill.fill (Sail.Int.toNatChecked (Int.ediv vl w))
        (fun _ => element w v) init)

def body (bti : Bool) (x : Fields) : Prog :=
  withVL fun vl => gate bti (EodCases.eodW bti
    (checkSVE (finish (destination x) vl (width x) x.rn)))

noncomputable def source (rn : BitVec 5) : SailM (BitVec 64) :=
  if rn.toNat == 31 then SP_read () else X_read rn.toNat 64

noncomputable def modelFill (vl w : Nat) (v : BitVec 64)
    (init : BitVec vl) : SailM (BitVec vl) := do
  let lanes := Sail.Int.toNatChecked (Int.ediv vl w)
  let mut acc := init
  for i in [0:lanes -i 1:1]i do
    acc ← Elem_set acc i w (element w v)
  pure acc

noncomputable def modelFinish (zd : Fin 32) (vl w : Nat) (rn : BitVec 5) : SailM Unit := do
  let _ ← undefined_bitvector_at (← occLabel 5406) 64
  let v ← source rn
  let init ← ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← occLabel 5407)
    (Sail.Int.toNatChecked vl)) : SailM (BitVec vl))
  let result ← modelFill vl w v init
  Z_set zd.val vl (Sail.BitVec.castWidth result)

private theorem source_run (rn : BitVec 5) (s : State) (el : s.regs.PSTATE.EL = 0#2) :
    source rn s = .ok (operand rn s.regs) s := by
  by_cases h : rn.toNat = 31
  · simp [source, operand, h, hSp.sp_read_el0 s el]
  · simp [source, operand, h, hGpr.x_read64_total_spec _ _ rn.isLt]

private theorem fill_run (vl w : Nat) (v : BitVec 64) (init : BitVec vl) (s : State) :
    modelFill vl w v init s =
      .ok (Fill.fill (Sail.Int.toNatChecked (Int.ediv vl w)) (fun _ => element w v) init) s := by
  have bound : Sail.Int.toNatChecked (Int.ediv vl w) * w ≤ vl := by
    change Sail.Int.toNatChecked ((vl : Int) / w) * w ≤ vl
    rw [← Int.natCast_ediv]
    unfold Sail.Int.toNatChecked
    rw [ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast]
    exact Nat.div_mul_le_self _ _
  have h := Fill.fill_run _ (fun _ => element w v) init s bound
  unfold modelFill
  simp only [bind, EStateM.bind]
  erw [h]
  rfl

theorem finish_run (zd : Fin 32) (vl w : Nat) (rn : BitVec 5) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (len : lengthAt s.regs = vl) :
    modelFinish zd vl w rn s = (finish zd vl w rn).run s := by
  have checked : Sail.Int.toNatChecked (vl : Int) = vl := by
    unfold Sail.Int.toNatChecked
    rw [ite_eq_left (Int.natCast_nonneg vl), Int.toNat_natCast]
  let t := bumpState 5406 s
  let u := bumpState 5407 t
  obtain ⟨_, hd⟩ := hDraw.undef_pure (.bits 64) trivial (nextLabel 5406 s) t
  obtain ⟨init, hv⟩ := hDraw.undef_pure (.bits vl) trivial (nextLabel 5407 t) u
  have hr := source_run rn t cfg.el0
  simp only [t, u, Undef.run] at hd hv hr
  unfold modelFinish
  rw [checked]
  simp only [finish, hProg.run_bump, hProg.run_peek, hProg.run_choose, Undef.run,
    bind, EStateM.bind, hRun.occLabel_run, Functor.map, EStateM.map, hd, hv, hr,
    Sail.BitVec.castWidth_eq, fill_run]
  exact Write.writeZ_run zd _ u cfg len.symm

theorem execute_run (zd : Fin 32) (vl w : Nat) (rn : BitVec 5) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (len : lengthAt s.regs = vl)
    (on : enabled s.regs = true) :
    execute_DUP_Z_R__ vl zd.val w rn.toNat s = (checkSVE (finish zd vl w rn)).run s :=
  afterAccess s cfg on (modelFinish zd vl w rn) (finish zd vl w rn)
    (fun t ht => finish_run zd vl w rn t (ht.symm ▸ cfg) (by rw [ht, len]))

theorem decode_eq (x : Fields) (s : State) (bti : Bool)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (hb : featureAt s.regs .FEAT_BTI = bti) :
    decodeBody x s = (body bti x).run s := by
  unfold decodeBody decode_DUP_Z_R__ body
  apply withVL_run s cfg
  intro vl t valid len same
  have ht : ReadyBtiStep.ExecutionConfig t.regs := same.symm ▸ cfg
  have bt : featureAt t.regs .FEAT_BTI = bti := by rw [same, hb]
  have step (on : enabled t.regs = true) :=
    hEod.eod_bind bti (execute_DUP_Z_R__ vl (destination x).val (width x) x.rn.toNat)
      (checkSVE (finish (destination x) vl (width x) x.rn))
      t bt ht.aarch64 ht.aa64el0 (execute_run _ _ _ _ t ht (by rw [same, len]) on)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at valid
  rcases valid with rfl | rfl | rfl | rfl | rfl <;>
    apply gate_run bti t ht bt <;> exact step

end IsaWitness.Std.SveV1.Dup
