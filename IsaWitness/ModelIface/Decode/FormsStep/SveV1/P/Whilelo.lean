/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Flags
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Loop
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Predicate
public import IsaWitness.ModelIface.Decode.FormsStep.IntKit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1.Whilelo
open SimdAccess SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open IsaWitness.ModelIface.Decode.FormsStep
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
  decode_WHILELO_P_P_RR__ x.size x.rm x.sf 1#1 1#1 x.rn 0#1 x.pd

def commit {p : Nat} (pd : Fin 16) (w : Nat) (result : BitVec p) : Prog :=
  let nzcv := flags (Sail.BitVec.castWidth (Ones (n := p))) result w
  .setRegs (fun _ => IntKit.setNZCV nzcv) [.nzcv]
    (Write.writeP pd result)

def finish (pd : Fin 16) (vl w r : Nat) (rn rm : BitVec 5) : Prog :=
  let p := Sail.Int.toNatChecked (Int.ediv vl 8)
  let lanes := Sail.Int.toNatChecked (Int.ediv vl w)
  let size := Sail.Int.toNatChecked (Int.ediv w 8)
  .peek (operand r rn) fun lhs => .peek (operand r rm) fun rhs =>
    .choose 5232 (.bits p) fun init =>
      .skip (fun _ => List.replicate lanes 5233)
        (commit pd w (generate lanes size lhs rhs init))

def body (bti : Bool) (x : Fields) : Prog :=
  withVL fun vl => gate bti (EodCases.eodW bti
    (checkSVE (finish (destination x) vl (width x) (rsize x) x.rn x.rm)))

noncomputable def modelCommit {n : Nat} (pd : Fin 16) (p w : Nat)
    (result : BitVec n) : SailM Unit := do
  let mask : BitVec n := Sail.BitVec.castWidth (Ones (n := p))
  let nzcv ← PredTest mask result w
  let a ← readReg Register.PSTATE
  writeReg Register.PSTATE { a with N := Sail.BitVec.extractLsb nzcv 3 3 }
  let b ← readReg Register.PSTATE
  writeReg Register.PSTATE { b with Z := Sail.BitVec.extractLsb nzcv 2 2 }
  let c ← readReg Register.PSTATE
  writeReg Register.PSTATE { c with C := Sail.BitVec.extractLsb nzcv 1 1 }
  let d ← readReg Register.PSTATE
  writeReg Register.PSTATE { d with V := Sail.BitVec.extractLsb nzcv 0 0 }
  P_set pd.val p (Sail.BitVec.castWidth result)

noncomputable def modelTail {r : Nat} (pd : Fin 16) (p n lanes w : Nat)
    (lhs rhs : BitVec r) : SailM Unit := do
  let init ← ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← occLabel 5232)
    n) : SailM (BitVec n))
  let size := Sail.Int.toNatChecked (Int.ediv w 8)
  let (_, _, result) ← modelLoop lanes size lhs rhs init
  modelCommit pd p w result

noncomputable def modelFinish (pd : Fin 16) (vl w r : Nat) (rn rm : BitVec 5) : SailM Unit := do
  let p := Sail.Int.toNatChecked (Int.ediv vl 8)
  let lanes := Sail.Int.toNatChecked (Int.ediv vl w)
  let lhs ← ((Sail.BitVec.castWidth) <$> X_read rn.toNat r : SailM (BitVec r))
  let rhs ← ((Sail.BitVec.castWidth) <$> X_read rm.toNat r : SailM (BitVec r))
  modelTail pd p (Sail.Int.toNatChecked p) lanes w lhs rhs

theorem commit_run (pd : Fin 16) (p w : Nat) (result : BitVec p) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (hp : (p : Int) = Int.ediv (Sail.Int.toNatChecked (lengthAt s.regs)) 8)
    (hw : (w : Int) ∈ [8,16,32,64]) :
    modelCommit pd p w result s = (commit pd w result).run s := by
  let mask : BitVec p := Ones (n := p)
  let nzcv := flags mask result w
  let t : State := {s with regs := IntKit.setNZCV nzcv s.regs}
  have ready : ReadyBtiStep.ExecutionConfig t.regs :=
    ⟨cfg.el0, cfg.aarch64, cfg.aa64el0, cfg.noAArch32Above, cfg.implementationParameters⟩
  have wr := Write.writeP_run pd result t ready hp
  simp only [modelCommit, commit, hProg.run_setRegs, bind, EStateM.bind, flags_run _ _ _ s hw,
    PreSail.readReg_apply, PreSail.writeReg_apply, Register.PSTATE_get, Register.PSTATE_set,
    Sail.BitVec.castWidth_eq]
  exact wr

theorem tail_run {r : Nat} (pd : Fin 16) (p n lanes w : Nat) (lhs rhs : BitVec r)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (hp : (p : Int) = Int.ediv (Sail.Int.toNatChecked (lengthAt s.regs)) 8)
    (hn : n = p) (hw : (w : Int) ∈ [8,16,32,64])
    (bound : lanes * Sail.Int.toNatChecked (Int.ediv w 8) ≤ p) :
    modelTail pd p n lanes w lhs rhs s =
      (Prog.choose 5232 (.bits p) fun init =>
        .skip (fun _ => List.replicate lanes 5233)
          (commit pd w (generate lanes (Sail.Int.toNatChecked (Int.ediv w 8))
            lhs rhs init))).run s := by
  subst n
  let t := bumpState 5232 s
  let u := BtiStep.bumpsState (List.replicate lanes 5233) t
  have same : u.regs = s.regs := hBti.bumpsState_regs _ _
  obtain ⟨init, hv⟩ := hDraw.undef_pure (.bits p) trivial (nextLabel 5232 s) t
  simp only [Undef.run, t] at hv
  have h := commit_run pd p w (generate lanes (Sail.Int.toNatChecked (Int.ediv w 8)) lhs rhs init)
    u (same.symm ▸ cfg) (by rw [same]; exact hp) hw
  simp only [modelTail, hProg.run_choose, Undef.run, hProg.run_skip, bind, EStateM.bind,
    hRun.occLabel_run,
    Functor.map, EStateM.map, hv, Sail.BitVec.castWidth_eq, loop_run _ _ _ _ _ _ bound]
  exact h

private theorem sizes (vl width : Nat)
    (valid : ValidImplementedVectorLength (vl : Int)) (hw : width ∈ [8,16,32,64]) :
    (Sail.Int.toNatChecked (Int.ediv vl 8) : Int) = Int.ediv (Sail.Int.toNatChecked (vl : Int)) 8 ∧
    Sail.Int.toNatChecked (Int.ediv vl width) * Sail.Int.toNatChecked (Int.ediv width 8) ≤
      Sail.Int.toNatChecked (Int.ediv vl 8) := by
  have h : vl ∈ [128,256,512,1024,2048] := by
    simp [ValidImplementedVectorLength] at valid ⊢
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h hw
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl | rfl <;> decide

private theorem read_run (r : Nat) (idx : BitVec 5) (s : State) (hr : r = 32 ∨ r = 64) :
    X_read idx.toNat r s = .ok (operand r idx s.regs) s := by
  rcases hr with rfl | rfl
  · rw [hGpr.x_read32_total_spec _ _ idx.isLt]
    unfold operand
    split <;> rfl
  · rw [hGpr.x_read64_total_spec _ _ idx.isLt]
    simp [operand]

theorem finish_run (pd : Fin 16) (vl w r : Nat) (rn rm : BitVec 5) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (len : lengthAt s.regs = vl)
    (hw : w ∈ [8,16,32,64]) (hr : r = 32 ∨ r = 64) :
    modelFinish pd vl w r rn rm s = (finish pd vl w r rn rm).run s := by
  have valid : ValidImplementedVectorLength (lengthAt s.regs) := hLen.roundedLength_valid _ _
  obtain ⟨size, bound⟩ := sizes vl w (len ▸ valid) hw
  have widthOK : (w : Int) ∈ [8,16,32,64] := by simp at hw ⊢; omega
  let p := Sail.Int.toNatChecked (Int.ediv vl 8)
  let n := Sail.Int.toNatChecked (Int.ediv vl w)
  have checked : Sail.Int.toNatChecked (p : Int) = p := by
    unfold Sail.Int.toNatChecked
    rw [ite_eq_left (Int.natCast_nonneg p), Int.toNat_natCast]
  simp only [modelFinish, finish, hProg.run_peek, bind, EStateM.bind, Functor.map, EStateM.map,
    read_run _ _ _ hr, Sail.BitVec.castWidth_eq]
  exact tail_run pd p _ n w (operand r rn s.regs) (operand r rm s.regs) s cfg
    (by rw [len]; exact size) checked widthOK bound

theorem execute_run (pd : Fin 16) (vl w r : Nat) (rn rm : BitVec 5) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (len : lengthAt s.regs = vl)
    (hw : w ∈ [8,16,32,64]) (hr : r = 32 ∨ r = 64)
    (on : (featureAt s.regs .FEAT_SVE || featureAt s.regs .FEAT_SME) = true) :
    execute_WHILELO_P_P_RR__ vl pd.val w rm.toNat rn.toNat .Cmp_LT r true s =
      (checkSVE (finish pd vl w r rn rm)).run s := by
  exact afterAccess s cfg on (modelFinish pd vl w r rn rm) (finish pd vl w r rn rm)
    (fun t ht => finish_run pd vl w r rn rm t (ht.symm ▸ cfg) (by rw [ht, len]) hw hr)

private theorem width_valid (x : Fields) : width x ∈ [8,16,32,64] := by
  have h : ∀ a : BitVec 2, Sail.Int.toNatChecked (Int.shiftl 8 a.toNat) ∈ [8,16,32,64] := by decide
  exact h x.size

private theorem rsize_valid (x : Fields) : rsize x = 32 ∨ rsize x = 64 := by
  have h : ∀ a : BitVec 1, Sail.Int.toNatChecked (Int.shiftl 32 a.toNat) = 32 ∨
      Sail.Int.toNatChecked (Int.shiftl 32 a.toNat) = 64 := by decide
  exact h x.sf

theorem decode_eq (x : Fields) (s : State) (bti : Bool)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (hb : featureAt s.regs .FEAT_BTI = bti) :
    decodeBody x s = (body bti x).run s := by
  unfold decodeBody decode_WHILELO_P_P_RR__ body
  apply withVL_run s cfg
  intro vl t valid len same
  have ht : ReadyBtiStep.ExecutionConfig t.regs := same.symm ▸ cfg
  have bt : featureAt t.regs .FEAT_BTI = bti := by rw [same, hb]
  have step (on : enabled t.regs = true) :=
    hEod.eod_bind bti (execute_WHILELO_P_P_RR__ vl (destination x).val (width x)
      x.rm.toNat x.rn.toNat .Cmp_LT (rsize x) true)
      (checkSVE (finish (destination x) vl (width x) (rsize x) x.rn x.rm))
      t bt ht.aarch64 ht.aa64el0 (execute_run _ _ _ _ _ _ t ht (by rw [same, len])
        (width_valid x) (rsize_valid x) on)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at valid
  rcases valid with rfl | rfl | rfl | rfl | rfl <;>
    apply gate_run bti t ht bt <;> exact step

end IsaWitness.Std.SveV1.Whilelo
