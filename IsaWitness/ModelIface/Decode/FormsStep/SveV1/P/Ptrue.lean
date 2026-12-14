/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Fill
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Predicate
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Count
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1.Ptrue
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
  decode_PTRUE_P_S__ x.size 0#1 x.pattern x.pd

def generate (pd : Fin 16) (n lanes size : Nat) (count : Int) : Prog :=
  .choose 5414 (.bits n) fun init => Write.writeP pd (Fill.fill lanes (pbit size count) init)

def finish (pd : Fin 16) (vl width : Nat) (pat : BitVec 5) : Prog :=
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  let lanes := Sail.Int.toNatChecked (Int.ediv vl width)
  let size := Sail.Int.toNatChecked (Int.ediv width 8)
  let rest := Prog.bump 1743
    (generate pd n lanes size (SveCntb.elementsFor (Int.ediv vl width) pat))
  testRegs streaming (lengthSetup true rest) (lengthSetup false rest)

def body (bti : Bool) (x : Fields) : Prog :=
  withVL fun vl => gate bti (EodCases.eodW bti
    (checkSVE (finish (destination x) vl (width x) x.pattern)))

noncomputable def modelGenerate (pd : Fin 16) (n lanes size : Nat) (count : Int) : SailM Unit := do
  let init ← ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← occLabel 5414)
    (Sail.Int.toNatChecked n)) : SailM (BitVec (Sail.Int.toNatChecked n)))
  let result ← (do
    let mut acc := init
    for i in [0:lanes -i 1:1]i do
      acc ← Elem_set acc i size (pbit size count i)
    pure acc : SailM (BitVec (Sail.Int.toNatChecked n)))
  pure ()
  P_set pd.val n (Sail.BitVec.castWidth result)

theorem generate_run (pd : Fin 16) (n lanes size : Nat) (count : Int) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (hw : (n : Int) = Int.ediv (Sail.Int.toNatChecked (lengthAt s.regs)) 8)
    (bound : lanes * size ≤ n) :
    modelGenerate pd n lanes size count s = (generate pd n lanes size count).run s := by
  have checked : Sail.Int.toNatChecked (n : Int) = n := by
    unfold Sail.Int.toNatChecked
    rw [ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]
  obtain ⟨v, hv⟩ := hDraw.undef_pure (.bits n) trivial (nextLabel 5414 s) (bumpState 5414 s)
  have loop := Fill.fill_run lanes (pbit size count) v (bumpState 5414 s) bound
  simp only [Undef.run] at hv
  unfold modelGenerate
  rw [checked]
  simp only [generate, hProg.run_choose, Undef.run,
    bind, EStateM.bind, hRun.occLabel_run, Functor.map, EStateM.map, hv, Sail.BitVec.castWidth_eq]
  erw [loop]
  exact Write.writeP_run pd _ (bumpState 5414 s) cfg hw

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

theorem finish_run (pd : Fin 16) (vl width : Nat) (pat : BitVec 5) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (len : lengthAt s.regs = vl)
    (hw : width ∈ [8,16,32,64]) :
    (DecodePredCount pat width >>= modelGenerate pd (Sail.Int.toNatChecked (Int.ediv vl 8))
      (Sail.Int.toNatChecked (Int.ediv vl width)) (Sail.Int.toNatChecked (Int.ediv width 8))) s =
    (finish pd vl width pat).run s := by
  have valid : ValidImplementedVectorLength (lengthAt s.regs) := hLen.roundedLength_valid _ _
  obtain ⟨size, bound⟩ := sizes vl width (len ▸ valid) hw
  have widthOK : (width : Int) ∈ [8,16,32,64] := by
    simp at hw ⊢
    omega
  have cnt := decodePredCount_run s cfg pat width widthOK
  rw [len] at cnt
  let t := bumpState 1743 (BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s)
  have same : t.regs = s.regs := hBti.bumpsState_regs _ _
  have ready : ReadyBtiStep.ExecutionConfig t.regs := same.symm ▸ cfg
  have gen := generate_run pd _ _ _ (SveCntb.elementsFor (Int.ediv vl width) pat) t ready
    (by rw [same, len]; exact size) bound
  cases hs : streaming s.regs <;>
    simp only [finish, testRegs, hProg.run_test, cnt, hs, Bool.false_eq_true, ite_false, ite_true,
      hLen.lengthSetup_run, hProg.run_bump, bind, EStateM.bind] <;>
    simpa only [t, hs] using! gen

theorem execute_run (pd : Fin 16) (vl width : Nat) (pat : BitVec 5) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (len : lengthAt s.regs = vl)
    (hw : width ∈ [8,16,32,64])
    (on : (featureAt s.regs .FEAT_SVE || featureAt s.regs .FEAT_SME) = true) :
    execute_PTRUE_P_S__ vl pd.val width pat false s =
      (checkSVE (finish pd vl width pat)).run s := by
  have h := afterAccess s cfg on
    (DecodePredCount pat width >>= modelGenerate pd (Sail.Int.toNatChecked (Int.ediv vl 8))
      (Sail.Int.toNatChecked (Int.ediv vl width)) (Sail.Int.toNatChecked (Int.ediv width 8)))
    (finish pd vl width pat)
    (fun t ht => finish_run pd vl width pat t (ht.symm ▸ cfg) (by rw [ht, len]) hw)
  exact h

private theorem width_valid (x : Fields) : width x ∈ [8,16,32,64] := by
  have h : ∀ a : BitVec 2, Sail.Int.toNatChecked (Int.shiftl 8 a.toNat) ∈ [8,16,32,64] := by decide
  exact h x.size

theorem decode_eq (x : Fields) (s : State) (bti : Bool)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (hb : featureAt s.regs .FEAT_BTI = bti) :
    decodeBody x s = (body bti x).run s := by
  unfold decodeBody decode_PTRUE_P_S__ body
  apply withVL_run s cfg
  intro vl t valid len same
  have ht : ReadyBtiStep.ExecutionConfig t.regs := same.symm ▸ cfg
  have bt : featureAt t.regs .FEAT_BTI = bti := by rw [same, hb]
  have step (on : enabled t.regs = true) :=
    hEod.eod_bind bti (execute_PTRUE_P_S__ vl (destination x).val (width x) x.pattern false)
      (checkSVE (finish (destination x) vl (width x) x.pattern))
      t bt ht.aarch64 ht.aa64el0 (execute_run _ _ _ _ t ht (by rw [same, len]) (width_valid x) on)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at valid
  rcases valid with rfl | rfl | rfl | rfl | rfl <;>
    apply gate_run bti t ht bt <;> exact step

end IsaWitness.Std.SveV1.Ptrue
