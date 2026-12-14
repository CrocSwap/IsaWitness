/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpToIntValue
public import IsaWitness.ModelIface.Decode.FormsStep.FpSimdPrecisionValue

/-!
# `FMOV` (general-purpose <-> FP register) execution model (D963)
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
open IsaWitness.ModelIface.Decode.FormsStep.FpExecution
open IsaWitness.ModelIface.Decode.FormsStep.FpSimdPrecisionValue
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.FpFmovGenValue

private theorem bit1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have hlt := b.isLt
  rcases (by omega : b.toNat = 0 ∨ b.toNat = 1) with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

def rd32 (n : BitVec 5) (r : Regs) : BitVec 32 :=
  if n.toNat = 31 then 0#32 else BitVec.extractLsb 31 0 ((r.gpr[n.toNat]?).getD 0)

def rd64 (n : BitVec 5) (r : Regs) : BitVec 64 :=
  if n.toNat = 31 then 0#64 else (r.gpr[n.toNat]?).getD 0

inductive Kind
  | single | double | halfW | halfX | top
  deriving DecidableEq

def Kind.fw : Kind → Nat
  | .single => 32 | .double => 64 | .halfW => 16 | .halfX => 16 | .top => 64

def Kind.iw : Kind → Nat
  | .single => 32 | .double => 64 | .halfW => 32 | .halfX => 64 | .top => 64

def Kind.part : Kind → Nat
  | .top => 1 | _ => 0

def readF : (k : Kind) → BitVec 5 → Regs → BitVec k.fw
  | .single, n, r => SimdReg.readV ⟨n.toNat, n.isLt⟩ 32 r
  | .double, n, r => SimdReg.readV ⟨n.toNat, n.isLt⟩ 64 r
  | .halfW, n, r => SimdReg.readV ⟨n.toNat, n.isLt⟩ 16 r
  | .halfX, n, r => SimdReg.readV ⟨n.toNat, n.isLt⟩ 16 r
  | .top, n, r => Parts.read true ⟨n.toNat, n.isLt⟩ r

def readI : (k : Kind) → BitVec 5 → Regs → BitVec k.iw
  | .single, n, r => rd32 n r
  | .double, n, r => rd64 n r
  | .halfW, n, r => rd32 n r
  | .halfX, n, r => rd64 n r
  | .top, n, r => rd64 n r

def writeF : (k : Kind) → BitVec 5 → BitVec k.fw → Prog
  | .single, d, v => SimdReg.writeV ⟨d.toNat, d.isLt⟩ (fun _ => v)
  | .double, d, v => SimdReg.writeV ⟨d.toNat, d.isLt⟩ (fun _ => v)
  | .halfW, d, v => SimdReg.writeV ⟨d.toNat, d.isLt⟩ (fun _ => v)
  | .halfX, d, v => SimdReg.writeV ⟨d.toNat, d.isLt⟩ (fun _ => v)
  | .top, d, v => SimdReg.writeV ⟨d.toNat, d.isLt⟩
      (fun r => Parts.write true ⟨d.toNat, d.isLt⟩ v r)

def op : Bool → FPConvOp
  | true => .FPConvOp_MOV_ItoF
  | false => .FPConvOp_MOV_FtoI

def movBody (k : Kind) (itoF : Bool) (d n : BitVec 5) : Prog :=
  BtiStep.bumps [4196, 4197] <|
    if itoF then .peek (readI k n) fun x =>
      writeF k d (Sail.BitVec.castWidth (Sail.BitVec.extractLsb x (k.fw - 1) 0))
    else .peek (readF k n) fun v => GprResult.prog [] d (fun _ => Sail.BitVec.zeroExtend v 64)

def program (k : Kind) (itoF : Bool) (d n : BitVec 5) : Prog :=
  checkFpen (.peek fpcrAt fun fpcr => askMerging (fun _ => fpcr) (fun _ => movBody k itoF d n))

def modelF (k : Kind) (d n : BitVec 5) : SailM Unit := do
  CheckFPEnabled64 ()
  let fpcr ← FPCR_read ()
  let _ ← IsMerging fpcr
  let _ ← (do
    let l ← occLabel 4196
    (Sail.BitVec.castWidth (m := k.fw)) <$> undefined_bitvector_at l k.fw)
  let _ ← (do
    let l ← occLabel 4197
    (Sail.BitVec.castWidth (m := k.iw)) <$> undefined_bitvector_at l k.iw)
  let v ← (Sail.BitVec.castWidth (m := k.fw)) <$> Vpart_read n.toNat k.part k.fw
  ArmFull.assert ((((k.fw : Int)) ≥b 0) && ((k.iw : Int) ≥b (k.fw : Int)))
    "sail-inputs/15-instrs64.sail:14284.63-14284.64"
  X_set d.toNat k.iw
    (Sail.BitVec.castWidth (Sail.BitVec.castWidth (m := k.iw) (Sail.BitVec.zeroExtend v k.iw)))

def modelI (k : Kind) (d n : BitVec 5) : SailM Unit := do
  CheckFPEnabled64 ()
  let fpcr ← FPCR_read ()
  let _ ← IsMerging fpcr
  let _ ← (do
    let l ← occLabel 4196
    (Sail.BitVec.castWidth (m := k.fw)) <$> undefined_bitvector_at l k.fw)
  let _ ← (do
    let l ← occLabel 4197
    (Sail.BitVec.castWidth (m := k.iw)) <$> undefined_bitvector_at l k.iw)
  let x ← (Sail.BitVec.castWidth (m := k.iw)) <$> X_read n.toNat k.iw
  ArmFull.assert ((0 ≤b ((k.fw : Int) -i 1)) && (((k.fw : Int) -i 1) <b (k.iw : Int)))
    "sail-inputs/15-instrs64.sail:14290.70-14290.71"
  Vpart_set d.toNat k.part k.fw
    (Sail.BitVec.castWidth (Sail.BitVec.castWidth (m := k.fw)
      (Sail.BitVec.extractLsb x (k.fw - 1) 0)))

private theorem vpart0_read (i : BitVec 5) (w : Nat) (hw : w = 16 ∨ w = 32 ∨ w = 64) (s : State) :
    Vpart_read (i.toNat : Int) ((0 : Nat) : Int) w s =
      .ok (SimdReg.readV ⟨i.toNat, i.isLt⟩ w s.regs) s := by
  have range : (((i.toNat : Int) ≥b 0) && ((i.toNat : Int) ≤b 31)) = true := by
    have hi := i.isLt; simp <;> omega
  rcases hw with rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Vpart_read, ArmFull.assert, PreSail.assert, range,
      readV_run ⟨i.toNat, i.isLt⟩ 16 (by unfold SimdReg.Width; decide),
      readV_run ⟨i.toNat, i.isLt⟩ 32 (by unfold SimdReg.Width; decide),
      readV_run ⟨i.toNat, i.isLt⟩ 64 (by unfold SimdReg.Width; decide), Bind.bind, EStateM.bind,
      Functor.map, EStateM.map, Sail.BitVec.castWidth_eq, Bool.false_eq_true, ↓reduceIte, pure,
      EStateM.pure] <;> rfl

private theorem vpart0_set (i : BitVec 5) (w : Nat) (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (v : BitVec w) (s : State) :
    Vpart_set (i.toNat : Int) ((0 : Nat) : Int) w v s = V_set (i.toNat : Int) w v s := by
  have range : (((i.toNat : Int) ≥b 0) && ((i.toNat : Int) ≤b 31)) = true := by
    have hi := i.isLt; simp <;> omega
  rcases hw with rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Vpart_set, ArmFull.assert, PreSail.assert, range,
      Bind.bind, EStateM.bind, Sail.BitVec.castWidth_eq, Bool.false_eq_true, ↓reduceIte, pure,
      EStateM.pure] <;> rfl

private theorem xset_run
    [hGpr : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
    [hGprRegs : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (d : BitVec 5) (w : Nat) (hw : w = 32 ∨ w = 64) (v : BitVec w) (s : State) :
    X_set (d.toNat : Int) w v s =
      (GprResult.prog [] d (fun _ => Sail.BitVec.zeroExtend v 64)).run s := by
  rw [hGpr.run]
  rcases hw with rfl | rfl
  · rw [hGprRegs.x_write32_total_spec _ _ _ d.isLt]
    by_cases hd : d.toNat = 31 <;>
      simp only [Forms.AddSubShift.writeX64, hd, ↓reduceIte, BtiStep.bumpsState,
        List.foldl_nil] <;> rfl
  · rw [hGprRegs.x_write64_total_spec _ _ _ d.isLt]
    by_cases hd : d.toNat = 31 <;>
      simp only [Forms.AddSubShift.writeX64, hd, ↓reduceIte, BtiStep.bumpsState, List.foldl_nil,
        Sail.BitVec.zeroExtend, BitVec.setWidth_eq] <;> rfl

theorem model_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    [hGpr : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
    [hGprRegs : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (k : Kind) (itoF : Bool) (d n : BitVec 5) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (if itoF then modelI k d n else modelF k d n) s = (program k itoF d n).run s := by
  rw [program, ← hSA.checkFpen_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0]
  cases itoF
  · simp only [Bool.false_eq_true, ↓reduceIte, modelF, CheckFPEnabled64]
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    cases h : AArch64_CheckFPEnabled () s with
    | error e t => simp only [Bind.bind, EStateM.bind, h]
    | ok v t =>
      cases v
      have same := hSA.checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 h
      have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
      simp only [Bind.bind, EStateM.bind, h, Prog.run, get, getThe, MonadStateOf.get, EStateM.get,
        fpcr_read_run, askMerging_run, merging_run _ t cfgT]
      have hu0 : (BtiStep.bumpsState (mergePlan (fpcrAt t.regs) t.regs).2 t).regs = s.regs := by
        rw [bumpsState_regs, same]
      generalize BtiStep.bumpsState (mergePlan (fpcrAt t.regs) t.regs).2 t = u0 at hu0 ⊢
      rw [movBody, bumps_run]
      have hb : BtiStep.bumpsState [4196, 4197] u0 = bumpState 4197 (bumpState 4196 u0) := rfl
      simp only [Bind.bind, EStateM.bind, occLabel_run, PreSail.undefined_bitvector_at,
        PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, hb]
      have hu : (bumpState 4197 (bumpState 4196 u0)).regs = s.regs := by
        rw [← hb, bumpsState_regs, hu0]
      generalize bumpState 4197 (bumpState 4196 u0) = u at hu ⊢
      have cfgU : ReadyBtiStep.ExecutionConfig u.regs := by rw [hu]; exact cfg
      have hTopR : Vpart_read (n.toNat : Int) ((1 : Nat) : Int) 64 u =
          .ok (Parts.read true ⟨n.toNat, n.isLt⟩ u.regs) u :=
        Parts.read_run true ⟨n.toNat, n.isLt⟩ u
      have hTopW (v : BitVec 64) : Vpart_set (d.toNat : Int) ((1 : Nat) : Int) 64 v u =
          V_set (d.toNat : Int) 128 (Parts.write true ⟨d.toNat, d.isLt⟩ v u.regs) u :=
        Parts.write_run true ⟨d.toNat, d.isLt⟩ v u
      cases k <;>
        dsimp only [Kind.part, Kind.fw, Kind.iw] <;>
        simp only [readF, readI, writeF, Prog.run, Bind.bind, EStateM.bind, get, getThe,
          MonadStateOf.get, EStateM.get, Bool.false_eq_true, ↓reduceIte,
          vpart0_read _ _ (by decide : (16:Nat) = 16 ∨ (16:Nat) = 32 ∨ (16:Nat) = 64),
          vpart0_read _ _ (by decide : (32:Nat) = 16 ∨ (32:Nat) = 32 ∨ (32:Nat) = 64),
          vpart0_read _ _ (by decide : (64:Nat) = 16 ∨ (64:Nat) = 32 ∨ (64:Nat) = 64), hTopR] <;>
        simp (config := { decide := true }) only [ArmFull.assert, PreSail.assert, ↓reduceIte,
          pure, EStateM.pure, Sail.BitVec.castWidth_eq,
          hGprRegs.x_read32_total_spec _ _ n.isLt, hGprRegs.x_read64_total_spec _ _ n.isLt,
          rd32, rd64, hTopW,
          vpart0_set _ _ (by decide : (16:Nat) = 16 ∨ (16:Nat) = 32 ∨ (16:Nat) = 64),
          vpart0_set _ _ (by decide : (32:Nat) = 16 ∨ (32:Nat) = 32 ∨ (32:Nat) = 64),
          vpart0_set _ _ (by decide : (64:Nat) = 16 ∨ (64:Nat) = 32 ∨ (64:Nat) = 64),
          xset_run _ _ (by decide : (32:Nat) = 32 ∨ (32:Nat) = 64),
          xset_run _ _ (by decide : (64:Nat) = 32 ∨ (64:Nat) = 64)]
      all_goals
        try simp only [Sail.BitVec.zeroExtend]
        first | rfl | rw [BitVec.setWidth_setWidth_of_le _ (by omega)]
  · simp only [↓reduceIte, modelI, CheckFPEnabled64]
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    cases h : AArch64_CheckFPEnabled () s with
    | error e t => simp only [Bind.bind, EStateM.bind, h]
    | ok v t =>
      cases v
      have same := hSA.checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 h
      have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
      simp only [Bind.bind, EStateM.bind, h, Prog.run, get, getThe, MonadStateOf.get, EStateM.get,
        fpcr_read_run, askMerging_run, merging_run _ t cfgT]
      have hu0 : (BtiStep.bumpsState (mergePlan (fpcrAt t.regs) t.regs).2 t).regs = s.regs := by
        rw [bumpsState_regs, same]
      generalize BtiStep.bumpsState (mergePlan (fpcrAt t.regs) t.regs).2 t = u0 at hu0 ⊢
      rw [movBody, bumps_run]
      have hb : BtiStep.bumpsState [4196, 4197] u0 = bumpState 4197 (bumpState 4196 u0) := rfl
      simp only [Bind.bind, EStateM.bind, occLabel_run, PreSail.undefined_bitvector_at,
        PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, hb]
      have hu : (bumpState 4197 (bumpState 4196 u0)).regs = s.regs := by
        rw [← hb, bumpsState_regs, hu0]
      generalize bumpState 4197 (bumpState 4196 u0) = u at hu ⊢
      have cfgU : ReadyBtiStep.ExecutionConfig u.regs := by rw [hu]; exact cfg
      have hTopR : Vpart_read (n.toNat : Int) ((1 : Nat) : Int) 64 u =
          .ok (Parts.read true ⟨n.toNat, n.isLt⟩ u.regs) u :=
        Parts.read_run true ⟨n.toNat, n.isLt⟩ u
      have hTopW (v : BitVec 64) : Vpart_set (d.toNat : Int) ((1 : Nat) : Int) 64 v u =
          V_set (d.toNat : Int) 128 (Parts.write true ⟨d.toNat, d.isLt⟩ v u.regs) u :=
        Parts.write_run true ⟨d.toNat, d.isLt⟩ v u
      cases k <;>
        dsimp only [Kind.part, Kind.fw, Kind.iw] <;>
        simp only [readF, readI, writeF, Prog.run, Bind.bind, EStateM.bind, get, getThe,
          MonadStateOf.get, EStateM.get, Bool.false_eq_true, ↓reduceIte,
          vpart0_read _ _ (by decide : (16:Nat) = 16 ∨ (16:Nat) = 32 ∨ (16:Nat) = 64),
          vpart0_read _ _ (by decide : (32:Nat) = 16 ∨ (32:Nat) = 32 ∨ (32:Nat) = 64),
          vpart0_read _ _ (by decide : (64:Nat) = 16 ∨ (64:Nat) = 32 ∨ (64:Nat) = 64), hTopR] <;>
        simp (config := { decide := true }) only [ArmFull.assert, PreSail.assert, ↓reduceIte,
          pure, EStateM.pure, Sail.BitVec.castWidth_eq,
          hGprRegs.x_read32_total_spec _ _ n.isLt, hGprRegs.x_read64_total_spec _ _ n.isLt,
          rd32, rd64, hTopW,
          vpart0_set _ _ (by decide : (16:Nat) = 16 ∨ (16:Nat) = 32 ∨ (16:Nat) = 64),
          vpart0_set _ _ (by decide : (32:Nat) = 16 ∨ (32:Nat) = 32 ∨ (32:Nat) = 64),
          vpart0_set _ _ (by decide : (64:Nat) = 16 ∨ (64:Nat) = 32 ∨ (64:Nat) = 64),
          xset_run _ _ (by decide : (32:Nat) = 32 ∨ (32:Nat) = 64),
          xset_run _ _ (by decide : (64:Nat) = 32 ∨ (64:Nat) = 64)]
      · exact hVS.writeV_run (n := 32) ⟨d.toNat, d.isLt⟩ (Or.inr (Or.inr (Or.inl rfl)))
          (fun _ => Sail.BitVec.extractLsb (rd32 n u.regs) 31 0) u cfgU
      · exact hVS.writeV_run (n := 64) ⟨d.toNat, d.isLt⟩ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          (fun _ => Sail.BitVec.extractLsb (rd64 n u.regs) 63 0) u cfgU
      · exact hVS.writeV_run (n := 16) ⟨d.toNat, d.isLt⟩ (Or.inr (Or.inl rfl))
          (fun _ => Sail.BitVec.extractLsb (rd32 n u.regs) 15 0) u cfgU
      · exact hVS.writeV_run (n := 16) ⟨d.toNat, d.isLt⟩ (Or.inr (Or.inl rfl))
          (fun _ => Sail.BitVec.extractLsb (rd64 n u.regs) 15 0) u cfgU
      · exact hVS.writeV_run (n := 128) ⟨d.toNat, d.isLt⟩ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          (fun r => Parts.write true ⟨d.toNat, d.isLt⟩
            (Sail.BitVec.extractLsb (rd64 n u.regs) 63 0) r) u cfgU
theorem execute_eq {real : Type} [SailReal real] (k : Kind) (itoF : Bool) (d n : BitVec 5)
    (mode : FPRounding) (u : Bool) :
    execute_aarch64_instrs_float_convert_int (real := real) d.toNat k.fw k.iw n.toNat
      (op itoF) k.part mode u = if itoF then modelI k d n else modelF k d n := by
  cases itoF <;> cases k <;> rfl


end IsaWitness.ModelIface.Decode.FormsStep.FpFmovGenValue
