/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Base.Decode.SimdSegments
public import IsaWitness.Std.Forms.ScalarFP.ConvertForms
public import IsaWitness.Std.Forms.ScalarFP.ToIntValue
public import IsaWitness.Std.Forms.VectorArithmetic.Parts
public import IsaWitness.Std.Forms.ScalarFP.FmovGenValue.Defs
import all IsaWitness.Std.Forms.ScalarFP.FmovGenValue.Defs

@[expose] public section

/-! FMOV (general): the bit moves between a general register and a SIMD&FP register (`FPConvOp_MOV_ItoF`,
`FPConvOp_MOV_FtoI`): W/S, X/D, W/H and X/H (FEAT_FP16), and X to or from `V[n].D[1]`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
open IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.ScalarFP.FmovGen

/-- The move itself. -/
def movBody (k : Kind) (itoF : Bool) (d n : BitVec 5) : Prog :=
  if itoF then .peek (readI k n) fun x => writeF k d (Sail.BitVec.castWidth (m := k.fw) (Sail.BitVec.extractLsb x (k.fw - 1) 0))
  else .peek (readF k n) fun v => GprResult.prog [] d (fun _ => Sail.BitVec.zeroExtend v 64)

noncomputable def program (k : Kind) (itoF : Bool) (d n : BitVec 5) : Prog :=
  checkFpen (.peek fpcrAt fun fpcr => askMerging (fun _ => fpcr) fun _ =>
    BtiStep.bumps [4196, 4197] (movBody k itoF d n))

theorem vpart0_read (i : BitVec 5) (w : Nat) (hw : w = 16 ∨ w = 32 ∨ w = 64) (s : State) :
    Vpart_read (i.toNat : Int) ((0 : Nat) : Int) w s = .ok (SimdReg.readV ⟨i.toNat, i.isLt⟩ w s.regs) s := by
  have range : (((i.toNat : Int) ≥b 0) && ((i.toNat : Int) ≤b 31)) = true := by
    have hi := i.isLt
    simp <;> omega
  rcases hw with rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [Vpart_read, ArmFull.assert, PreSail.assert, range,
      SimdReg.readV_run ⟨i.toNat, i.isLt⟩ 16 (by unfold SimdReg.Width; decide),
      SimdReg.readV_run ⟨i.toNat, i.isLt⟩ 32 (by unfold SimdReg.Width; decide),
      SimdReg.readV_run ⟨i.toNat, i.isLt⟩ 64 (by unfold SimdReg.Width; decide), Bind.bind, EStateM.bind,
      Functor.map, EStateM.map, Sail.BitVec.castWidth_eq, Bool.false_eq_true, ↓reduceIte, pure,
      EStateM.pure] <;> rfl

theorem vpart0_set (i : BitVec 5) (w : Nat) (hw : w = 16 ∨ w = 32 ∨ w = 64) (v : BitVec w) (s : State) :
    Vpart_set (i.toNat : Int) ((0 : Nat) : Int) w v s = V_set (i.toNat : Int) w v s := by
  have range : (((i.toNat : Int) ≥b 0) && ((i.toNat : Int) ≤b 31)) = true := by
    have hi := i.isLt
    simp <;> omega
  rcases hw with rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [Vpart_set, ArmFull.assert, PreSail.assert, range, Bind.bind,
      EStateM.bind, Sail.BitVec.castWidth_eq, Bool.false_eq_true, ↓reduceIte, pure,
      EStateM.pure] <;> rfl

theorem xset_run (d : BitVec 5) (w : Nat) (hw : w = 32 ∨ w = 64) (v : BitVec w) (s : State) :
    X_set (d.toNat : Int) w v s = (GprResult.prog [] d (fun _ => Sail.BitVec.zeroExtend v 64)).run s := by
  rw [GprResult.run]
  rcases hw with rfl | rfl
  · rw [Regs.x_write32_total_spec _ _ _ d.isLt]
    by_cases hd : d.toNat = 31 <;>
      simp only [AddSubShift.writeX64, hd, ↓reduceIte, BtiStep.bumpsState, List.foldl_nil] <;> rfl
  · rw [Regs.x_write64_total_spec _ _ _ d.isLt]
    by_cases hd : d.toNat = 31 <;>
      simp only [AddSubShift.writeX64, hd, ↓reduceIte, BtiStep.bumpsState, List.foldl_nil,
        Sail.BitVec.zeroExtend, BitVec.setWidth_eq] <;> rfl

theorem model_run (k : Kind) (itoF : Bool) (d n : BitVec 5) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (if itoF then modelI k d n else modelF k d n) s = (program k itoF d n).run s := by
  rw [program, ← checkFpen_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0]
  cases itoF <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> simp only [modelF, modelI, CheckFPEnabled64] <;>
  · simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    cases h : AArch64_CheckFPEnabled () s with
    | error e t => simp only [Bind.bind, EStateM.bind, h]
    | ok v t =>
      cases v
      have same := checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 h
      have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
      simp only [Bind.bind, EStateM.bind, h, Prog.run_peek, fpcr_read_run, askMerging_run,
        merging_run _ t cfgT]
      have hu0 : (BtiStep.bumpsState (mergePlan (fpcrAt t.regs) t.regs).2 t).regs = s.regs := by
        rw [BtiStep.bumpsState_regs, same]
      generalize BtiStep.bumpsState (mergePlan (fpcrAt t.regs) t.regs).2 t = u0 at hu0 ⊢
      rw [BtiStep.run_bumps]
      have hb : BtiStep.bumpsState [4196, 4197] u0 = bumpState 4197 (bumpState 4196 u0) := rfl
      simp only [Bind.bind, EStateM.bind, occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get,
        getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, hb]
      have hu : (bumpState 4197 (bumpState 4196 u0)).regs = s.regs := by
        rw [← hb, BtiStep.bumpsState_regs, hu0]
      generalize bumpState 4197 (bumpState 4196 u0) = u at hu ⊢
      have cfgU : ReadyBtiStep.ExecutionConfig u.regs := by rw [hu]; exact cfg
      have hTopR : Vpart_read (n.toNat : Int) ((1 : Nat) : Int) 64 u =
          .ok (VectorArithmetic.Parts.read true ⟨n.toNat, n.isLt⟩ u.regs) u :=
        VectorArithmetic.Parts.read_run true ⟨n.toNat, n.isLt⟩ u
      have hTopW (v : BitVec 64) : Vpart_set (d.toNat : Int) ((1 : Nat) : Int) 64 v u =
          V_set (d.toNat : Int) 128 (VectorArithmetic.Parts.write true ⟨d.toNat, d.isLt⟩ v u.regs) u :=
        VectorArithmetic.Parts.write_run true ⟨d.toNat, d.isLt⟩ v u
      cases k <;>
        dsimp only [Kind.part, Kind.fw, Kind.iw] <;>
        simp only [movBody, readF, readI, writeF, Prog.run_peek, Bool.false_eq_true, ↓reduceIte,
          vpart0_read _ _ (by decide : (16:Nat) = 16 ∨ (16:Nat) = 32 ∨ (16:Nat) = 64),
          vpart0_read _ _ (by decide : (32:Nat) = 16 ∨ (32:Nat) = 32 ∨ (32:Nat) = 64),
          vpart0_read _ _ (by decide : (64:Nat) = 16 ∨ (64:Nat) = 32 ∨ (64:Nat) = 64), hTopR] <;>
        simp (config := {decide := true}) only [ArmFull.assert, PreSail.assert, ↓reduceIte, pure, EStateM.pure,
          Sail.BitVec.castWidth_eq, Regs.x_read32_total_spec _ _ n.isLt, Regs.x_read64_total_spec _ _ n.isLt,
          AddSubShift.rd32, AddSubShift.rd64, hTopW,
          vpart0_set _ _ (by decide : (16:Nat) = 16 ∨ (16:Nat) = 32 ∨ (16:Nat) = 64),
          vpart0_set _ _ (by decide : (32:Nat) = 16 ∨ (32:Nat) = 32 ∨ (32:Nat) = 64),
          vpart0_set _ _ (by decide : (64:Nat) = 16 ∨ (64:Nat) = 32 ∨ (64:Nat) = 64),
          xset_run _ _ (by decide : (32:Nat) = 32 ∨ (32:Nat) = 64),
          xset_run _ _ (by decide : (64:Nat) = 32 ∨ (64:Nat) = 64)]
      all_goals first
        | (rw [← SimdReg.writeV_run _ (by unfold SimdReg.Width; decide) _ u cfgU]
           first | rfl | simp only [Kind.fw, Sail.BitVec.castWidth_eq])
        | (simp only [Sail.BitVec.zeroExtend]
           first | rfl | rw [BitVec.setWidth_setWidth_of_le _ (by omega)])

theorem execute_eq {real : Type} [SailReal real] (k : Kind) (itoF : Bool) (d n : BitVec 5) (mode : FPRounding) (u : Bool) :
    execute_aarch64_instrs_float_convert_int (real := real) d.toNat k.fw k.iw n.toNat (op itoF) k.part mode u =
      if itoF then modelI k d n else modelF k d n := by
  cases itoF <;> cases k <;> rfl

theorem execute_run {real : Type} [SailReal real] (k : Kind) (itoF : Bool) (d n : BitVec 5) (mode : FPRounding)
    (u : Bool) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    execute_aarch64_instrs_float_convert_int (real := real) d.toNat k.fw k.iw n.toNat (op itoF) k.part mode u s =
      (program k itoF d n).run s := by
  rw [execute_eq]
  exact model_run k itoF d n s cfg

/-! Reads. -/

private theorem vector (d : Fin 32) : Loc.z d ∈ Convert.reads :=
  Convert.scalarReads _ (by simp [ScalarFP.reads, VectorResult.reads_z])

private theorem fpcr_agree : ReadsRegs Convert.reads fpcrAt := by
  intro r r' h
  have same := congrArg (fun r : Regs => r.FPCR)
    (h (Loc.field .FPCR) (Convert.scalarReads _ (by simp [ScalarFP.reads])))
  change r.FPCR = r'.FPCR at same
  simp only [fpcrAt, same]

private theorem readI_agree (k : Kind) (n : BitVec 5) : ReadsRegs Convert.reads (readI k n) := by
  intro r r' h
  have gpr : Agree AddSubShift.readsList r r' := fun l hl => h l (List.mem_append_right _ hl)
  cases k
  · exact AddSubShift.rd32_agree n gpr
  · exact AddSubShift.rd64_agree n gpr
  · exact AddSubShift.rd32_agree n gpr
  · exact AddSubShift.rd64_agree n gpr
  · exact AddSubShift.rd64_agree n gpr

private theorem readF_agree (k : Kind) (n : BitVec 5) : ReadsRegs Convert.reads (readF k n) := by
  intro r r' h
  have z := SimdReg.agree_Z h ⟨n.toNat, n.isLt⟩ (vector _)
  cases k <;> simp only [readF, VectorArithmetic.Parts.read, SimdReg.readV, z, ↓reduceIte] <;> rfl

private theorem writeF_reads (k : Kind) (d : BitVec 5) (v : BitVec k.fw) : (writeF k d v).Reads Convert.reads := by
  have lengths : ∀ l ∈ SimdReg.lengthReads, l ∈ Convert.reads := by
    intro l h
    simp [Convert.reads, ScalarFP.reads, VectorResult.reads, h]
  have modes : ∀ l ∈ VectorEnable.stateReads, l ∈ Convert.reads := by
    intro l h
    simp [Convert.reads, ScalarFP.reads, VectorResult.reads, h]
  cases k <;> simp only [writeF]
  · exact SimdReg.writeV_reads _ _ Convert.access lengths modes (vector _) (fun _ _ _ => rfl)
  · exact SimdReg.writeV_reads _ _ Convert.access lengths modes (vector _) (fun _ _ _ => rfl)
  · exact SimdReg.writeV_reads _ _ Convert.access lengths modes (vector _) (fun _ _ _ => rfl)
  · exact SimdReg.writeV_reads _ _ Convert.access lengths modes (vector _) (fun _ _ _ => rfl)
  · refine SimdReg.writeV_reads _ _ Convert.access lengths modes (vector _) ?_
    intro r r' h
    simp only [VectorArithmetic.Parts.write, SimdReg.readV, SimdReg.agree_Z h ⟨d.toNat, d.isLt⟩ (vector _)]
    rfl

private theorem movBody_reads (k : Kind) (itoF : Bool) (d n : BitVec 5) :
    (movBody k itoF d n).Reads Convert.reads := by
  cases itoF <;> simp only [movBody, Bool.false_eq_true, ↓reduceIte]
  · exact .peek (readF_agree k n) fun v =>
      .setRegs (fun _ _ a b _ _ => GprResult.write_agree d (fun _ => Sail.BitVec.zeroExtend v 64)
        (r := a) (r' := b) rfl) .done
  · exact .peek (readI_agree k n) fun x => writeF_reads k d _

theorem program_reads (k : Kind) (itoF : Bool) (d n : BitVec 5) : (program k itoF d n).Reads Convert.reads := by
  unfold program
  apply checkFpen_reads Convert.access
  refine .peek fpcr_agree (fun fpcr => ?_)
  have tail : (BtiStep.bumps [4196, 4197] (movBody k itoF d n)).Reads Convert.reads :=
    BtiStep.bumps_reads _ _ (movBody_reads k itoF d n)
  have select (full : Bool) :
      (testRegs (mergeIfFull fpcr full) (BtiStep.bumps [4196, 4197] (movBody k itoF d n))
        (BtiStep.bumps [4196, 4197] (movBody k itoF d n))).Reads Convert.reads := by
    apply testRegs_reads _ tail tail
    intro a b same
    simp only [mergeIfFull, FeatureGate.feature_agree .FEAT_AFP same
      (Convert.access _ (by decide : Loc.field .FeatureImpl ∈ accessReads))]
  unfold askMerging
  exact testRegs_reads (by simd_reads Convert.access) (askFullA64_reads Convert.access select) (select true)

/-! Effects. -/

private theorem movBody_effects (k : Kind) (itoF : Bool) (d n : BitVec 5) : ToInt.EffectsOf (movBody k itoF d n) := by
  cases itoF <;> simp only [movBody, Bool.false_eq_true, ↓reduceIte]
  · refine .peek fun v => ?_
    apply ProgramEffects.setRegs
    · intro dest member
      unfold GprResult.footprint at member
      split at member
      · have eq := List.mem_singleton.mp member
        subst dest
        simp [ToInt.writes]
      · cases member
    · exact .done
  · refine .peek fun x => ?_
    have dst : Loc.z ⟨d.toNat, d.isLt⟩ ∈ ToInt.writes :=
      List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩)))
    have draw : 514 ∈ ScalarFP.choices := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    cases k <;> simp only [writeF] <;> exact SimdReg.writeV_effects _ _ dst draw

theorem program_effects (k : Kind) (itoF : Bool) (d n : BitVec 5) : ToInt.EffectsOf (program k itoF d n) := by
  unfold program
  apply ProgramEffects.checkFpen (by decide : CallKind.fpAccessTrap ∈ ScalarFP.calls)
  refine .peek (fun fpcr => ?_)
  have tail : ToInt.EffectsOf (BtiStep.bumps [4196, 4197] (movBody k itoF d n)) :=
    .bumps _ (movBody_effects k itoF d n)
  unfold askMerging
  exact .test (ProgramEffects.askFullA64 (fun _ => .test tail tail)) (.test tail tail)


end IsaWitness.Std.Forms.ScalarFP.FmovGen
