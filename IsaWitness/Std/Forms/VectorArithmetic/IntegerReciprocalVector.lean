/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalEstimate
public import IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalVector.Defs
import all IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalVector.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute

namespace IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalVector
open IntegerReciprocalEstimate
set_option autoImplicit false
set_option maxRecDepth 1024

private theorem lane_fits (wide : Bool) (e : Nat) (inside : e < DotProduct.lanes wide) :
    (e + 1) * 32 ≤ dataSize wide := by
  cases wide <;> simp only [DotProduct.lanes, dataSize, Bool.false_eq_true, ↓reduceIte] at inside ⊢ <;> omega

private abbrev Carry (w : Nat) := BitVec 32 × BitVec w

private noncomputable def laneStep {real : Type} [SailReal real] {w : Nat} (sqrt : Bool)
    (op : BitVec w) (e : Int) (acc : Carry w) : SailM (Carry w) := do
  let lane ← Elem_read op e 32
  let value ← laneModel (real := real) sqrt lane
  let out ← Elem_set acc.2 e 32 value
  pure (lane, out)

def laneProg {w : Nat} (sqrt : Bool) (op : BitVec w) (e : Nat) (acc : BitVec w)
    (k : BitVec w → Prog) : Prog :=
  let x := element op e 32
  BtiStep.bumps (laneSites sqrt x) (k (insert acc e 32 (laneValue sqrt x)))

private theorem laneStep_run {real : Type} [SailReal real] (sqrt wide : Bool)
    (op : BitVec (dataSize wide)) (e : Nat) (inside : e < DotProduct.lanes wide)
    (acc : Carry (dataSize wide)) (m : Carry (dataSize wide) → SailM Unit)
    (k : BitVec (dataSize wide) → Prog) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (next : ∀ a t, ReadyBtiStep.ExecutionConfig t.regs → m a t = (k a.2).run t) :
    EStateM.bind (laneStep (real := real) sqrt op e acc) m s = (laneProg sqrt op e acc.2 k).run s := by
  have fits := lane_fits wide e inside
  let t := BtiStep.bumpsState (laneSites sqrt (element op e 32)) s
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by
    change ReadyBtiStep.ExecutionConfig (BtiStep.bumpsState _ s).regs
    rw [BtiStep.bumpsState_regs]
    exact cfg
  simp only [laneStep, laneProg, bind, EStateM.bind, element_run op e 32 fits,
    laneModel_run, insert_run acc.2 e 32 _ fits, BtiStep.run_bumps, pure, EStateM.pure]
  exact next _ t cfgT

def loopProg (sqrt wide : Bool) (d : Fin 32) (op seed : BitVec (dataSize wide)) : Prog :=
  RangeTransfer.program (DotProduct.lanes wide) (laneProg sqrt op) seed
    (fun x => SimdReg.writeV d (fun _ => x))

private theorem loop_run {real : Type} [SailReal real] (sqrt wide : Bool) (d : Fin 32)
    (op seed : BitVec (dataSize wide)) (first : BitVec 32) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    EStateM.bind (RangeTransfer.model (DotProduct.lanes wide) (laneStep (real := real) sqrt op) (first, seed))
      (fun acc => V_set d.val (dataSize wide) acc.2) s =
      (loopProg sqrt wide d op seed).run s := by
  unfold loopProg
  apply RangeTransfer.model_run _ _ Prod.snd _ (fun _ t => ReadyBtiStep.ExecutionConfig t.regs)
  · exact laneStep_run (real := real) sqrt wide op
  · exact cfg
  · intro a t ready
    exact SimdReg.writeV_run d (dataSize_legal wide) (fun _ => a.2) t ready

def program (sqrt wide : Bool) (d n : Fin 32) : Prog :=
  checkAdvSimd (.peek (readV n (dataSize wide)) fun op =>
    .choose (seedSite sqrt) (.bits (dataSize wide)) fun seed =>
      .bump (firstLaneSite sqrt) (loopProg sqrt wide d op seed))

private noncomputable def phases {real : Type} [SailReal real] (sqrt wide : Bool)
    (d n : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let op ← Sail.BitVec.castWidth (m := dataSize wide) <$> V_read n.val (dataSize wide)
  let seed ← Sail.BitVec.castWidth (m := dataSize wide) <$> undefined_bitvector_at (← occLabel (seedSite sqrt))
    (Sail.Int.toNatChecked (dataSize wide : Int))
  let first ← undefined_bitvector_at (← occLabel (firstLaneSite sqrt)) 32
  let acc ← RangeTransfer.model (DotProduct.lanes wide) (laneStep (real := real) sqrt op) (first, seed)
  V_set d.val (dataSize wide) (Sail.BitVec.castWidth acc.2)

private theorem model_eq {real : Type} [SailReal real] (sqrt wide : Bool) (d n : Fin 32) :
    model (real := real) sqrt wide d n = phases (real := real) sqrt wide d n := by
  cases sqrt <;> cases wide <;>
    simp only [model, phases, execute_aarch64_instrs_vector_arithmetic_unary_special_recip_int,
      execute_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int, RangeTransfer.model,
      laneStep, laneModel, RangeFold.bounds, dataSize, DotProduct.lanes, seedSite, firstLaneSite,
      Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure,
      Sail.BitVec.castWidth_eq] <;> rfl

theorem model_run {real : Type} [SailReal real] (sqrt wide : Bool) (d n : Fin 32) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    model (real := real) sqrt wide d n s = (program sqrt wide d n).run s := by
  rw [model_eq, program, ← checkAdvSimd_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok u t =>
    have kept := checkAdvSimd_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 checked
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [kept]
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      Functor.map, EStateM.map, readV_run n _ (dataSize_legal wide), Sail.BitVec.castWidth_eq,
      occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, pure, EStateM.pure, Prog.run_peek, Prog.run_choose,
      Undef.run, Prog.run_bump]
    cases wide <;> exact loop_run (real := real) sqrt _ d _ _ _ _ cfgT

theorem program_reads (sqrt wide : Bool) (d n : Fin 32) :
    (program sqrt wide d n).Reads ScalarFP.reads := by
  have loopReads (op seed : BitVec (dataSize wide)) :
      (loopProg sqrt wide d op seed).Reads ScalarFP.reads := by
    unfold loopProg
    apply RangeTransfer.program_property (fun p => p.Reads ScalarFP.reads)
    · intro e acc k keep
      exact BtiStep.bumps_reads _ _ (keep _)
    · intro final
      exact SimdReg.writeV_reads _ _ ScalarFP.reads_access
        (fun _ h => by simp [ScalarFP.reads, VectorResult.reads, h])
        (fun _ h => by simp [ScalarFP.reads, VectorResult.reads, h])
        (ScalarFP.reads_vector d) (fun _ _ _ => rfl)
  unfold program
  apply checkAdvSimd_reads ScalarFP.reads_access
  exact .peek (ScalarFP.readV_agree n _) (fun op => .choose (fun seed => .bump (loopReads op seed)))

theorem loop_writes {ws : List Loc} (sqrt wide : Bool) (d : Fin 32)
    (op seed : BitVec (dataSize wide)) (target : Loc.z d ∈ ws) :
    (loopProg sqrt wide d op seed).Writes ws := by
  unfold loopProg
  apply RangeTransfer.program_property (fun p => p.Writes ws)
  · intro e acc k keep
    exact BtiStep.bumps_writes _ (keep _)
  · intro final
    exact (SimdReg.writeV_effects (cs := []) d (fun _ => final) target
      (by decide : 514 ∈ [514])).writes

theorem loop_calls {cs : List CallKind} (sqrt wide : Bool) (d : Fin 32)
    (op seed : BitVec (dataSize wide)) :
    (loopProg sqrt wide d op seed).Calls cs := by
  unfold loopProg
  apply RangeTransfer.program_property (fun p => p.Calls cs)
  · intro e acc k keep
    exact BtiStep.bumps_calls _ (keep _)
  · intro final
    exact (SimdReg.writeV_effects d (fun _ => final) (by simp : Loc.z d ∈ [Loc.z d])
      (by decide : 514 ∈ [514])).calls

theorem loop_choices {ks : List Nat} (sqrt wide : Bool) (d : Fin 32)
    (op seed : BitVec (dataSize wide)) (writeSite : 514 ∈ ks) :
    (loopProg sqrt wide d op seed).ChoiceSites ks := by
  unfold loopProg
  apply RangeTransfer.program_property (fun p => p.ChoiceSites ks)
  · intro e acc k keep
    exact BtiStep.bumps_choices _ (keep _)
  · intro final
    exact (SimdReg.writeV_effects (cs := []) d (fun _ => final)
      (by simp : Loc.z d ∈ [Loc.z d]) writeSite).choices

end IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalVector
