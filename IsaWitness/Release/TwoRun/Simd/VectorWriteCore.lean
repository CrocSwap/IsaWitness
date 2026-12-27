/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.SimdBank
public import IsaWitness.ModelIface.Core.Export.InstructionFacts.P.Kit.SimdReg
import IsaWitness.ModelIface.Core.Export.ModelFacts

/-! Vector writes shared by arithmetic, transfer and load steps. The state after
the labelled choices is retained, including the actual upper Z bits. -/
@[expose] public noncomputable section
namespace IsaWitness.Std.Simd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

/-- The decoder's SEE update. -/
def seen (see : Int) (s : State) : State := { s with regs := Register.SEE.set see s.regs }

/-- Draw sites of a vector register write, in execution order. -/
def writeSites (r : Regs) : List Nat := lengthSites (streaming r) r ++ (activePlan r).2

/-- The state after writing `v` to V register `d`. A labelled draw decides whether the bits above
the vector length are cleared or kept. -/
def writeEnd {n : Nat} (d : Fin 32) (v : BitVec n) (s : State) : State :=
  let t := BtiStep.bumpsState (writeSites s.regs) s
  let vl := if (activePlan s.regs).1 then lengthAt s.regs else 128
  let z := SimdReg.updatedZValue s.regs._Z[d] v vl (Regime.drawBool 514 t)
  { bumpState 514 t with regs := SimdReg.updateZ d z s.regs }

theorem writeMem {n : Nat} (d : Fin 32) (v : BitVec n) (s : State) :
    (writeEnd d v s).mem = s.mem :=
  bumpsMem (writeSites s.regs) s

theorem writeRegs {n : Nat} (d : Fin 32) (v : BitVec n) (s : State) :
    ∃ z : BitVec 2048, (writeEnd d v s).regs = SimdReg.updateZ d z s.regs :=
  ⟨_, rfl⟩

private theorem append (xs ys : List Nat) (s : State) :
    BtiStep.bumpsState (xs ++ ys) s = BtiStep.bumpsState ys (BtiStep.bumpsState xs s) :=
  List.foldl_append

theorem writeRun {n : Nat} (d : Fin 32) (v : Regs → BitVec n) (s : State) :
    (IsaWitness.Forms.Impl.SimdReg.writeV d v).run s = .ok () (writeEnd d (v s.regs) s) := by
  have len : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts := inferInstance
  have ena : IsaWitness.ModelIface.ModelFacts.Kit.VectorEnableModel.Facts := inferInstance
  change (SimdReg.writeV d v).run s = _
  have finish : ∀ t : State, t = BtiStep.bumpsState (writeSites s.regs) s →
      (SimdReg.storeWith d (fun u => v u.regs)
        (fun r => if (activePlan s.regs).1 then lengthAt r else 128)).run t =
        .ok () (writeEnd d (v s.regs) s) := by
    intro t ht
    have hr : t.regs = s.regs := by rw [ht]; exact IsaWitness.Std.BtiStep.bumpsState_regs _ _
    unfold writeEnd
    rw [← ht, ← hr]
    rfl
  cases hs : streaming s.regs <;>
    simp only [SimdReg.writeV, testRegs, IsaWitness.Std.Prog.run_test, hs, Bool.false_eq_true,
      ↓reduceIte, len.lengthSetup_run, ena.askEnabled_run,
      IsaWitness.Std.BtiStep.bumpsState_regs] <;>
    exact finish _ (by rw [writeSites, append, hs])

private theorem sequence (p k : Prog) (s : State) :
    (IsaWitness.Forms.Impl.Prog.thenProg p k).run s = (p.run >>= fun _ => k.run) s := by
  induction p generalizing s with
  | done => rfl
  | setRegs g fp p ih =>
    simpa only [IsaWitness.Forms.Impl.Prog.thenProg, IsaWitness.Std.Prog.run_setRegs, Bind.bind,
      EStateM.bind] using ih _
  | bump site p ih =>
    simpa only [IsaWitness.Forms.Impl.Prog.thenProg, IsaWitness.Std.Prog.run_bump, Bind.bind,
      EStateM.bind] using ih _
  | skip sites p ih =>
    simpa only [IsaWitness.Forms.Impl.Prog.thenProg, IsaWitness.Std.Prog.run_skip, Bind.bind,
      EStateM.bind] using ih _
  | peek read p ih =>
    simpa only [IsaWitness.Forms.Impl.Prog.thenProg, IsaWitness.Std.Prog.run_peek, Bind.bind,
      EStateM.bind] using ih (read s.regs) s
  | choose site generator p ih =>
    rcases h : generator.run (nextLabel site s) (bumpState site s) with ⟨a, t⟩ | ⟨e, t⟩
    · simpa only [IsaWitness.Forms.Impl.Prog.thenProg, IsaWitness.Std.Prog.run_choose, h,
        Bind.bind, EStateM.bind] using ih a t
    · simp only [IsaWitness.Forms.Impl.Prog.thenProg, IsaWitness.Std.Prog.run_choose, h,
        Bind.bind, EStateM.bind]
  | test cond yes no y n =>
    cases h : cond s
    · simpa only [IsaWitness.Forms.Impl.Prog.thenProg, IsaWitness.Std.Prog.run_test, h,
        Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind] using n s
    · simpa only [IsaWitness.Forms.Impl.Prog.thenProg, IsaWitness.Std.Prog.run_test, h,
        ↓reduceIte, Bind.bind, EStateM.bind] using y s
  | call invoke p ih =>
    change (do let a ← (invoke s).run; (IsaWitness.Forms.Impl.Prog.thenProg (p a) k).run :
      SailM Unit) s = ((do let a ← (invoke s).run; (p a).run : SailM Unit) >>= fun _ => k.run) s
    rcases h : (invoke s).run s with ⟨a, t⟩ | ⟨e, t⟩
    · simpa only [h, Bind.bind, EStateM.bind] using ih a t
    · simp only [h, Bind.bind, EStateM.bind]
  | raise e => rfl

theorem writeThen {n : Nat} (d : Fin 32) (v : Regs → BitVec n) (s : State) (k : Prog) :
    (IsaWitness.Forms.Impl.Prog.thenProg (IsaWitness.Forms.Impl.SimdReg.writeV d v) k).run s =
      k.run (writeEnd d (v s.regs) s) := by
  rw [sequence]
  simp only [Bind.bind, EStateM.bind, writeRun]

/-- A register-only vector result, up to unused draws before the write. -/
theorem vectorRun {n : Nat} (sites : List Nat) (d : Fin 32) (v : Regs → BitVec n)
    (s : State) (h : Enabled s) :
    ∃ r : State, r.regs = s.regs ∧ r.mem = s.mem ∧
      (IsaWitness.Forms.Impl.VectorResult.prog sites d v).run s =
        .ok () (writeEnd d (v s.regs) r) := by
  obtain ⟨u, run, ur, um⟩ := h.checkAdvSimd (BtiStep.bumps sites (SimdReg.writeV d v))
  refine ⟨BtiStep.bumpsState sites u,
    (IsaWitness.Std.BtiStep.bumpsState_regs _ _).trans ur, (bumpsMem _ _).trans um, ?_⟩
  refine run.trans ?_
  rw [IsaWitness.Std.BtiStep.run_bumps]
  refine (writeRun d v _).trans ?_
  rw [IsaWitness.Std.BtiStep.bumpsState_regs, ur]

/-- Every outcome of the tail draw writes all 128 V bits; a shorter value clears the rest. -/
theorem lanes {n : Nat} (d : Fin 32) (v : BitVec n) (s : State) (j : Fin 32) :
    ((writeEnd d v s).regs._Z[j]).extractLsb' 0 128 =
      if d = j then v.zeroExtend 128 else (s.regs._Z[j]).extractLsb' 0 128 := by
  have len : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts := inferInstance
  by_cases h : d = j
  · subst j
    have hc : 128 ≤ (if (activePlan s.regs).1 then lengthAt s.regs else 128) := by
      split
      · have low (vl : Int) (hv : ValidImplementedVectorLength vl) : 128 ≤ vl := by
          simp only [ValidImplementedVectorLength, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide
        exact low _ (len.roundedLength_valid _ _)
      · decide
    simp [writeEnd, SimdReg.updateZ, IsaWitness.Std.SimdReg.updatedZValue_vlow, hc]
  · have hd : d.val ≠ j.val := fun he => h (Fin.ext he)
    simp [writeEnd, SimdReg.updateZ, h, hd]

/-- The two decode cases share one enabled execution, including forms with
nonempty decode draw lists. Keep the SEE update and the draws in order. -/
theorem caseRun {F : Type} (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec F)
    (see : Int) (ks : List Nat) (real : Type) [SailReal real] (x : F)
    (c : Case F) (hc : c ∈ IsaWitness.Forms.Impl.BtiStep.cases E see ks)
    (s : State) (hb : ∀ m : State, m.regs = Register.SEE.set see s.regs → btiFault m = false) :
    (c.prog real x).run s = (E.prog x).run (BtiStep.bumpsState ks (seen see s)) := by
  have hprefix (p : Prog) :
      (IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks p).run s =
        p.run (BtiStep.bumpsState ks (seen see s)) := by
    unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix
    rw [IsaWitness.Std.Prog.run_setRegs]
    exact IsaWitness.Std.BtiStep.run_bumps ks p (seen see s)
  rcases List.mem_cons.mp hc with rfl | hc
  · exact hprefix _
  rcases List.mem_cons.mp hc with rfl | hc
  · change (IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks (.test btiFault
      (.call (fun u => .exc (.branchTargetException (pcBits u))) fun _ => E.prog x)
      (E.prog x))).run s = _
    rw [hprefix, IsaWitness.Std.Prog.run_test, hb _ (IsaWitness.Std.BtiStep.bumpsState_regs ks (seen see s))]
    rfl
  · cases hc

end IsaWitness.Std.Simd
end
