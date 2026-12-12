/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSeedsExc
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysQB
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenHelpers
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenMdselr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenSecState
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCacheConfig
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre2
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysPmuMask
import Lean

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

variable {W : Footprint} {sX : State}

private theorem pwRange {β : Type} (r : IntRange) (b : β) (f : Int → β → SailM (ForInStep β))
    (hf : ∀ i b, i ∈ r → Pw W sX (f i b)) : Pw W sX (forIn r b f) := by
  suffices H : ∀ (x : β) (i : Int) (al : _), Pw W sX (IntRange.forIn'.loop r (fun i _ x => f i x) x i al) from
    H b r.start (by simp)
  intro x i al
  induction x, i, al using IntRange.forIn'.loop.induct r with
  | case1 x i al mem ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem]
    refine pw_bind (hf i x mem) fun a => ?_
    cases a with
    | done _ => exact pw_pure _
    | yield x' => exact ih x'
  | case2 x i al out =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right out]
    exact pw_pure _

private theorem pwR2_elem_read_128 (w : BitVec 128) (e : Int) (he0 : 0 ≤ e) (he3 : e ≤ 3) :
    Pw W sX (Elem_read w e 32) := by
  unfold Elem_read
  have ha : ((e ≥b 0) && (((e +i 1) *i (32 : Nat)) ≤b (Sail.BitVec.length w))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Sail.BitVec.length]
    change 0 ≤ e ∧ (e + 1) * (32 : Int) ≤ 128
    omega
  simp only [ha, ArmFull.assert, PreSail.assert, ite_true, pure_bind]
  exact pw_pure _

private theorem pwR2_rol_256 (v : BitVec 256) : Pw W sX (ROL v 32) := by
  unfold ROL
  have ha : (((32 : Int) ≥b 0) && ((32 : Int) ≤b (Sail.BitVec.length v))) = true := by
    rw [show Sail.BitVec.length v = 256 from rfl]; decide
  simp only [ha, ArmFull.assert, PreSail.assert, ite_true, pure_bind]
  exact pw_pure _

public theorem okW.ArmFull.Functions.SHA256hash (x y w : BitVec 128) (part1 : Bool) :
    G (ExecW sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (_root_.ArmFull.Functions.SHA256hash x y w part1) := by
  refine g_of_pw ?_
  unfold _root_.ArmFull.Functions.SHA256hash undefined_bitvector_at
  repeat' (first
    | exact pw_pure _
    | exact pw_occLabel _
    | exact pw_chooseAt _ _
    | (ev_head ForIn.forIn; refine pwRange _ _ _ (fun i b hi => ?_); have hbd : 0 ≤ i ∧ i ≤ 3 := by simpa using hi.1)
    | (ev_head ArmFull.Functions.Elem_read; exact pwR2_elem_read_128 w _ (by omega) (by omega))
    | (ev_head ArmFull.Functions.ROL; exact pwR2_rol_256 _)
    | refine pw_bind ?_ fun _ => ?_
    | split)

end IsaWitness.Std.Cycle.Proof.SysGen
