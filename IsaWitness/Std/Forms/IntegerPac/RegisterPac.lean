/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Forms.System.PacHint
public import IsaWitness.Std.Kit.LoadStore.Single
public import IsaWitness.Std.Forms.IntegerPac.RegisterPac.Defs
import all IsaWitness.Std.Forms.IntegerPac.RegisterPac.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.AddSubShift (rd64 writeX64)
set_option autoImplicit false

namespace IsaWitness.Std.Forms.IntegerPac.RegisterPac

def output (d p n : BitVec 5) (sp : Bool) (op : BitVec 64 → BitVec 64 → PacOp) : Prog :=
  .peek (rd64 p) fun ptr =>
    .peek (fun r => if sp then r.SP_EL0 else rd64 n r) fun modifier =>
      .call (fun _ => .pac (op ptr modifier)) fun v => setX d v .done

def undef : Prog := .raise (fun _ => .Error_Undefined ())

def program (bti : Bool) (z : BitVec 1) (d n : BitVec 5) (op : BitVec 64 → BitVec 64 → PacOp) : Prog :=
  .test (fun s => permitted s z n) (EodCases.eodW bti (output d d n (sourceSP z n) op))
    (EodCases.eodW bti undef)

theorem write_run (d : BitVec 5) (v : BitVec 64) (t : State) :
    X_set (d.toNat : Int) 64 v t = .ok () { t with regs := writeX64 d v t.regs } := by
  by_cases hd : d.toNat = 31 <;>
    simpa only [writeX64, hd, ↓reduceIte] using Regs.x_write64_total_spec d.toNat v t d.isLt

private theorem gprs {r r' : Regs} (a : Agree System.PacHint.reads r r') :
    Agree AddSubShift.readsList r r' :=
  fun l h => a l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))

theorem output_reads (d p n : BitVec 5) (sp : Bool) (op : BitVec 64 → BitVec 64 → PacOp) :
    (output d p n sp op).Reads System.PacHint.reads := by
  apply Prog.Reads.peek
  · intro _ _ h
    exact AddSubShift.rd64_agree _ (gprs h)
  · intro ptr
    apply Prog.Reads.peek
    · intro r r' h
      have same : r.SP_EL0 = r'.SP_EL0 :=
        agree_SP_EL0 h (List.Mem.tail _ (List.Mem.head _))
      simp only [same, AddSubShift.rd64_agree _ (gprs h)]
    · intro modifier
      refine .call (fun _ _ _ => rfl) fun v => .setRegs ?_ .done
      intro _ _ r r' _ _ l hl
      unfold xFp at hl
      split at hl
      · rename_i hr
        have active : d.toNat ≠ 31 := by omega
        obtain rfl := List.mem_singleton.mp hl
        simp [Loc.copy, writeX64, active, AddSubShift.set_after]
      · cases hl

theorem btiReads : ∀ l ∈ BtiStep.btiReads, l ∈ System.PacHint.reads := by
  intro l h
  simp [System.PacHint.reads, AddSubShift.readsList, h]

theorem program_reads (bti : Bool) (z : BitVec 1) (d n : BitVec 5) (op : BitVec 64 → BitVec 64 → PacOp) :
    (program bti z d n op).Reads System.PacHint.reads := by
  refine .test (fun _ _ h => ?_) (EodCases.eodW_reads btiReads bti (output_reads _ _ _ _ _))
    (EodCases.eodW_reads btiReads bti (.raise fun _ _ _ => rfl))
  simp only [permitted, FeatureGate.feature_agree .FEAT_PAuth h (List.Mem.head _)]

theorem output_effects (d p n : BitVec 5) (sp : Bool) (op : BitVec 64 → BitVec 64 → PacOp) :
    System.PacHint.EffectsOf (output d p n sp op) := by
  refine .peek (fun _ => .peek (fun _ => .call (fun _ => ?_) (fun _ => .setRegs ?_ .done)))
  · exact (by decide : CallKind.pac ∈ System.PacHint.calls)
  · intro l hl
    unfold xFp at hl
    split at hl
    · obtain rfl := List.mem_singleton.mp hl
      simp [System.PacHint.writes]
    · cases hl

theorem eod_effects (bti : Bool) {p : Prog} (body : System.PacHint.EffectsOf p) :
    System.PacHint.EffectsOf (EodCases.eodW bti p) := by
  cases bti
  · exact body
  · have targetCheck : CallKind.branchTargetException ∈ System.PacHint.calls := by decide
    exact .test (.call (fun _ => targetCheck) fun _ => body) body

theorem program_effects (bti : Bool) (z : BitVec 1) (d n : BitVec 5) (op : BitVec 64 → BitVec 64 → PacOp) :
    System.PacHint.EffectsOf (program bti z d n op) :=
  .test (eod_effects bti (output_effects _ _ _ _ _)) (eod_effects bti (.raise _))

end IsaWitness.Std.Forms.IntegerPac.RegisterPac
end
