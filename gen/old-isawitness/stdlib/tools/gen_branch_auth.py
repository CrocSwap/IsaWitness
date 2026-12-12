#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate the exact authenticated register branch proofs."""

from argparse import ArgumentParser

from gen_branch_cond import BRANCH, reject_earlier_words
from gen_reg_data import Field, HEADER, encoding, inventory, register_binding

from module_header import module_renderer

lean_module_source = module_renderer(
    "body_reads", "encode_inj", "encode_mask", "encode_onto", "executeProg", "undef", "valid",
)

parser = ArgumentParser()
parser.add_argument("form", choices=("BRA", "BLRA", "RETA"))
name = parser.parse_args().form
stem = f"{name.lower()}_aarch64_instrs_branch_unconditional_register"
decoder = f"decode_{stem}"
fields = (Field("M", 10, 1),)
args = ((0, 5, None), (5, 5, None), (10, 1, "M"), (11, 1, None), (21, 2, None), (24, 1, None))
if name != "RETA":
    fields += (Field("Z", 24, 1), Field("Rn", 5, 5), Field("Rm", 0, 5))
    args = ((0, 5, "Rm"), (5, 5, "Rn"), (10, 1, "M"), (11, 1, None), (21, 2, None), (24, 1, "Z"))
mask, value, see = inventory(stem)
enc = encoding(stem, mask, value, fields)
binding = register_binding(decoder, see, mask, value, fields, args, segments=(BRANCH,))
binding = reject_earlier_words(binding.replace("__DecodeA64_DataProcFPSIMD", BRANCH[1]), decoder)
site = {"BRA": 4008, "BLRA": 4006, "RETA": 4010}[name]
branch = {"BRA": "BranchType_INDIR", "BLRA": "BranchType_INDCALL", "RETA": "BranchType_RET"}[name]
kind = {"BRA": "jump", "BLRA": "call", "RETA": "ret"}[name]
selector = "true" if name == "RETA" else "(x.Z == 1#1 && ((x.Rm.toNat : Int) == 31))"
prog_operands = "30#5 31#5 true" if name == "RETA" else f"x.Rn x.Rm {selector}"
execute_operands = "31 30 true true (x.M == 0#1)" if name == "RETA" else (
    "x.Rm.toNat x.Rn.toNat true (x.Z == 1#1 && (x.Rm.toNat : Int) == 31) (x.M == 0#1)"
)
valid = "true" if name == "RETA" else "(x.Z == 1#1) || ((x.Rm.toNat : Int) == 31)"
split_operands = "" if name == "RETA" else """  have rmCast : ((x.Rm.toNat : Int) = 31) ↔ x.Rm.toNat = 31 := by omega
  have rmBEq : ((x.Rm.toNat : Int) == 31) = (x.Rm.toNat == 31) := by
    by_cases rm : x.Rm.toNat = 31
    · simp [rm]
    · have hInt : (x.Rm.toNat : Int) ≠ 31 := by omega
      rw [beq_eq_false_iff_ne.mpr hInt, beq_eq_false_iff_ne.mpr rm]
  rcases AddSubImm.bit1_cases x.Z with hz | hz <;>
    by_cases hm : x.Rm.toNat = 31 <;>
"""
split_facts = "" if name == "RETA" else "hz, hm, rmCast, rmBEq, ne_eq, beq_iff_eq, bne_iff_ne, "
print(lean_module_source(f"""{HEADER}
import IsaWitness.Std.Decode.FixedBits
import IsaWitness.Std.Kit.EodCases
import IsaWitness.Std.Kit.ReadyBtiStep
import IsaWitness.Std.Forms.Branch.AuthCore
import IsaWitness.Std.Forms.AddSubImm.Core
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
namespace IsaWitness.Std.Forms.Branch.{name}
{enc}
{binding}
private def valid ({"_" if name == "RETA" else "x"} : Fields) : Bool := {valid}

private def execute (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_branch_unconditional_register .{branch} {execute_operands}

private def undef : Prog := .raise (fun _ => .Error_Undefined ())

def body (E : Fields → Prog) (bti : Bool) (x : Fields) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_PAuth && valid x)
    (EodCases.eodW bti (E x)) (EodCases.eodW bti undef)

private theorem decode_eq_of_exec (E : Fields → Prog)
    (hexe : ∀ x (s : State), ReadyBtiStep.ExecutionConfig s.regs → execute x s = (E x).run s) :
    EodCases.DecodeEq form encode (body E) [{site}] := by
  intro bti real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let t := bumpState {site} {{ s with regs := Register.SEE.set {see} s.regs }}
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready {see} [{site}]
  have hit := EodCases.eod_bind bti (execute x) (E x) t hb cfgT.aarch64 cfgT.aa64el0 (hexe x t cfgT)
  have miss := EodCases.eod_bind bti (sailThrow (.Error_Undefined ()) : SailM Unit) undef t
    hb cfgT.aarch64 cfgT.aa64el0 rfl
  simp only [BtiStep.decodePrefix, BtiStep.bumps, List.foldr, Prog.run_setRegs, Prog.run_bump, body,
    Prog.run_test]
  change _ = if featureAt t.regs .FEAT_PAuth && valid x then
    (EodCases.eodW bti (E x)).run t else (EodCases.eodW bti undef).run t
  rw [← hit, ← miss]
{split_operands}  cases hf : featureAt t.regs .FEAT_PAuth
  all_goals
    have hfBefore : featureAt (Register.SEE.set {see} s.regs) .FEAT_PAuth = _ := hf
    simp (config := {{decide := true}}) only [valid, execute, {split_facts}hf, hfBefore, {decoder},
      HavePACExt, feature_run, Regime.bump_regs, undefined_BranchType, internal_pick_at,
      PreSail.internal_pick_at, occLabel_run, bind, EStateM.bind, Sail.Int.toNatChecked,
      Int.natCast_nonneg, Int.toNat_natCast, get, getThe, MonadStateOf.get, EStateM.get,
      PreSail.chooseAt, pure, EStateM.pure, BitVec.reduceBEq, Nat.reduceBEq, bne_self_eq_false, Bool.not_eq_true, bne_eq_false_iff_eq,
      Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
      Bool.not_true, Bool.not_false, ↓reduceIte] <;>
      cases heod : __ArmCertEndOfDecode () t <;> simp only [heod] <;> rfl

private def executeProg (op : Bool → BitVec 64 → BitVec 64 → Call (BitVec 64)) (x : Fields) : Prog :=
  PAuth.program op .{kind} {prog_operands} (x.M == 0#1)

private theorem body_reads (op : Bool → BitVec 64 → BitVec 64 → Call (BitVec 64))
    (bti : Bool) (x : Fields) : (body (executeProg op) bti x).Reads PAuth.reads := by
  apply Prog.Reads.test
  · intro s t h
    simp only [featureAt_congr (SimdAccess.agree_features h (by decide))]
  · exact EodCases.eodW_reads PAuth.bti_reads bti
      (PAuth.program_reads op .{kind} {prog_operands} (x.M == 0#1))
  · exact EodCases.eodW_reads PAuth.bti_reads bti (.raise (fun _ _ _ => rfl))

noncomputable def specWithAuth (op : Bool → BitVec 64 → BitVec 64 → Call (BitVec 64)) : FormSpec form :=
  EodCases.spec (body (executeProg op)) [{site}] PAuth.reads (body_reads op) encode encode_mask encode_inj
    (fun w h _ => encode_onto w h) (by decide) rfl

/-- Exact step for a typed call implementing the frozen authentication run equation. -/
theorem stepWithAuth (op : Bool → BitVec 64 → BitVec 64 → Call (BitVec 64))
    (hop : ∀ key ptr mod s, (op key ptr mod).run s = PAuth.authModel key ptr mod s) :
    StepTheorem (specWithAuth op) :=
  EodCases.spec_step (decode_eq_of_exec (executeProg op) fun x s cfg =>
    PAuth.execute_run op hop .{kind} {prog_operands} (x.M == 0#1) s cfg)

#print axioms stepWithAuth

noncomputable def spec : FormSpec form :=
  specWithAuth PAuth.authCall

theorem step : StepTheorem spec :=
  stepWithAuth PAuth.authCall PAuth.authCall_run

#isaw_lint spec
#print axioms step
end IsaWitness.Std.Forms.Branch.{name}
"""), end="")
