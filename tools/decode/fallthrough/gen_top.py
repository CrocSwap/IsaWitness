#!/usr/bin/env python3
"""Scratch (D776): the whole-decoder route set `allRoutes word` (the __DecodeA64 if-chain, group by group)
and the top-level fall-through theorem. Usage: gen_top.py MODEL_M1554 OUTROOT"""
import re, sys
from pathlib import Path
src = " ".join(Path(sys.argv[1]).read_text().split())
body = src.split("def __DecodeA64 ", 1)[1].split(" def ", 1)[0]
# (condition, group) pairs in order; the last group is the final else.
pairs = re.findall(r"if \((.*?) : Bool\) then \(do \(__DecodeA64_(\w+) pc opcode\)\)", body)
last = re.findall(r"else \(do \(__DecodeA64_(\w+) pc opcode\)\)", body)[-1]
routes = {
    "Reserved": "Groups.Reserved.catalog", "DataProcImm": "Groups.DataProcImm.catalog",
    "BranchExcSys": "Groups.BranchExcSys.catalog", "DataProcReg": "Groups.DataProcReg.catalog",
    "SVE": "Groups.SVE.catalog ++ [Groups.SVE.S28.routes]", "SME": "Groups.SME.catalog ++ [Groups.SME.S16.routes]",
    "LoadStore": "LdstSegments.catalog", "DataProcFPSIMD": "SimdSegments.catalog",
    "Unallocated1": "[]", "Unallocated2": "[]",
}
chain = ""
for cond, g in pairs:
    c = cond.replace("v__0", "word")
    chain += f"  if ({c} : Bool) then {routes[g]}\n  else "
chain += routes[last] + "\n"
groups = [g for _, g in pairs] + [last]
imports = "\n".join(f"public import IsaWitness.ModelIface.Decode.Groups.{g}" for g in
                    ["Reserved", "DataProcImm", "BranchExcSys", "DataProcReg", "SVE", "SME"])
out = f"""/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
{imports}
public import IsaWitness.ModelIface.Decode.LdstSegments

@[expose] public section

/-! Scratch (D776, S7c): the whole A64 decoder falls through to `terminalFallback` (end of decode, then
`Error_Undefined`) on a word that every route of its top-level group rejects. Groups in __DecodeA64 order:
{", ".join(groups)}. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting IsaWitness.ModelIface.Decode
set_option autoImplicit false
set_option maxRecDepth 8192

namespace IsaWitness.ModelIface.Decode.FallThrough

/-- The routes of the top-level decoder group a word selects (the `__DecodeA64` if-chain). -/
def allRoutes (word : BitVec 32) : List (List Route) :=
{chain}
theorem ldstFallThrough (pc : Int) (word : BitVec 32) (s : State)
    (rejects : ∀ routes ∈ LdstSegments.catalog, ∀ r ∈ routes, r.guard.test word = false) :
    (__DecodeA64_LoadStore pc word : SailM Unit) s = terminalFallback s := by
  rw [LdstSegments.catalogModel]
  apply runSegments_rejects
  intro arms inside a member
  exact rejects _ (by
    rw [← LdstSegments.blocks_routes pc word]; exact List.mem_map.2 ⟨arms, inside, rfl⟩) a.route
    (List.mem_map.2 ⟨a, member, rfl⟩)

theorem simdGroupFallThrough {{real : Type}} [Sail.SailReal real] (pc : Int) (word : BitVec 32)
    (s : State) (rejects : ∀ routes ∈ SimdSegments.catalog, ∀ r ∈ routes, r.guard.test word = false) :
    (__DecodeA64_DataProcFPSIMD (real := real) pc word : SailM Unit) s = terminalFallback s := by
  rw [SimdSegments.catalogModel]
  apply runSegments_rejects
  intro arms inside a member
  exact rejects _ (by
    rw [← SimdSegments.blocks_routes (real := real) pc word]; exact List.mem_map.2 ⟨arms, inside, rfl⟩)
    a.route (List.mem_map.2 ⟨a, member, rfl⟩)

/-- **Whole-decoder fall-through.** A word that every route of its top-level group rejects decodes
to the terminal fallback. -/
theorem decodeFallThrough {{real : Type}} [Sail.SailReal real] (pc : Int) (word : BitVec 32) (s : State)
    (rejects : ∀ routes ∈ allRoutes word, ∀ r ∈ routes, r.guard.test word = false) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s = terminalFallback s := by
  unfold allRoutes at rejects
  unfold __DecodeA64
  try dsimp only
  repeat' (split <;> simp only [*, ↓reduceIte, Bool.false_eq_true] at rejects)
  all_goals first
    | exact Groups.Reserved.fallThrough (real := real) pc word s rejects
    | exact Groups.DataProcImm.fallThrough (real := real) pc word s rejects
    | exact Groups.BranchExcSys.fallThrough (real := real) pc word s rejects
    | exact Groups.DataProcReg.fallThrough (real := real) pc word s rejects
    | exact Groups.SVE.fallThrough (real := real) pc word s (fun r hr => rejects r (List.mem_append_left _ hr))
        (rejects _ (List.mem_append_right _ (List.mem_singleton_self _)))
    | exact Groups.SME.fallThrough (real := real) pc word s (fun r hr => rejects r (List.mem_append_left _ hr))
        (rejects _ (List.mem_append_right _ (List.mem_singleton_self _)))
    | exact ldstFallThrough pc word s rejects
    | exact simdGroupFallThrough pc word s rejects
    | rfl

end IsaWitness.ModelIface.Decode.FallThrough
"""
p = Path(sys.argv[2]) / "IsaWitness/ModelIface/Decode/Top.lean"
p.write_text(out)
print(p, len(pairs), "conditions; last:", last)
