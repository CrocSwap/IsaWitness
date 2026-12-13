#!/usr/bin/env python3
"""Scratch (D776): per-group catalog + fall-through theorem, from the farm log (which segments take `real`).
Usage: gen_group_catalog.py FARMLOG OUTROOT"""
import re, sys
from pathlib import Path

log, out = sys.argv[1], Path(sys.argv[2])
real = {}
for line in open(log):
    f = line.split()
    real.setdefault(f[0], {})[f[1]] = f[3] == "real"
HEAD = """/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
"""
for g, segs in real.items():
    ns = f"IsaWitness.ModelIface.Decode.Groups.{g}"
    R = "{real : Type} [Sail.SailReal real] "
    if "-" in segs:
        names, imports = ["Whole"], [f"public import {ns}.Whole"]
        wr = " (real := real)" if segs["-"] else ""
        model = f"__DecodeA64_{g}" + wr
        body = f"""
noncomputable def blocks {R}(pc : Int) (word : BitVec 32) : List (List Arm) :=
  [Whole.entries{wr} pc word]

def catalog : List (List Route) := [Whole.routes]

theorem blocks_routes {R}(pc : Int) (word : BitVec 32) :
    (blocks (real := real) pc word).map (List.map Arm.route) = catalog := by
  rfl

/-- **{g} fall-through.** Every route of the group rejects the word: terminal fallback. -/
theorem fallThrough {R}(pc : Int) (word : BitVec 32) (s : State)
    (rejects : ∀ routes ∈ catalog, ∀ r ∈ routes, r.guard.test word = false) :
    ({model} pc word : SailM Unit) s = terminalFallback s := by
  rw [Whole.exactSegment, runTerminal_eq]
  refine FallThrough.runSegments_rejects _ word [Whole.entries{wr} pc word] s ?_
  intro arms inside a member
  simp only [List.mem_singleton] at inside
  subst inside
  exact rejects _ (List.mem_singleton.2 rfl) a.route
    (by rw [← Whole.entries_routes{wr} pc word]; exact List.mem_map.2 ⟨a, member, rfl⟩)
"""
    else:
        ks = sorted(int(k) for k in segs)
        last = ks[-1]
        names = [f"S{k:02}" for k in ks]
        imports = [f"public import {ns}.{n}" for n in names]
        arg = lambda k: " (real := real)" if segs[str(k)] else ""
        seglist = ",\n         ".join(f"__DecodeA64_{g}__seg{k}{arg(k)} pc word" for k in ks[:-1])
        model = f"__DecodeA64_{g} (real := real)"
        entries = ",\n   ".join(f"S{k:02}.entries{arg(k)} pc word" for k in ks[:-1])
        routes = ",\n   ".join(f"S{k:02}.routes" for k in ks[:-1])
        proofs = ", ".join(f"S{k:02}.exactSegment" for k in ks[:-1])
        body = f"""
theorem decodeSegments {R}(pc : Int) (word : BitVec 32) :
    ({model} pc word : SailM Unit) =
      runSegments (__DecodeA64_{g}__seg{last}{arg(last)} pc word)
        [{seglist}] := by
  rfl

noncomputable def blocks {R}(pc : Int) (word : BitVec 32) : List (List Arm) :=
  [{entries}]

def catalog : List (List Route) :=
  [{routes}]

theorem blocks_routes {R}(pc : Int) (word : BitVec 32) :
    (blocks (real := real) pc word).map (List.map Arm.route) = catalog := by
  rfl

/-- **{g} fall-through.** Every route of every segment (the terminal one included) rejects the word:
terminal fallback. -/
theorem fallThrough {R}(pc : Int) (word : BitVec 32) (s : State)
    (rejects : ∀ routes ∈ catalog, ∀ r ∈ routes, r.guard.test word = false)
    (rejectsLast : ∀ r ∈ S{last:02}.routes, r.guard.test word = false) :
    ({model} pc word : SailM Unit) s = terminalFallback s := by
  rw [decodeSegments]
  simp only [{proofs}]
  refine (FallThrough.runSegments_rejects _ word (blocks (real := real) pc word) s ?_).trans ?_
  · intro arms inside a member
    exact rejects _ (by
      rw [← blocks_routes (real := real) pc word]; exact List.mem_map.2 ⟨arms, inside, rfl⟩) a.route
      (List.mem_map.2 ⟨a, member, rfl⟩)
  rw [S{last:02}.exactSegment, runTerminal_eq]
  refine FallThrough.runSegments_rejects _ word [S{last:02}.entries{arg(last)} pc word] s ?_
  intro arms inside a member
  simp only [List.mem_singleton] at inside
  subst inside
  exact rejectsLast a.route
    (by rw [← S{last:02}.entries_routes{arg(last)} pc word]; exact List.mem_map.2 ⟨a, member, rfl⟩)
"""
    src = HEAD + "\n".join(imports) + f"""
public import IsaWitness.ModelIface.Decode.FallThrough

@[expose] public section

/-! Scratch (D776): {g} as an ordered route catalog, and its fall-through. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting IsaWitness.ModelIface.Decode
set_option autoImplicit false
set_option maxRecDepth 8192

namespace {ns}
{body}
end {ns}
"""
    p = out / f"IsaWitness/ModelIface/Decode/Groups/{g}.lean"
    p.write_text(src)
    print(p)
