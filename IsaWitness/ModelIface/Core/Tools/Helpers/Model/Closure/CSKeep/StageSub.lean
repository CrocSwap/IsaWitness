/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
-- Core.Tools [T] (D830): finer parallel generation. `#prop_gen_stage_sub ... stage part sub
-- nsub` is `#prop_gen_stage ... stage part` restricted to the functions at positions = sub
-- (mod nsub) of that part. Functions of one level never cite each other (callee lemmas come from
-- lower levels), so the
-- sub-parts of a part are independent and together prove exactly what the part proves.
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.CSKeep.Tactic
public meta import Lean

public section

namespace IsaWitness.Std.Kit.Closure

set_option hygiene false in
open Lean Elab Command in
/-- Sub-part `sub` of `nsub` of part `part` of stage `stage` of `#prop_gen_plan root small big`. -/
elab "#prop_gen_stage_sub " root:ident holds:ident pfx:ident small:num big:num stage:num part:num
    sub:num nsub:num " by " tac:tacticSeq : command => do
  let (levels, plan) ← rootPlan root.getId small.getNat big.getNat
  let some (lo, hi, parts) := plan[stage.getNat]?
                                | throwError "#prop_gen_stage_sub: no stage {stage.getNat}"
  unless part.getNat < parts do
    throwError "#prop_gen_stage_sub: stage {stage.getNat} has {parts} parts"
  unless sub.getNat < nsub.getNat do
    throwError "#prop_gen_stage_sub: sub {sub.getNat} >= {nsub.getNat}"
  let mut rank : Std.HashMap Nat Nat := {}
  let mut names : Array Name := #[]
  let mut i : Nat := 0
  for (n, l) in levels do
    if l < lo || l > hi then continue
    let r := rank.getD l 0
    rank := rank.insert l (r + 1)
    if r % parts == part.getNat then
      if i % nsub.getNat == sub.getNat then names := names.push n
      i := i + 1
  propGenNames m!"#prop_gen_stage_sub {root.getId} stage {stage.getNat} (levels {lo}..{hi}) part \
      {part.getNat}/{parts} sub {sub.getNat}/{nsub.getNat}"
    names holds pfx tac

end IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.Kit.Closure.CS

set_option hygiene false in
/-- `#cs_gen_stage` restricted to sub-part `sub` of `nsub` (see `#prop_gen_stage_sub`). -/
macro "#cs_gen_stage_sub " root:ident small:num big:num stage:num part:num sub:num nsub:num :
    command =>
  `(#prop_gen_stage_sub $root IsaWitness.Std.Kit.Closure.CS.CsKeep
      IsaWitness.Std.Kit.Closure.CS.CsAuto $small $big $stage $part $sub $nsub by cs_free)

end IsaWitness.Std.Kit.Closure.CS
end
