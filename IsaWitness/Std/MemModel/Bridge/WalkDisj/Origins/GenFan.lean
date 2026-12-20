/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Gen

public meta section

open Lean Elab Command
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Direct

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Direct

elab "#o_direct_helpers " root:ident a:num b:num : command => do
  let order := IsaWitness.Std.Kit.Closure.callOrder (← getEnv) root.getId
  let fs := (order.extract a.getNat b.getNat).filter fun f =>
    let s := f.getString!
    !(s.startsWith "execute_" || s.startsWith "decode_" || s.startsWith "__DecodeA64_")
  runDirect fs a.getNat

elab "#o_direct_instrs " root:ident a:num b:num : command => do
  let order := IsaWitness.Std.Kit.Closure.callOrder (← getEnv) root.getId
  let fs := (order.extract a.getNat b.getNat).filter fun f =>
    let s := f.getString!
    s.startsWith "execute_" || s.startsWith "decode_" || s.startsWith "__DecodeA64_"
  runDirect fs a.getNat

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Direct
