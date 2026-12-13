module
-- Core.Tools [T] (D665): the tactic syntax of Core.P Model.Closure.WKeep, moved
-- verbatim, but with its Core.P lemma names fully qualified (as resolved at the Core.P site),
-- so they resolve to the ModelFacts shims where the tactic is used, without opens (no Core.P
-- import).
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.Defs.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.RL.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public meta import Lean

public section

namespace IsaWitness.Std.Kit.Closure.WKeep

set_option hygiene false in
/-- `write_keep Name : R` defines `Name := WKeep R` (one constant per written register, for
`#prop_gen`) and
`Name.closed : ClosedRL (sameRegs R) @Name`. -/
macro "write_keep " name:ident " : " reg:term : command => do
  let closed := Lean.mkIdent (name.getId ++ `closed)
  let iff := Lean.mkIdent (name.getId ++ `iff)
  `(@[irreducible] def $name {α : Type} (p : IsaWitness.Std.Kit.Closure.M α) : Prop :=
        IsaWitness.Std.Kit.Closure.WKeep.WKeep $reg p
    theorem $iff {α : Type} (p : IsaWitness.Std.Kit.Closure.M α) :
        $name p ↔ IsaWitness.Std.Kit.Closure.WKeep.WKeep $reg p := by unfold $name; exact Iff.rfl
    theorem $closed : IsaWitness.Std.Kit.Closure.RL.ClosedRL
        (IsaWitness.Std.Kit.Closure.WKeep.sameRegs $reg)
        @$name := by
      have C := IsaWitness.Std.Kit.Closure.WKeep.wClosed $reg
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp only [$iff:ident] at * <;>
        first
        | exact C.pure _ | exact C.throw _ | exact C.logEvent _
                                               | exact C.occLabel _ | exact C.chooseAt _ _
        | exact C.choose _ | exact C.writeByte _ _
        | (apply C.readReg; assumption)
        | (apply C.bind <;> assumption)
        | (apply C.tryCatch <;> assumption))

set_option hygiene false in
/-- Close a `Name` goal (`write_keep Name : R`) over the ArmFull constructs and generated callee
lemmas `pfx.f`. -/
macro "write_keep_tac " name:ident pfx:ident : tactic => do
  let closed := Lean.mkIdent (name.getId ++ `closed)
  let iff := Lean.mkIdent (name.getId ++ `iff)
  `(tactic| repeat' (first
    | rl_heads $closed resolving wk_reg
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg;
        rw [$iff:ident]; refine IsaWitness.Std.Kit.Closure.WKeep.writeRegW _ _ _ ?_; wk_reg)
    | (ev_head ArmFull.writeReg; unfold ArmFull.writeReg;
        rw [$iff:ident]; refine IsaWitness.Std.Kit.Closure.WKeep.writeRegW _ _ _ ?_; wk_reg)
    | ev_known $pfx
    | rl_prims $closed resolving wk_reg
    | (ev_unfold_head)
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))

end IsaWitness.Std.Kit.Closure.WKeep
end
