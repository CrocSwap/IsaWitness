/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Arch.Fetch.L3A.TreeWalkDefs
import IsaWitness.ModelIface.Arch.Fetch.Internal.L3A.TreeWalk

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.TreeWalk
set_option autoImplicit false

theorem leaf_listed :
    ∀ {c : IsaWitness.Std.Translate.Cfg} {m : IsaWitness.Std.Translate.PhysMem}
      {tabs : List.{0} (Prod.{0, 0} Nat Nat)} {leaves : List.{0} Nat},
      IsaWitness.ModelIface.Arch.L3A.Tree.TreeLayoutData c m tabs leaves →
        ∀ {a : Nat},
          IsaWitness.ModelIface.Arch.L3A.Tree.LeafSlot tabs a →
            Eq.{1} ((IsaWitness.Std.Translate.readDesc m c.ee a).toNat.testBit (0 : Nat))
                Bool.true →
              And
                (Membership.mem.{0, 0} leaves
                  (c.leafBase (3 : Nat) (IsaWitness.Std.Translate.readDesc m c.ee a).toNat))
                (Eq.{1} ((IsaWitness.Std.Translate.readDesc m c.ee a).toNat.testBit (52 : Nat))
                  Bool.false) :=
  @_root_.IsaWitness.ModelIface.Arch.L3A.Tree.leaf_listed

theorem walk_good :
    ∀ {c : IsaWitness.Std.Translate.Cfg} {m : IsaWitness.Std.Translate.PhysMem}
      {tabs : List.{0} (Prod.{0, 0} Nat Nat)} {leaves : List.{0} Nat},
      IsaWitness.ModelIface.Arch.L3A.Tree.TreeLayoutData c m tabs leaves →
        ∀ (va : BitVec (64 : Nat)),
          IsaWitness.ModelIface.Arch.L3A.Tree.Good tabs c m
            (c.walkFrom m va (4 : Nat) c.startLevel c.tableBase0 { }) :=
  @_root_.IsaWitness.ModelIface.Arch.L3A.Tree.walk_good

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.TreeWalk
