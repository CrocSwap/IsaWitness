/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.DefsP.T0_3
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Translate.PropsDefs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Translate.Internal.PropsAddr

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.PropsAddr
set_option autoImplicit false

theorem granuleBits_ge :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] (g : ArmFull.TGx),
      LE.le.{0} (12 : Nat) (IsaWitness.Std.Translate.granuleBits g) :=
  @_root_.IsaWitness.Std.Translate.granuleBits_ge

theorem offsetKept :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch], IsaWitness.Std.Translate.OffsetKept :=
  @_root_.IsaWitness.Std.Translate.offsetKept

theorem ok_alt_src :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] {c : IsaWitness.Std.Translate.Cfg}
      {m : IsaWitness.Std.Translate.PhysMem} {acc : IsaWitness.Std.Translate.Access}
      {va : BitVec (64 : Nat)} {alt : IsaWitness.Std.Translate.Alt} {pa : Nat}
      {a' : IsaWitness.Std.Translate.Attrs} {nG gp : Bool},
      Membership.mem.{0, 0} (IsaWitness.Std.Translate.translate c m acc va).alts alt →
        Eq.{1} alt.outcome (IsaWitness.Std.Translate.Outcome.ok pa a' nG gp) →
          Exists.{1} fun (r : List.{0} Nat) =>
            Exists.{1} fun (level : Nat) =>
              Exists.{1} fun (a : Nat) =>
                Exists.{1} fun (d : BitVec (64 : Nat)) =>
                  Exists.{1} fun (t : IsaWitness.Std.Translate.TablePerms) =>
                    And (Not (Eq.{1} ((c.epd.or (c.vaOutOfRange acc va)).or c.e0pd) Bool.true))
                      (And
                        (Eq.{1} (c.walkFrom m va (4 : Nat) c.startLevel c.tableBase0 { })
                          (Prod.mk.{0, 0} r
                            (Except.ok.{0, 0}
                              (Prod.mk.{0, 0} level (Prod.mk.{0, 0} a (Prod.mk.{0, 0} d t))))))
                        (Eq.{1} alt
                          (IsaWitness.Std.Translate.okAltOf c acc va level a d
                            ((c.dbmWritable d.toNat).and acc.write)))) :=
  @_root_.IsaWitness.Std.Translate.ok_alt_src

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.PropsAddr
