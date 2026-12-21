/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.DefsP.T0_3
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Arch.Fetch.L3A.ChainWalkDefs
import IsaWitness.ModelIface.Arch.Fetch.Internal.L3A.ChainWalk

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainWalk
set_option autoImplicit false

theorem chainLayout_iff :
    ∀ {c : IsaWitness.Std.Translate.Cfg} {m : IsaWitness.Std.Translate.PhysMem}
      {tb ent : Nat → Nat} {page : Nat},
      Iff (IsaWitness.ModelIface.Arch.L3A.Chain.ChainLayout c m tb ent page)
        (And (Eq.{1} c.tgx ArmFull.TGx.TGx_4KB)
          (And (Eq.{1} c.iaBits (48 : Nat))
            (And (Eq.{1} c.tableBase0 (tb (0 : Nat)))
              (And
                (∀ (l : Nat),
                  LE.le.{0} l (3 : Nat) →
                    Eq.{1} (HMod.hMod.{0, 0, 0} (tb l) (4096 : Nat)) (0 : Nat))
                (And
                  (∀ (l : Nat),
                    LE.le.{0} l (3 : Nat) →
                      And (LE.le.{0} (tb l) (ent l))
                        (And (LT.lt.{0} (ent l) (HAdd.hAdd.{0, 0, 0} (tb l) (4096 : Nat)))
                          (Eq.{1} (HMod.hMod.{0, 0, 0} (ent l) (8 : Nat)) (0 : Nat))))
                  (And
                    (∀ (l : Nat),
                      LE.le.{0} l (3 : Nat) →
                        ∀ (a : Nat),
                          LE.le.{0} (tb l) a →
                            LT.lt.{0} a (HAdd.hAdd.{0, 0, 0} (tb l) (4096 : Nat)) →
                              Eq.{1} (HMod.hMod.{0, 0, 0} a (8 : Nat)) (0 : Nat) →
                                Ne.{1} a (ent l) →
                                  Eq.{1}
                                    ((IsaWitness.Std.Translate.readDesc m c.ee a).toNat.testBit
                                      (0 : Nat))
                                    Bool.false)
                    (And
                      (∀ (l : Nat),
                        LT.lt.{0} l (3 : Nat) →
                          And
                            (Eq.{1}
                              ((IsaWitness.Std.Translate.readDesc m c.ee (ent l)).toNat.testBit
                                (0 : Nat))
                              Bool.true)
                            (And
                              (Eq.{1}
                                ((IsaWitness.Std.Translate.readDesc m c.ee (ent l)).toNat.testBit
                                  (1 : Nat))
                                Bool.true)
                              (Eq.{1}
                                (c.nextTable
                                  (IsaWitness.Std.Translate.readDesc m c.ee (ent l)).toNat)
                                (tb (HAdd.hAdd.{0, 0, 0} l (1 : Nat))))))
                      (And
                        (And
                          (Eq.{1}
                            (c.leafBase (3 : Nat)
                              (IsaWitness.Std.Translate.readDesc m c.ee (ent (3 : Nat))).toNat)
                            page)
                          (Eq.{1}
                            ((IsaWitness.Std.Translate.readDesc m c.ee
                                    (ent (3 : Nat))).toNat.testBit
                              (52 : Nat))
                            Bool.false))
                        (Eq.{1} (HMod.hMod.{0, 0, 0} page (4096 : Nat)) (0 : Nat)))))))))) :=
  @_root_.IsaWitness.ModelIface.Arch.L3A.Chain.chainLayout_iff

theorem descAddr_in :
    ∀ {c : IsaWitness.Std.Translate.Cfg},
      Eq.{1} c.tgx ArmFull.TGx.TGx_4KB →
        Eq.{1} c.iaBits (48 : Nat) →
          ∀ {l b : Nat},
            LE.le.{0} l (3 : Nat) →
              Eq.{1} (HMod.hMod.{0, 0, 0} b (4096 : Nat)) (0 : Nat) →
                ∀ (va : BitVec (64 : Nat)),
                  And (LE.le.{0} b (c.descAddr l b va))
                    (And (LT.lt.{0} (c.descAddr l b va) (HAdd.hAdd.{0, 0, 0} b (4096 : Nat)))
                      (Eq.{1} (HMod.hMod.{0, 0, 0} (c.descAddr l b va) (8 : Nat)) (0 : Nat))) :=
  @_root_.IsaWitness.ModelIface.Arch.L3A.Chain.descAddr_in

theorem or_page :
    ∀ {b x : Nat},
      Eq.{1} (HMod.hMod.{0, 0, 0} b (4096 : Nat)) (0 : Nat) →
        LT.lt.{0} x (4096 : Nat) → Eq.{1} (HOr.hOr.{0, 0, 0} b x) (HAdd.hAdd.{0, 0, 0} b x) :=
  @_root_.IsaWitness.ModelIface.Arch.L3A.Chain.or_page

theorem startLevel0 :
    ∀ {c : IsaWitness.Std.Translate.Cfg},
      Eq.{1} c.tgx ArmFull.TGx.TGx_4KB → Eq.{1} c.iaBits (48 : Nat) → Eq.{1} c.startLevel (0 : Nat) :=
  @_root_.IsaWitness.ModelIface.Arch.L3A.Chain.startLevel0

theorem walk_good :
    ∀ {c : IsaWitness.Std.Translate.Cfg} {m : IsaWitness.Std.Translate.PhysMem}
      {tb ent : Nat → Nat} {page : Nat},
      IsaWitness.ModelIface.Arch.L3A.Chain.ChainLayoutData c m tb ent page →
        ∀ (va : BitVec (64 : Nat)),
          IsaWitness.ModelIface.Arch.L3A.Chain.Good tb ent c m
            (c.walkFrom m va (4 : Nat) c.startLevel c.tableBase0 { }) :=
  @_root_.IsaWitness.ModelIface.Arch.L3A.Chain.walk_good

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainWalk
