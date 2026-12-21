/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.DefsP.T0_3
public import ArmFull.Fn.M0215
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.ModelIface.Arch.Fetch.L3A.TreeWalkDefs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.Vocab
import IsaWitness.ModelIface.Arch.Fetch.Internal.L3A.TreeBacked

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.TreeBacked
set_option autoImplicit false

theorem dataMemoryBacked_of_tree :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] (s : IsaWitness.Std.State)
      (tabs : List.{0} (Prod.{0, 0} Nat Nat)) (leaves : List.{0} Nat),
      (∀ (va : BitVec (64 : Nat)),
          Eq.{1} (Option.isSome.{0} (IsaWitness.Std.Translate.cfgAt s va)) Bool.true) →
        (∀ (va : BitVec (64 : Nat)) (c : IsaWitness.Std.Translate.Cfg),
            Eq.{1} (IsaWitness.Std.Translate.cfgAt s va) (Option.some.{0} c) →
              Or (Eq.{1} (c.epd.or c.e0pd) Bool.true)
                (IsaWitness.ModelIface.Arch.L3A.Tree.TreeLayout c
                  (IsaWitness.Std.Translate.memOf s) tabs leaves)) →
          (∀ (p : Prod.{0, 0} Nat Nat),
              Membership.mem.{0, 0} tabs p →
                Eq.{1} (HMod.hMod.{0, 0, 0} (Prod.snd.{0, 0} p) (4096 : Nat)) (0 : Nat)) →
            (∀ (q : Nat),
                Membership.mem.{0, 0} leaves q →
                  Eq.{1} (HMod.hMod.{0, 0, 0} q (4096 : Nat)) (0 : Nat)) →
              (∀ (p : Prod.{0, 0} Nat Nat),
                  Membership.mem.{0, 0} tabs p →
                    ∀ (i : Nat),
                      LT.lt.{0} i (4096 : Nat) →
                        IsaWitness.Std.Cycle.BackedRam s
                          (HAdd.hAdd.{0, 0, 0} (Prod.snd.{0, 0} p) i)) →
                (∀ (q : Nat),
                    Membership.mem.{0, 0} leaves q →
                      ∀ (i : Nat),
                        LT.lt.{0} i (4096 : Nat) →
                          IsaWitness.Std.Cycle.BackedRam s (HAdd.hAdd.{0, 0, 0} q i)) →
                  (∀ (q : Nat),
                      Membership.mem.{0, 0} leaves q →
                        LE.le.{0} (HAdd.hAdd.{0, 0, 0} q (4096 : Nat))
                          (HPow.hPow.{0, 0, 0} (2 : Nat) (56 : Nat))) →
                    (∀ (p : Prod.{0, 0} Nat Nat),
                        Membership.mem.{0, 0} tabs p →
                          ∀ (q : Nat),
                            Membership.mem.{0, 0} leaves q → Ne.{1} (Prod.snd.{0, 0} p) q) →
                      (∀ (k : ArmFull.AccessType),
                          Eq.{1}
                            (IsaWitness.Std.Translate.runVal (ArmFull.Functions.BigEndian k) s)
                            (Option.some.{0} Bool.false)) →
                        IsaWitness.Std.Cycle.DataMemoryBacked s :=
  @_root_.IsaWitness.ModelIface.Arch.L3A.Tree.dataMemoryBacked_of_tree

theorem tree_ok_page :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] {c : IsaWitness.Std.Translate.Cfg}
      {m : IsaWitness.Std.Translate.PhysMem} {tabs : List.{0} (Prod.{0, 0} Nat Nat)}
      {leaves : List.{0} Nat},
      IsaWitness.ModelIface.Arch.L3A.Tree.TreeLayout c m tabs leaves →
        ∀ {acc : IsaWitness.Std.Translate.Access} {va : BitVec (64 : Nat)}
          {alt : IsaWitness.Std.Translate.Alt} {pa : Nat} {a' : IsaWitness.Std.Translate.Attrs}
          {nG gp : Bool},
          Membership.mem.{0, 0} (IsaWitness.Std.Translate.translate c m acc va).alts alt →
            Eq.{1} alt.outcome (IsaWitness.Std.Translate.Outcome.ok pa a' nG gp) →
              Exists.{1} fun (q : Nat) =>
                And (Membership.mem.{0, 0} leaves q)
                  (And (LE.le.{0} q pa) (LT.lt.{0} pa (HAdd.hAdd.{0, 0, 0} q (4096 : Nat)))) :=
  @_root_.IsaWitness.ModelIface.Arch.L3A.Tree.tree_ok_page

theorem tree_reads :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] {c : IsaWitness.Std.Translate.Cfg}
      {m : IsaWitness.Std.Translate.PhysMem} {tabs : List.{0} (Prod.{0, 0} Nat Nat)}
      {leaves : List.{0} Nat},
      IsaWitness.ModelIface.Arch.L3A.Tree.TreeLayout c m tabs leaves →
        ∀ (acc : IsaWitness.Std.Translate.Access) (va : BitVec (64 : Nat)) (x : Nat),
          Membership.mem.{0, 0} (IsaWitness.Std.Translate.translate c m acc va).reads x →
            IsaWitness.ModelIface.Arch.L3A.Tree.InTabs tabs x :=
  @_root_.IsaWitness.ModelIface.Arch.L3A.Tree.tree_reads

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.TreeBacked
