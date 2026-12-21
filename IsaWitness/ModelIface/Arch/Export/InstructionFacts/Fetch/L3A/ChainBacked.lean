/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.DefsP.T0_3
public import ArmFull.Fn.M0215
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.ModelIface.Arch.Fetch.L3A.ChainWalkDefs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.Vocab
import IsaWitness.ModelIface.Arch.Fetch.Internal.L3A.ChainBacked

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainBacked
set_option autoImplicit false

theorem chain_ok_page :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] {c : IsaWitness.Std.Translate.Cfg}
      {m : IsaWitness.Std.Translate.PhysMem} {tb ent : Nat → Nat} {page : Nat},
      IsaWitness.ModelIface.Arch.L3A.Chain.ChainLayout c m tb ent page →
        ∀ {acc : IsaWitness.Std.Translate.Access} {va : BitVec (64 : Nat)}
          {alt : IsaWitness.Std.Translate.Alt} {pa : Nat} {a' : IsaWitness.Std.Translate.Attrs}
          {nG gp : Bool},
          Membership.mem.{0, 0} (IsaWitness.Std.Translate.translate c m acc va).alts alt →
            Eq.{1} alt.outcome (IsaWitness.Std.Translate.Outcome.ok pa a' nG gp) →
              And (LE.le.{0} page pa) (LT.lt.{0} pa (HAdd.hAdd.{0, 0, 0} page (4096 : Nat))) :=
  @_root_.IsaWitness.ModelIface.Arch.L3A.Chain.chain_ok_page

theorem chain_reads :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] {c : IsaWitness.Std.Translate.Cfg}
      {m : IsaWitness.Std.Translate.PhysMem} {tb ent : Nat → Nat} {page : Nat},
      IsaWitness.ModelIface.Arch.L3A.Chain.ChainLayout c m tb ent page →
        ∀ (acc : IsaWitness.Std.Translate.Access) (va : BitVec (64 : Nat)) (x : Nat),
          Membership.mem.{0, 0} (IsaWitness.Std.Translate.translate c m acc va).reads x →
            IsaWitness.ModelIface.Arch.L3A.Chain.InTables tb x :=
  @_root_.IsaWitness.ModelIface.Arch.L3A.Chain.chain_reads

theorem dataMemoryBacked_of_chain :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] (s : IsaWitness.Std.State)
      (tb ent : Nat → Nat) (page : Nat),
      (∀ (va : BitVec (64 : Nat)),
          Eq.{1} (Option.isSome.{0} (IsaWitness.Std.Translate.cfgAt s va)) Bool.true) →
        (∀ (va : BitVec (64 : Nat)) (c : IsaWitness.Std.Translate.Cfg),
            Eq.{1} (IsaWitness.Std.Translate.cfgAt s va) (Option.some.{0} c) →
              Or (Eq.{1} (c.epd.or c.e0pd) Bool.true)
                (IsaWitness.ModelIface.Arch.L3A.Chain.ChainLayout c
                  (IsaWitness.Std.Translate.memOf s) tb ent page)) →
          (∀ (l : Nat),
              LE.le.{0} l (3 : Nat) → Eq.{1} (HMod.hMod.{0, 0, 0} (tb l) (4096 : Nat)) (0 : Nat)) →
            Eq.{1} (HMod.hMod.{0, 0, 0} page (4096 : Nat)) (0 : Nat) →
              (∀ (l : Nat),
                  LE.le.{0} l (3 : Nat) →
                    ∀ (i : Nat),
                      LT.lt.{0} i (4096 : Nat) →
                        IsaWitness.Std.Cycle.BackedRam s (HAdd.hAdd.{0, 0, 0} (tb l) i)) →
                (∀ (i : Nat),
                    LT.lt.{0} i (4096 : Nat) →
                      IsaWitness.Std.Cycle.BackedRam s (HAdd.hAdd.{0, 0, 0} page i)) →
                  LE.le.{0} (HAdd.hAdd.{0, 0, 0} page (4096 : Nat))
                      (HPow.hPow.{0, 0, 0} (2 : Nat) (56 : Nat)) →
                    (∀ (l : Nat), LE.le.{0} l (3 : Nat) → Ne.{1} (tb l) page) →
                      (∀ (k : ArmFull.AccessType),
                          Eq.{1}
                            (IsaWitness.Std.Translate.runVal (ArmFull.Functions.BigEndian k) s)
                            (Option.some.{0} Bool.false)) →
                        IsaWitness.Std.Cycle.DataMemoryBacked s :=
  @_root_.IsaWitness.ModelIface.Arch.L3A.Chain.dataMemoryBacked_of_chain

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainBacked
