/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Translate.Internal.PropsWalk

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.PropsWalk
set_option autoImplicit false

open IsaWitness.Std.Translate in
theorem leafUpdate_source [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    {a : Nat} {d : BitVec 64} {af db : Bool} {u : LeafUpdate}
    (h : leafUpdate a d af db = some u) : u.addr = a ∧ u.old = d :=
  ⟨(leafUpdate_bits h).1, (leafUpdate_bits h).2.1⟩

theorem readDesc_congr :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] {m m' : IsaWitness.Std.Translate.PhysMem}
      (ee : Bool) {a : Nat},
      (∀ (i : Nat),
          LT.lt.{0} i (8 : Nat) →
            Eq.{1} (m (HAdd.hAdd.{0, 0, 0} a i)) (m' (HAdd.hAdd.{0, 0, 0} a i))) →
        Eq.{1} (IsaWitness.Std.Translate.readDesc m ee a)
          (IsaWitness.Std.Translate.readDesc m' ee a) :=
  @_root_.IsaWitness.Std.Translate.readDesc_congr

theorem readSetLocal :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch], IsaWitness.Std.Translate.ReadSetLocal :=
  @_root_.IsaWitness.Std.Translate.readSetLocal

theorem translate_noleaf :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] (c : IsaWitness.Std.Translate.Cfg)
      (m : IsaWitness.Std.Translate.PhysMem) (acc : IsaWitness.Std.Translate.Access)
      (va : BitVec (64 : Nat)),
      Eq.{1} ((c.epd.or (c.vaOutOfRange acc va)).or c.e0pd) Bool.true →
        Eq.{1} (IsaWitness.Std.Translate.translate c m acc va)
          { reads := List.nil.{0}, leaf := Option.none.{0},
            alts :=
              List.cons.{0}
                {
                  outcome :=
                    IsaWitness.Std.Translate.Outcome.fault
                      IsaWitness.Std.Translate.FaultKind.translation (0 : Nat),
                  update := Option.none.{0} }
                List.nil.{0},
            residuals := List.nil.{0} } :=
  @_root_.IsaWitness.Std.Translate.translate_noleaf

theorem translate_reads :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] (c : IsaWitness.Std.Translate.Cfg)
      (m : IsaWitness.Std.Translate.PhysMem) (acc : IsaWitness.Std.Translate.Access)
      (va : BitVec (64 : Nat)),
      Not (Eq.{1} ((c.epd.or (c.vaOutOfRange acc va)).or c.e0pd) Bool.true) →
        Eq.{1} (IsaWitness.Std.Translate.translate c m acc va).reads
          (Prod.fst.{0, 0} (c.walkFrom m va (4 : Nat) c.startLevel c.tableBase0 { })) :=
  @_root_.IsaWitness.Std.Translate.translate_reads

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.PropsWalk
