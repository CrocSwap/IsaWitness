module
public import IsaWitness.ModelIface.Arch.Translate.Defs.Pre
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Arch.Translate.Internal.Props
public import IsaWitness.Arch.Interface.Translate.View

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

theorem walkFrom_eq_pre (c : Cfg) (m : PhysMem) (va : BitVec 64) :
    ∀ (fuel level base : Nat) (t : TablePerms),
      c.walkFrom m va fuel level base t =
        ((walkPre c m va fuel level base t).1, (walkPre c m va fuel level base t).2.bind (leafCheck
            c va))
  | 0, level, base, t => rfl
  | fuel + 1, level, base, t => by
    simp only [Cfg.walkFrom, walkPre]
    split
    · rfl
    · split
      · rfl
      · split
        · rw [walkFrom_eq_pre c m va fuel]
        · split
          · simp only [Except.bind, leafCheck]
            split <;> (try split) <;> (try split) <;> (try split) <;> rfl
          · rfl

theorem leafCheck_eq (c : Cfg) (va : BitVec 64) (lvl a : Nat) (d : BitVec 64) (tp : TablePerms) :
    leafCheck c va (lvl, a, d, tp) =
      if (c.contiguous lvl d.toNat &&
          (decide (granuleBits c.tgx + stride c.tgx * (3 - lvl) + contiguousLog c.tgx lvl >
          c.iaBits) && c.contigFault)) = true then .error (.translation, lvl)
      else if (decide (lvl < 3) && (d.getLsbD 16 && c.nTFault)) = true then
             .error (.translation, lvl)
      else if c.oaOutOfRange (c.outputAddr lvl (c.leafBase lvl d.toNat) d.toNat va) = true then
             .error (.addressSize, lvl)
      else if (!d.getLsbD 10 && !c.ha) = true then .error (.accessFlag, lvl)
      else .ok (lvl, a, d, tp) := by
  simp only [leafCheck, Bool.and_assoc, BitVec.testBit_toNat]
end IsaWitness.Std.Translate.Proof
