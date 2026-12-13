module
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

omit hMF in
/-- The leaf checks the model makes after its walk loop (contiguous, nT, output range, AF), in the
  spec's order. -/
def leafCheck (c : Cfg) (va : BitVec 64) (x : Nat × Nat × BitVec 64 × TablePerms) :
    Except (FaultKind × Nat) (Nat × Nat × BitVec 64 × TablePerms) :=
  let (level, _, d, _) := x
  let dn := d.toNat
  let tsize := granuleBits c.tgx + stride c.tgx * (3 - level)
  let contigBad := c.contiguous level dn && tsize + contiguousLog c.tgx level > c.iaBits &&
      c.contigFault
  let oa := c.outputAddr level (c.leafBase level dn) dn va
  if contigBad then .error (.translation, level)
  else if level < 3 && dn.testBit 16 && c.nTFault then .error (.translation, level)
  else if c.oaOutOfRange oa then .error (.addressSize, level)
  else if !dn.testBit 10 && !c.ha then .error (.accessFlag, level)
  else .ok x

omit hMF in
/-- `walkFrom` without the leaf checks: the walk the model's loop performs. -/
def walkPre (c : Cfg) (m : PhysMem) (va : BitVec 64) :
    (fuel level base : Nat) → TablePerms → List Nat × Except (FaultKind × Nat) (Nat × Nat × BitVec
        64 × TablePerms)
  | 0, level, _, _ => ([], .error (.translation, level))
  | fuel + 1, level, base, t =>
    let a := c.descAddr level base va
    if c.oaOutOfRange a then
        ([], .error (.addressSize, if level == c.startLevel then 0 else level - 1)) else
    let d := readDesc m c.ee a
    let dn := d.toNat
    let r : List Nat × Except (FaultKind × Nat) (Nat × Nat × BitVec 64 × TablePerms) :=
      if !dn.testBit 0 then ([], .error (.translation, level))
      else if dn.testBit 1 && level != 3 then
        walkPre c m va fuel (level + 1) (c.nextTable dn) (if c.hpd then t else t.add dn)
      else if dn.testBit 1 || c.blockOK level then ([], .ok (level, a, d, t))
      else ([], .error (.translation, level))
    (a :: r.1, r.2)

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
