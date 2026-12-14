/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Arch.Interface.Translate.PropsUpd
public import IsaWitness.Arch.Interface.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsUpd
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.UserView IsaWitness.Std.Mem.Store

namespace IsaWitness.ModelIface.Arch.S3Straddle
set_option autoImplicit false

/-- [F] (D903): Arch-layer straddle & TakenInv facts for `Cycle.Proof.S3V2`. -/
class Facts [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  cfgAt_sameVARange : ∀ (s : State) (va vb : BitVec 64),
    vb.getLsbD 55 = va.getLsbD 55 → Translate.cfgAt s vb = Translate.cfgAt s va
  txsz_ge_12 : ∀ {s : State} {va : BitVec 64} {c : Translate.Cfg},
    Translate.cfgAt s va = some c → 12 ≤ c.txsz
  e0pd_upper_tcr : ∀ {s : State} {va : BitVec 64} {c : Translate.Cfg},
    Translate.cfgAt s va = some c → va.getLsbD 55 = true →
    featureAt s.regs .FEAT_E0PD = true →
    (c.regime = .Regime_EL20 → _get_TCR_EL2_Type_E0PD1 (Register.TCR_EL2.get s.regs) = 1#1) →
    (c.regime = .Regime_EL10 → _get_TCR_EL1_Type_E0PD1 (Register.TCR_EL1.get s.regs) = 1#1) →
    c.e0pd = true
  applyUpdate_get?_outside : ∀ (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8))
    (update : Option LeafUpdate) (pa : Nat) (outside : OutsideLeafWrite update pa),
    (applyUpdate ee m update)[pa]? = m[pa]?
  inQuantity16_toNat : ∀ {va : BitVec 64} {n : Nat},
    inQuantity16 va n → 1 ≤ n → n ≤ 16 → va.toNat % 16 + n ≤ 16
  offsetKept : ∀ (c : Cfg) (m : PhysMem) (a : Access) (va : BitVec 64)
    (alt : Alt) (pa : Nat) (attrs : Attrs) (ng gp : Bool),
    alt ∈ (translate c m a va).alts → alt.outcome = .ok pa attrs ng gp →
    pa % 2 ^ granuleBits c.tgx = va.toNat % 2 ^ granuleBits c.tgx
  readDesc_writeDesc : ∀ (m : PhysMem) (ee : Bool) (A : Nat) (v : BitVec 64),
    readDesc (writeDesc m ee A v) ee A = v
  readDesc_writeDesc_other : ∀ (m : PhysMem) (ee : Bool) (A : Nat) (v : BitVec 64) (x : Nat),
    A % 8 = 0 → x % 8 = 0 → x ≠ A → readDesc (writeDesc m ee A v) ee x = readDesc m ee x
  readDesc_congr : ∀ {m m' : PhysMem} (ee : Bool) {a : Nat},
    (∀ i < 8, m (a + i) = m' (a + i)) → readDesc m ee a = readDesc m' ee a
  leafUpdate_bits : ∀ (a : Nat) (d : BitVec 64) (af db : Bool) (u : LeafUpdate),
    leafUpdate a d af db = some u →
    FlagsOnly d u.new ∧
    (∀ k, u.new.getLsbD k = ((decide (k = 10) && af) || (d.getLsbD k &&
      !(decide (k = 7) && db))))
  tableBase0_aligned : ∀ (c : Cfg), c.tableBase0 % 8 = 0
  descAddr_aligned : ∀ (c : Cfg) (level base : Nat) (va : BitVec 64),
    base % 8 = 0 → c.descAddr level base va % 8 = 0
  nextTable_aligned : ∀ (c : Cfg) (d : Nat), c.nextTable d % 8 = 0
  walkUpdateIsFlags : IsaWitness.Std.ArchFacts.WalkUpdateIsFlags
  cfgAtSharedWalkControls : IsaWitness.Std.ArchFacts.CfgAtSharedWalkControls

end IsaWitness.ModelIface.Arch.S3Straddle
