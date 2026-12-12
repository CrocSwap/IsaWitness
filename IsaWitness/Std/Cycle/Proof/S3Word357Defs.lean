/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3LandScopeWords
public import IsaWitness.Std.Cycle.Proof.S3PmxevReadScope

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

/-- Apply a register restriction to bits 19:5; both register forms supply bit 20 set. -/
@[expose] def regFields357S (w : BitVec 32) (P : Int → Int → Int → Int → Int → Prop) : Prop :=
  P (2 + (w.extractLsb' 19 1).toNat : Nat) (w.extractLsb' 16 3).toNat
    (w.extractLsb' 12 4).toNat (w.extractLsb' 8 4).toNat (w.extractLsb' 5 3).toNat

@[expose] def read357S (a b n m d : Int) : Prop :=
  NotImpDefEnc a n ∧ NotPmxevCntrEnc a b n m d

@[expose] def write357S (a b n m d : Int) : Prop :=
  NotImpDefEnc a n ∧ NotPmuTempxtEnc a b n m d ∧ NotDbgTempxtEnc a b n m d ∧ NotGicTempxtEnc a b n m d

/-- A30 plus the register exclusions of D322/332/335/357. Configuration stays a state premise. -/
@[expose] def WordOK357S (w : BitVec 32) : Prop :=
  (ImpDefSysWord w = false ∧ LdxpOverlap128Word w = false ∧ SysTagZeroWord w = false) ∧
  (w &&& 0xfff00000#32 = 0xd5300000#32 → regFields357S w read357S) ∧
  (w &&& 0xfff00000#32 = 0xd5100000#32 → regFields357S w write357S)

end
end IsaWitness.Std.Cycle.Proof
