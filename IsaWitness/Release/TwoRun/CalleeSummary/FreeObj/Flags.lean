/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Alu
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Trace
@[expose] public section
open IsaWitness.ModelIface.Model IsaWitness.Std.UserView
namespace IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
open IsaWitness.Release.Export
open IsaWitness.Forms.Impl
set_option autoImplicit false
set_option maxRecDepth 100000


theorem le_of_flags (p : ProcState) (hn : p.N = 1#1) (hv : p.V = 0#1) :
    Forms.Conditional.holds 13#4 p = true := by
  rw [KitL1.holds_nzcv, hn, hv]
  rcases Push.bit1_cases p.Z with hz | hz <;> rcases Push.bit1_cases p.C with hc | hc <;>
    rw [hz, hc] <;> decide

theorem ne_true_of_flags (p : ProcState) (h : p.Z = 0#1) :
    Forms.Conditional.holds 1#4 p = true := by
  rw [KitL1.holds_nzcv, h]
  rcases Push.bit1_cases p.N with hn | hn <;> rcases Push.bit1_cases p.C with hc | hc <;>
    rcases Push.bit1_cases p.V with hv | hv <;> rw [hn, hc, hv] <;> decide

theorem Ent.g2_8 (e : Ent) : (e.gAt 2)[8] = (e.hi >>> 24).setWidth 64 := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.stepG_2 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 2 g = g := rfl

private theorem cmp247_fin : ∀ n : Fin 245,
    Sail.BitVec.extractLsb (AddWithCarry (BitVec.ofNat 32 n)
        (Forms.AddSubImm.opnd2 true (Forms.AddSubImm.immOf32 247#12 0#1))
        (Forms.AddSubImm.cin true)).2 3 3 = 1#1 ∧
      Sail.BitVec.extractLsb (AddWithCarry (BitVec.ofNat 32 n)
        (Forms.AddSubImm.opnd2 true (Forms.AddSubImm.immOf32 247#12 0#1))
        (Forms.AddSubImm.cin true)).2 0 0 = 0#1 := by
  decide +kernel

theorem cmp247_flags (u : UserRegs) (y : BitVec 32) (h : u.gpr 8 = y.setWidth 64)
    (hy : y.toNat < 245) :
    Sail.BitVec.extractLsb (KitL1.addSubImmU true cmp247 u).2 3 3 = 1#1 ∧
      Sail.BitVec.extractLsb (KitL1.addSubImmU true cmp247 u).2 0 0 = 0#1 := by
  change Sail.BitVec.extractLsb (AddWithCarry ((u.gpr 8).setWidth 32)
        (Forms.AddSubImm.opnd2 true (Forms.AddSubImm.immOf32 247#12 0#1))
        (Forms.AddSubImm.cin true)).2 3 3 = 1#1 ∧
      Sail.BitVec.extractLsb (AddWithCarry ((u.gpr 8).setWidth 32)
        (Forms.AddSubImm.opnd2 true (Forms.AddSubImm.immOf32 247#12 0#1))
        (Forms.AddSubImm.cin true)).2 0 0 = 0#1
  rw [h]
  have hy' : (y.setWidth 64).setWidth 32 = BitVec.ofNat 32 (⟨y.toNat, hy⟩ : Fin 245) := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [hy']
  exact cmp247_fin _

theorem Ent.g4_8 (e : Ent) : (e.gAt 4)[8] = (e.hi >>> 24).setWidth 64 := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.stepG_4 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 4 g = g := rfl

private theorem cmp245_fin : ∀ n : Fin 245,
    Sail.BitVec.extractLsb (AddWithCarry (BitVec.ofNat 32 n)
        (Forms.AddSubImm.opnd2 true (Forms.AddSubImm.immOf32 245#12 0#1))
        (Forms.AddSubImm.cin true)).2 2 2 = 0#1 := by
  decide +kernel

theorem cmp245_flags (u : UserRegs) (y : BitVec 32) (h : u.gpr 8 = y.setWidth 64)
    (hy : y.toNat < 245) :
    Sail.BitVec.extractLsb (KitL1.addSubImmU true cmp245 u).2 2 2 = 0#1 := by
  change Sail.BitVec.extractLsb (AddWithCarry ((u.gpr 8).setWidth 32)
        (Forms.AddSubImm.opnd2 true (Forms.AddSubImm.immOf32 245#12 0#1))
        (Forms.AddSubImm.cin true)).2 2 2 = 0#1
  rw [h]
  have hy' : (y.setWidth 64).setWidth 32 = BitVec.ofNat 32 (⟨y.toNat, hy⟩ : Fin 245) := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [hy']
  exact cmp245_fin _

theorem Ent.g6_8 (e : Ent) : (e.gAt 6)[8] = (e.hi >>> 24).setWidth 64 := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.stepG_6 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 6 g = g := rfl

private theorem cmp246_fin : ∀ n : Fin 245,
    Sail.BitVec.extractLsb (AddWithCarry (BitVec.ofNat 32 n)
        (Forms.AddSubImm.opnd2 true (Forms.AddSubImm.immOf32 246#12 0#1))
        (Forms.AddSubImm.cin true)).2 2 2 = 0#1 := by
  decide +kernel

theorem cmp246_flags (u : UserRegs) (y : BitVec 32) (h : u.gpr 8 = y.setWidth 64)
    (hy : y.toNat < 245) :
    Sail.BitVec.extractLsb (KitL1.addSubImmU true cmp246 u).2 2 2 = 0#1 := by
  change Sail.BitVec.extractLsb (AddWithCarry ((u.gpr 8).setWidth 32)
        (Forms.AddSubImm.opnd2 true (Forms.AddSubImm.immOf32 246#12 0#1))
        (Forms.AddSubImm.cin true)).2 2 2 = 0#1
  rw [h]
  have hy' : (y.setWidth 64).setWidth 32 = BitVec.ofNat 32 (⟨y.toNat, hy⟩ : Fin 245) := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [hy']
  exact cmp246_fin _


end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
