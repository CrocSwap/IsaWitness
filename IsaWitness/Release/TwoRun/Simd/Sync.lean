/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.LoadPrefix
public import IsaWitness.Release.TwoRun.Simd.Pair

public section
namespace IsaWitness.Release.TwoRun.Simd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

open IsaWitness.Std.TwoRun IsaWitness.Std.LdstKit

private theorem draw_eq {s t : State} (hc : s.choiceState = t.choiceState)
    (ho : s.choiceOcc = t.choiceOcc) : Mem.adDraw s = Mem.adDraw t := by
  have h : Mem.adDraw s =
      Mem.adDraw { t with choiceState := s.choiceState, choiceOcc := s.choiceOcc } := by
    rfl
  rw [h, hc, ho]

private theorem sys_eq {r t : Regs} (hf : r.FeatureImpl = t.FeatureImpl)
    (hb : r.bank_BitVec_64 = t.bank_BitVec_64)
    (ht : r.TSTATE = t.TSTATE) (hel : r.PSTATE.EL = t.PSTATE.EL)
    (hm : r.PSTATE.SM = t.PSTATE.SM) (tag : Bool) (a : AccessDescriptor) :
    Mem.accASIMD0 .MemOp_LOAD false tag a r = Mem.accASIMD0 .MemOp_LOAD false tag a t ∧
    Mem.accVectorSites r = Mem.accVectorSites t ∧ regime0Sites r = regime0Sites t := by
  let u := { t with
    FeatureImpl := r.FeatureImpl
    bank_BitVec_64 := r.bank_BitVec_64
    TSTATE := r.TSTATE
    PSTATE := { t.PSTATE with EL := r.PSTATE.EL, SM := r.PSTATE.SM } }
  have eq : u = t := by unfold u; rw [hf, hb, ht, hel, hm]
  have d : Mem.accASIMD0 .MemOp_LOAD false tag a r = Mem.accASIMD0 .MemOp_LOAD false tag a u := rfl
  have m : Mem.accVectorSites r = Mem.accVectorSites u := rfl
  have p : regime0Sites r = regime0Sites u := rfl
  rw [eq] at d m p
  exact ⟨d, m, p⟩

private theorem slow_desc {S : SLab} {s t : State} (h : SInvOccIndep S.sinv)
    (hf : s.regs.FeatureImpl = t.regs.FeatureImpl)
    (hb : s.regs.bank_BitVec_64 = t.regs.bank_BitVec_64)
    (hs : SLow S s t) : SLow S (descriptorStart s) (descriptorStart t) := by
  let fp := fun r : Regs => hostSites r ++ (if hostAt r then [] else [2417]) ++ el2Sites r ++
    (if el2At r && el2TrapUsesFpen r then [2416] else [])
  have eq : fp s.regs = fp t.regs := by
    have step : fp s.regs = fp { t.regs with
        FeatureImpl := s.regs.FeatureImpl
        bank_BitVec_64 := s.regs.bank_BitVec_64 } := rfl
    rw [step, hf, hb]
  change SLow S (BtiStep.bumpsState [4612,4613] (BtiStep.bumpsState (fp s.regs) s))
    (BtiStep.bumpsState [4612,4613] (BtiStep.bumpsState (fp t.regs) t))
  rw [eq]
  exact slow_sites h _ (slow_sites h _ hs)

/-- Sufficient conditions for calling a same-request memory supplier.
Only the selected base is compared among GPRs. The system-register bank
condition is conservative and no equality is needed on vector contents. -/
theorem read_sync (rn : BitVec 5) (imm : BitVec 9) (n : Nat) {S : SLab} {s t : State}
    (ho : SInvOccIndep S.sinv) (hs : SLow S s t)
    (hf : s.regs.FeatureImpl = t.regs.FeatureImpl)
    (hb : s.regs.bank_BitVec_64 = t.regs.bank_BitVec_64)
    (ht : s.regs.TSTATE = t.regs.TSTATE)
    (hel : s.regs.PSTATE.EL = t.regs.PSTATE.EL)
    (hm : s.regs.PSTATE.SM = t.regs.PSTATE.SM)
    (base : (if rn.toNat = 31 then s.regs.SP_EL0 else Forms.AddSubShift.rd64 rn s.regs) =
      (if rn.toNat = 31 then t.regs.SP_EL0 else Forms.AddSubShift.rd64 rn t.regs)) :
    SLow S (readStart rn s) (readStart rn t) ∧
      loadAddress rn imm s.regs = loadAddress rn imm t.regs ∧
      loadDescriptor rn s = loadDescriptor rn t ∧
      loadRead n rn imm s = loadRead n rn imm t := by
  have hd := slow_desc ho hf hb hs
  have ha := draw_eq hd.1.choice hd.1.occ
  obtain ⟨hdsc, hv, hp⟩ := sys_eq hf hb ht hel hm (rn.toNat != 31) (Mem.adDraw (descriptorStart t))
  have addr : loadAddress rn imm s.regs = loadAddress rn imm t.regs := by
    unfold loadAddress
    rw [base]
  have de : loadDescriptor rn s = loadDescriptor rn t := by
    unfold loadDescriptor
    rw [ha, hdsc]
  refine ⟨?_, addr, de, by unfold loadRead; rw [addr, de]⟩
  unfold readStart
  simp only [hv]
  have hskip := slow_sites ho (Mem.accVectorSites t.regs) (slow_sites ho [769] hd)
  split
  · unfold spCheckState
    have hr (u : State) :
        (skipState (Mem.accVectorSites t.regs) (bumpState 769 (descriptorStart u))).regs =
          u.regs := (skipState_regs _ _).trans (descriptor_regs u)
    rw [hr, hr, hp]
    exact slow_sites ho [667] (slow_sites ho _ (slow_sites ho [1352] hskip))
  · exact hskip

end IsaWitness.Release.TwoRun.Simd
