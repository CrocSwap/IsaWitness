/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.Load
public import IsaWitness.Base.Tools.STwoRun

/-!
# `Forms.TwoRun.SysNs`: the load rules' system controls without `SPESampleSubclass`

`LdstKit.sysReads` contains `SPESampleSubclass`, read only by the SPE sampling tail (`speTail`,
when `SPESampleInFlight`). The C6 cycle frame needs that register secret (it is in
`CycleAmbient`), so the state-invariant load rules also come in a form (`*_ns`) that asks only
`sysReadsNs` (the rest of `sysReads`) public, plus `SpeIdle`: `SPESampleSubclass` public, or no
sample in flight in any `sinv` state. The access-control reads never look at
`SPESampleSubclass`: with it zeroed (`nsZ`, equal by `rfl` on each read) `SysEq` follows from
`sysReadsNs` agreement (`sysEq_nsZ`).
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface LdstKit Regime BtiStep Mem Forms.AddSubShift
set_option autoImplicit false

/-- `SPESampleSubclass`, the one entry of `sysReads` that only the SPE tail reads. -/
@[expose] def subclassLoc : Loc := .bBitVec_8 .SPESampleSubclass

/-- `sysReads` without `SPESampleSubclass`. -/
@[expose] def sysReadsNs : List Loc :=
  [.field .FeatureImpl, .field .SP_EL0, .field .TSTATE, .bBool .SPESampleInFlight] ++
    sys64.map Loc.bBitVec_64

theorem sysReadsNs_sub : ∀ l ∈ sysReadsNs, l ∈ sysReads := by
  intro l hl
  simp only [sysReadsNs, sysReads, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hl ⊢
  rcases hl with (h | h | h | h) | h <;> simp [h]

theorem sysReads_split : ∀ l ∈ sysReads, l = subclassLoc ∨ l ∈ sysReadsNs := by
  intro l hl
  simp only [sysReadsNs, sysReads, subclassLoc, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hl ⊢
  rcases hl with (h | h | h | h | h) | h <;> simp [h]

theorem subclass_mem : subclassLoc ∈ sysReads := by decide

theorem sysNs_of_all {ls : List Loc} (h : ∀ l ∈ sysReads, l ∈ ls) :
    ∀ l ∈ sysReadsNs, l ∈ ls :=
  fun l hl => h l (sysReadsNs_sub l hl)

/-- The registers with `SPESampleSubclass` zeroed. -/
@[expose] def nsZ (r : Regs) : Regs :=
  { r with bank_BitVec_8 := fun k => if k = .SPESampleSubclass then 0 else r.bank_BitVec_8 k }

theorem sysEq_nsZ {r r' : Regs} (h : Agree sysReadsNs r r') : SysEq (nsZ r) (nsZ r') where
  feat := by
    have := congrArg (fun q : Regs => q.FeatureImpl)
      (h _ (by decide : Loc.field .FeatureImpl ∈ sysReadsNs))
    exact (by simpa [Loc.copy] using this : r.FeatureImpl = r'.FeatureImpl)
  sp := (agree_SP_EL0 h (by decide) : r.SP_EL0 = r'.SP_EL0)
  tstate := by
    have := congrArg (fun q : Regs => q.TSTATE) (h _ (by
        decide : Loc.field .TSTATE ∈ sysReadsNs))
    exact (by simpa [Loc.copy] using this : r.TSTATE = r'.TSTATE)
  inflight := (agree_bBool h .SPESampleInFlight (by decide) :
    r.bank_Bool .SPESampleInFlight = r'.bank_Bool .SPESampleInFlight)
  subclass := rfl
  b64 := fun k hk => (agree_b64 h k (List.mem_append_right _ (List.mem_map.2 ⟨k, hk, rfl⟩)) :
    r.bank_BitVec_64 k = r'.bank_BitVec_64 k)

theorem accSites_agree_ns {r r' : Regs} (h : Agree sysReadsNs r r') :
    accSites r = accSites r' := by
  have := accSites_agree (sysEq_nsZ h); exact this

theorem accGPR0_agree_ns {r r' : Regs} (h : Agree sysReadsNs r r') (memop : MemOp)
    (nt tc : Bool) (D : AccessDescriptor) :
    accGPR0 memop nt false tc D r = accGPR0 memop nt false tc D r' := by
  have := accGPR0_agree (sysEq_nsZ h) memop nt tc D; exact this

theorem regime0Sites_agree_ns {r r' : Regs} (h : Agree sysReadsNs r r') :
    regime0Sites r = regime0Sites r' := by
  have := regime0Sites_agree (sysEq_nsZ h); exact this

theorem spBad_agree_ns {r r' : Regs} (h : Agree sysReadsNs r r') : spBad r = spBad r' := by
  have := spBad_agree (sysEq_nsZ h); exact this

theorem sp_agree_ns {r r' : Regs} (h : Agree sysReadsNs r r') : r.SP_EL0 = r'.SP_EL0 :=
  agree_SP_EL0 h (by decide)

/-- The SPE premise of the `_ns` load rules: `SPESampleSubclass` public, or no SPE sample in
flight in any `sinv` state (then `speTail` does nothing). -/
@[expose] def SpeIdle (S : SLab) : Prop :=
  subclassLoc ∈ S.lab.pub ∨
    ∀ s : State, S.sinv s → Register.SPESampleInFlight.get s.regs = false

theorem SpeIdle.of_pub {S : SLab} (h : subclassLoc ∈ S.lab.pub) : SpeIdle S := Or.inl h

theorem SpeIdle.drop {S : SLab} (h : SpeIdle S) (Rt : BitVec 5) :
    SpeIdle (S.drop (xFp Rt)) := by
  rcases h with h | h
  · left
    simp only [SLab.drop, Lab.drop, List.mem_filter, List.all_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true]
    exact ⟨h, xFp_misses (fun i e => by cases e)⟩
  · exact Or.inr h

end IsaWitness.Forms.TwoRun
