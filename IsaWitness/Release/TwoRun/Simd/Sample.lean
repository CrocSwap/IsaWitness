/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.SampleDefs
public import IsaWitness.Release.TwoRun.Simd.Pair
public import IsaWitness.Release.TwoRun.Simd.Lanes

public section
namespace IsaWitness.Release.TwoRun.Simd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

open IsaWitness.Std.TwoRun IsaWitness.Std.LdstKit IsaWitness.Forms.TwoRun

variable {S : SLab} {s t : State}

private theorem spe_agree (h : SampleStable S) (hs : SLow S s t) :
    Agree speFp (speSIMDFP s.regs) (speSIMDFP t.regs) := by
  have he : s.regs.bank_BitVec_8 .SPESampleSubclass = t.regs.bank_BitVec_8 .SPESampleSubclass := by
    have eq := congrArg (fun r : Regs => r.bank_BitVec_8 .SPESampleSubclass)
      (hs.1.regs _ h.subclass)
    simpa [Loc.copy] using eq
  intro l hl
  simp only [speFp, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;>
    simp [speSIMDFP, speGPR, Loc.copy, he]

theorem slow_sample (h : SampleStable S) (hs : SLow S s t) :
    SLow S (sampleEnd s) (sampleEnd t) := by
  have hf : Register.SPESampleInFlight.get s.regs = Register.SPESampleInFlight.get t.regs := by
    have eq := congrArg (fun r : Regs => r.bank_Bool .SPESampleInFlight) (hs.1.regs _ h.flight)
    exact eq
  unfold sampleEnd
  rw [hf]
  split
  · refine slow_setRegs_pub (S := S) (M := S) (g := fun _ => speSIMDFP) (g' := fun _ => speSIMDFP)
      (fun _ => speSIMDFP_frames) (fun _ => speSIMDFP_frames)
      (fun _ _ => spe_agree h) (fun l hl => ?_) (fun _ h => h)
      (fun _ => h.reg _) (fun _ => h.reg _) h.state h.state s t hs
    by_cases hm : l ∈ speFp
    · exact .inl hm
    · refine .inr ⟨hl, fun w hw => ?_⟩
      cases hv : w.overlaps l with
      | false => rfl
      | true =>
        rcases overlaps_eq hv with e | ⟨_, e, _⟩ | ⟨_, e, _⟩
        · exact absurd (e ▸ hw) hm
        · subst e; simp [speFp] at hw
        · subst e; simp [speFp] at hw
  · exact hs

theorem sample_drop (d : Fin 32) (h : SampleStable S) : SampleStable (S.drop [.z d]) := by
  refine ⟨?_, ?_, h.reg, h.state⟩
  · exact List.mem_filter.mpr ⟨h.flight, rfl⟩
  · exact List.mem_filter.mpr ⟨h.subclass, rfl⟩

theorem load_lanes {n : Nat} (d : Fin 32) (v : BitVec n) (s : State) (j : Fin 32) :
    ((loadEnd d v s).regs._Z[j]).extractLsb' 0 128 =
      if d = j then v.zeroExtend 128 else (s.regs._Z[j]).extractLsb' 0 128 := by
  unfold loadEnd sampleEnd
  split <;> exact write_lanes d v s j

theorem events_load {n : Nat} (d : Fin 32) (v : BitVec n) (s : State) :
    (loadEnd d v s).events = s.events := by
  unfold loadEnd sampleEnd
  split <;> exact events_write d v s

end IsaWitness.Release.TwoRun.Simd
