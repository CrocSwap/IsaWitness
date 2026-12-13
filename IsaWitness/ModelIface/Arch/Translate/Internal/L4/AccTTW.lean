module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Run

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.Regime

namespace IsaWitness.Std.Translate.Proof

set_option autoImplicit false

private theorem ttwMpam_eq_gpr : GenMPAMcurEL .AccessType_TTW = GenMPAMcurEL .AccessType_GPR := rfl

private theorem frame_bump (site : Nat) (s : State) : Frame s (bumpState site s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem frame_skip (sites : List Nat) (s : State) : Frame s (skipState sites s) := by
  induction sites generalizing s with
  | nil => exact Frame.refl s
  | cons site sites ih => exact (frame_bump site s).trans (ih (bumpState site s))

/-- Descriptor creation in AArch64 EL0 preserves the walk's register and memory
frame. The TTW and GPR accesses take the same MPAM path in the Sail model. -/
theorem accTTW_el0_frame {s0 : State} (el : s0.regs.PSTATE.EL = EL0)
    (width : s0.regs.PSTATE.nRW = 0#1)
    (hasEL0 : featureAt s0.regs .FEAT_AA64EL0 = true)
    (above : noAArch32Above s0.regs) (security : SecurityEncodingValid s0.regs)
    (toplevel : Bool) (vr : VARange) (acc : AccessDescriptor) :
    RegsFrameOk (CreateAccDescS1TTW toplevel vr acc) s0 := by
  intro s hs
  have hel : s.regs.PSTATE.EL = EL0 := hs ▸ el
  have hwidth : s.regs.PSTATE.nRW = 0#1 := hs ▸ width
  have h64 : featureAt s.regs .FEAT_AA64EL0 = true := hs ▸ hasEL0
  have h32 : noAArch32Above s.regs := hs ▸ above
  have hsec : SecurityEncodingValid s.regs := hs ▸ security
  let s1 := bumpState 769 s
  let s2 := skipState (security0Sites s.regs) s1
  have reg2 : s2.regs = s.regs := by simp [s2, s1, skipState_regs, bump_regs]
  change Runs (CreateAccDescS1TTW toplevel vr acc) s (fun _ => Frame s)
  unfold CreateAccDescS1TTW NewAccDesc
  apply Runs.bind
  apply Runs.bind
  refine ⟨adDraw s, s1, (bind_okS (occLabel_run 769 s)).trans (adDraw_eq s), ?_⟩
  apply Runs.bind
  refine ⟨s.regs.PSTATE, s1, rfl, ?_⟩
  apply Runs.bind
  refine ⟨s.regs.PSTATE, s1, rfl, ?_⟩
  apply Runs.bind
  refine ⟨security0 s.regs, s2, securityStateAtEL_run' _ hel s1 h32 hsec, ?_⟩
  rw [ttwMpam_eq_gpr]
  apply Runs.bind
  refine ⟨mpamGPR0 s.regs, _, genMpamCur_run s.regs s2 reg2 hel h32 h64 hsec hwidth, ?_⟩
  apply Runs.pure
  apply Runs.pure
  exact ((frame_bump 769 s).trans (frame_skip _ s1)).trans (frame_skip _ s2)


end IsaWitness.Std.Translate.Proof
