/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCntdRelease
public import IsaWitness.Chip.GB10.SveProgTerminal
public import IsaWitness.Std.Cycle.RegistryV2.Ready
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarRegisterOffsetBtt
import all IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SimdShiftRetry
import all IsaWitness.Chip.GB10.FpEntryLiveness
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.Kit.ReadyBtiStep

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.SveAccess IsaWitness.Std.Regime
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

/-- Lift a terminal continuation across SVE access, BTI, and the decoder's SEE update. -/
theorem gb10_v2_sve_release {real : Type} [SailReal real]
    {model : String} {k : RegistryV2.Key model} {d : RegistryV2.Descriptor k}
    (word : BitVec 32) (x : Prog) (s : State) (r : RegistryV2.Ready d s)
    (off : Debug.Off s) (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (dispatch : let t := {s with regs := Register.SEE.set d.seeIndex s.regs}
      (__DecodeA64 (real := real) s.regs._PC.toNat word : SailM Unit) s =
        (EodCases.eodW (featureAt t.regs .FEAT_BTI) (checkSVE x)).run t)
    (normal : ∀ u, CntdTerminal x.run u) :
    CntdTerminal (__DecodeExecute (real := real) .__A64 word) s := by
  let t := {s with regs := Register.SEE.set d.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := by
    refine ⟨r.el0,r.aarch64,r.aa64el0,r.noAArch32Above,?_⟩
    have impl := r.implementationParameters
    unfold ImplementationParametersWellFormed at impl ⊢
    exact impl
  have user : Debug.UserCtx t :=
    ⟨r.el0,r.aarch64,r.noAArch32Above,r.securityEncoding,r.aa64el0,r.census.pmuCounters⟩
  have quiet : CatchQuiet t := catchQuiet_of_off s s off ⟨rfl,rfl,rfl,rfl⟩
  have haltedS := haltedAt_of_off off
  have halted : haltedAt t.regs = false := haltedS
  have latch : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have taken : TakenBtiEdge t := by
    apply (takenBtiEdge_iff t).2
    intro _ _
    obtain ⟨u,h⟩ := gb10_branchTargetException_taken (pcBits t) t user halted quiet latch matched
    exact ⟨_,u,h,rfl⟩
  have term := sve_prog_terminal x t cfg user halted quiet latch matched normal
  have checked := eodProgram_noME _ (checkSVE x) t rfl taken (fun _ => term.1)
  have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat word : SailM Unit) s) :=
    dispatch.symm ▸ checked.2
  have route := (decodeExecute_eq_of_noSee word s off clean).trans dispatch
  refine ⟨outcomes_of_eq route checked, ?_⟩
  intro valid
  rw [route]
  exact (eodProgram_keepsBtt _ (checkSVE x) t rfl taken ⟨r.el0,valid⟩ r.aarch64
    (fun _ => ⟨term.2,term.1.2⟩)).1 valid

end IsaWitness.Chip.GB10
end
