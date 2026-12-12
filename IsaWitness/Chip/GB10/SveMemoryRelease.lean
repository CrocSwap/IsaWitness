/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMemoryTerminal
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
public import IsaWitness.Std.Kit.Memory.Defs.MemStep
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Base.Readiness
public import IsaWitness.Chip.GB10.SveV2DecodeOutcome
public import IsaWitness.Std.Base.Decode.Binding.Defs
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Kit.ReadyBtiStep

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
set_option autoImplicit false
set_option maxRecDepth 14000

open IsaWitness.Std.Forms.Sve IsaWitness.Std.SimdLength IsaWitness.Std.SveAccess

/-- The finish obligation is restricted to the selected length and the
post-SEE register file. An invalid encoding never reaches the finish. -/
theorem gb10_sve_memory_release {real : Type} [SailReal real]
    {model : String} {key : RegistryV2.Key model} (d : RegistryV2.Descriptor key)
    (word : BitVec 32) (s : State) (ready : RegistryV2.Ready d s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {decoder : SailM Unit} {k : Nat → Prog} {invalid : Bool}
    (binding : IsaWitness.Std.Decode.Binding word d.seeIndex decoder)
    (decode : ∀ t : State, ∀ bti, MemStep.MemReady t →
      featureAt t.regs .FEAT_BTI = bti → decoder t =
        (withVL fun vl => gate bti (EodCases.eodW bti
          (if invalid then undefinedBody else checkSVE (k vl)))).run t)
    (normal : invalid = false → ∀ t : State, t.regs = Register.SEE.set d.seeIndex s.regs →
      CycleExecReady t → ∃ u, (k (lengthAt s.regs).toNat).run t = .ok () u ∧ CycleExecReady u) :
    CntdTerminal (__DecodeExecute (real := real) .__A64 word) s := by
  let t := {s with regs := Register.SEE.set d.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := v2_see_config ready _
  have phaseT : CycleExecReady t := cycleExecReady_see s d.seeIndex phase
  have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have dispatch := binding.dispatch real s.regs._PC.toNat s (decide_eq_true ready.seeLt)
  have mem : MemStep.MemReady t :=
    ⟨cfg.el0,cfg.aarch64,cfg.noAArch32Above,cfg.aa64el0,ready.securityEncoding,
      cfg.implementationParameters⟩
  have term := sve_memory_terminal k invalid t cfg phaseT enc matched normal
  have step := ((cycleExecReady_iff s).1 phase).1
  have eq := dispatch.trans (decode t _ mem rfl)
  have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat word : SailM Unit) s) := by
    rw [eq]
    exact term.1.2
  have route := (decodeExecute_eq_of_noSee word s step.off clean).trans eq
  refine ⟨outcomes_of_eq route term.1, ?_⟩
  intro _
  rw [route]
  exact term.2 step.btt

end IsaWitness.Chip.GB10
end
