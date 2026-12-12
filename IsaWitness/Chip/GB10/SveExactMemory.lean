/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveExactPath
public import IsaWitness.Chip.GB10.SveMemoryTerminal
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
public import IsaWitness.Chip.GB10.SveMemoryOutcome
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
theorem gb10_sve_exact_memory {real : Type} [SailReal real]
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
      t.mem = s.mem → t.events = s.events → t.tags = s.tags → CycleExecReady t →
      DecoderOutcome (k (lengthAt s.regs).toNat).run t ∧ CntdTerminal (k (lengthAt s.regs).toNat).run t) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 word) s ∧
      CntdTerminal (__DecodeExecute (real := real) .__A64 word) s := by
  let t := {s with regs := Register.SEE.set d.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := v2_see_config ready _
  have phaseT : CycleExecReady t := cycleExecReady_see s d.seeIndex phase
  have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have dispatch := binding.dispatch real s.regs._PC.toNat s (decide_eq_true ready.seeLt)
  have mem : MemStep.MemReady t :=
    ⟨cfg.el0,cfg.aarch64,cfg.noAArch32Above,cfg.aa64el0,ready.securityEncoding,
      cfg.implementationParameters⟩
  let bti := featureAt t.regs .FEAT_BTI
  let body := fun (f : Nat → Prog) => withVL fun vl => gate bti (EodCases.eodW bti
    (if invalid then undefinedBody else checkSVE (f vl)))
  have both : DecoderOutcome (body k).run t ∧ CntdTerminal (body k).run t := by
    rcases sve_exact_path k invalid bti t matched with eq | ⟨valid,u,regs,memEq,events,tags,eq⟩
    · have out := gb10_sve_memory_outcome (fun _ => .done) invalid bti t cfg phaseT enc matched
        (fun _ z _ h => cycleDecodeOutcome_of_ok (t := z) rfl h)
      have term := sve_memory_terminal (fun _ => .done) invalid t cfg phaseT enc matched
        (fun _ z _ h => ⟨z,rfl,h⟩)
      exact ⟨decoderOutcome_of_eq eq out,CntdTerminal.transfer rfl eq term⟩
    · obtain ⟨out,term⟩ := normal valid u regs memEq events tags (Decode.cycleExecReady_sameRegs regs phaseT)
      exact ⟨decoderOutcome_of_eq eq out,CntdTerminal.transfer regs eq term⟩
  have eq := dispatch.trans (decode t bti mem rfl)
  have step := ((cycleExecReady_iff s).1 phase).1
  have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat word : SailM Unit) s) := by
    rw [eq]
    exact both.2.1.2
  have route := (decodeExecute_eq_of_noSee word s step.off clean).trans eq
  refine ⟨decoderOutcome_of_eq route both.1,outcomes_of_eq route both.2.1,?_⟩
  intro _
  rw [route]
  exact both.2.2 step.btt

end IsaWitness.Chip.GB10
end
