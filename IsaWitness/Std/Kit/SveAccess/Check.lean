/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.SveAccess.Check.Defs
import all IsaWitness.Std.Kit.SveAccess.Check.Defs
public import IsaWitness.Std.Kit.SveAccess.Control
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.AlwaysErr
import all IsaWitness.Std.Model.Regime

public section
namespace IsaWitness.Std.SveAccess
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess Regime
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2400000

private theorem ae_enterTrap (kind : Exception) (code : BitVec 25) (target : BitVec 2) :
    AlwaysErr (enterTrap kind code target).run := by
  have terminal : AlwaysErr (do
      let record ← ExceptionSyndrome kind
      let pc ← ThisInstrAddr 64
      AArch64_TakeException target {record with syndrome := code} pc 0 : SailM Unit) := by
    ae_auto [ae_take]
  constructor
  intro s
  rw [enterTrap_run]
  exact terminal.err s

private theorem faultPreserves {p : Prog} (fault : AlwaysErr p.run) : PreservesRegs p := by
  intro s t success
  obtain ⟨e, bad, err⟩ := fault.err s
  rw [err] at success
  cases success

private theorem modePreserves (stream : Bool) : PreservesRegs (checkVectorMode stream .done) := by
  apply vectorMode_closed (P := PreservesRegs)
  · constructor
    · intro check yes no hy hn s t ran
      rw [Prog.run_test] at ran
      split at ran
      · exact hy s t ran
      · exact hn s t ran
    · exact fun h => bump_preserves _ h
  · intro kind code target
    exact faultPreserves (ae_enterTrap kind code target)
  · exact fpTrap_preserves
  · exact raise_preserves _
  · exact done_preserves

private theorem bindOk {α β : Type} {m : SailM α} {s t : State} {value : α}
    (later : α → SailM β) (checked : m s = .ok value t) :
    (m >>= later) s = later value t := by
  simp only [bind, EStateM.bind, checked]

private theorem bindError {α β : Type} {m : SailM α} {s t : State}
    {reason : Sail.Error exception} (later : α → SailM β) (checked : m s = .error reason t) :
    (m >>= later) s = .error reason t := by
  simp only [bind, EStateM.bind, checked]

private theorem streamingGate_eq : CheckStreamingSVEEnabled () =
    (CheckSMEEnabled () >>= fun _ => streamingGate (SMEAccessTrap .SMEExceptionType_NotStreaming)) := rfl

private theorem streamingGate_run (trap : BitVec 2 → SailM Unit) (t : State)
    (stopped : t.regs.PSTATE.SM = 0#1) (cfg : ReadyBtiStep.ExecutionConfig t.regs) :
    streamingGate trap t = trap EL0 t := by
  have sm : (Register.PSTATE.get t.regs).SM = 0#1 := stopped
  have el : (Register.PSTATE.get t.regs).EL = EL0 := cfg.el0
  simp only [streamingGate, bind, EStateM.bind, PreSail.readReg_apply, sm, BitVec.reduceBEq, ite_true, el]

private theorem bindAssoc {α β γ : Type} (m : SailM α) (f : α → SailM β) (g : β → SailM γ) :
    (m >>= f) >>= g = (m >>= fun v => f v >>= g) := by
  funext s
  change EStateM.bind (EStateM.bind m f) g s = EStateM.bind m (fun v => EStateM.bind (f v) g) s
  simp only [EStateM.bind]
  cases m s <;> rfl

private theorem streamingOnly_bind (check : SailM Unit) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (stopped : s.regs.PSTATE.SM = 0#1)
    (next : Prog) (preserves : ∀ t, check s = .ok () t → t.regs = s.regs) :
    ((check >>= fun _ => streamingGate (SMEAccessTrap .SMEExceptionType_NotStreaming)) >>= fun _ => next.run) s =
      (check >>= fun _ => (smeTrap 2#25 EL0).run) s := by
  rw [bindAssoc]
  cases h : check s with
  | error e t => rw [bindError _ h, bindError _ h]
  | ok value t =>
    cases value
    rw [bindOk _ h, bindOk _ h]
    have same := preserves t h
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs := same.symm ▸ cfg
    have stopT : t.regs.PSTATE.SM = 0#1 := same.symm ▸ stopped
    have trapEq : SMEAccessTrap .SMEExceptionType_NotStreaming EL0 t = (smeTrap 2#25 EL0).run t :=
      smeTrap_run .SMEExceptionType_NotStreaming EL0 t cfgT
    obtain ⟨e, final, taken⟩ := (ae_smeAccessTrap .SMEExceptionType_NotStreaming EL0).err t
    have actual := (streamingGate_run _ t stopT cfgT).trans taken
    exact (bindError _ actual).trans (taken.symm.trans trapEq)

private theorem checkStreamingOnly (streamingEq : StreamingAccessEq) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (stopped : s.regs.PSTATE.SM = 0#1)
    (next : Prog) :
    (CheckStreamingSVEEnabled () >>= fun _ => next.run) s =
      (checkVectorMode true (smeTrap 2#25 EL0)).run s := by
  rw [streamingGate_eq, streamingOnly_bind _ s cfg stopped next]
  · exact streamingEq _ s cfg
  · intro t h
    have identity := streamingEq .done s cfg
    have checked : (checkVectorMode true .done).run s = .ok () t :=
      identity.symm.trans ((bindOk _ h).trans (Prog.run_done t))
    exact modePreserves true s t checked

theorem checkSVE_run_of_modes (originalEq : OriginalAccessEq) (streamingEq : StreamingAccessEq)
    (next : Prog) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (available : (featureAt s.regs .FEAT_SVE || featureAt s.regs .FEAT_SME) = true) :
    (CheckSVEEnabled () >>= fun _ => next.run) s = (checkSVE next).run s := by
  cases hs : featureAt s.regs .FEAT_SME <;> cases hv : featureAt s.regs .FEAT_SVE <;>
    rcases bit1_cases s.regs.PSTATE.SM with sm | sm <;>
    simp [hs, hv] at available <;>
    simp [CheckSVEEnabled, checkSVE, streaming, testRegs, Prog.run_test, hs, hv, sm,
      HaveSME, HaveSVE, feature_run, bind, EStateM.bind, PreSail.readReg_apply, pure_apply]
  all_goals
    first
    | exact originalEq next s cfg hv
    | exact streamingEq next s cfg
    | exact checkStreamingOnly streamingEq s cfg sm next

end IsaWitness.Std.SveAccess
end
