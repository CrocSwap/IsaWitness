/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.UserSystem
public import IsaWitness.Release.SvcOnly.DirectAll

@[expose] public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.InstructionFacts IsaWitness.Release.Export.Faults
open IsaWitness.Cycle.Proof.User.Effects

namespace IsaWitness.Release.Export.SvcOnly
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

private theorem systemAtCall {W : Footprint} {x : State}
    (gap : GapCtx fullInventory W x) (cfg : CfgScope x) (dis : W.Pairwise Exception.Disj)
    (ic : ∀ u, ExecInvW W x u → CycleInterruptEntryConfig u.regs)
    {α : Type} (u : State) (a : Call α) (hs : EsbRunR W x u a) :
    systemArg W x u a := by
  intro hk hi hq
  cases a with
  | sys op => exact systemOps gap cfg op hi hq
  | userSys op => exact userSystem gap cfg dis (ic u hi) op hk hi hq hs
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind, systems] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind, systems] at hk
  | _ => simp [Call.kind, systems] at hk

private theorem liftSystems {W : Footprint} {x : State}
    (atCall : ∀ {α : Type} (u : State) (a : Call α), EsbRunR W x u a → systemArg W x u a)
    {ks : List CallKind} {p : Prog} (calls : p.Calls ks) :
    ∀ G, p.CallArgs (EsbRunR W x) G → p.CallArgs (systemArg W x) G := by
  induction calls with
  | done | raise => intro _ _; trivial
  | setRegs _ ih | bump _ ih | skip _ ih => intro _ h; exact ih _ h
  | peek _ ih | choose _ ih => intro _ h v; exact ih v _ (h v)
  | test _ _ ht he => intro _ h; exact ⟨ht _ h.1, he _ h.2⟩
  | call _ _ ih =>
    intro _ h
    exact ⟨fun u hu => atCall u _ (h.1 u hu), fun v => ih v _ (h.2 v)⟩

theorem systemArgs (real : Type) [SailReal real] [SailReal.Laws real] :
    AllArgs real systemArg := by
  intro inv s c acc sF x sExec drawn w d cs H cfg _ _ _ reach form
  have facts := s3V2Facts_of_remaining fullInstance rfl
  have leaves := s3V2Leaves_of_remaining
  have cen := facts.census_enc_v2 inv s c acc H _ _ d.inInv
  have gap := (formGapCtx H reach form).1
  have cfgX := SysErrorCalls.cfgAtReach H reach cfg
  have hFIX := (facts.reachExec_execInv H reach).2.2.2
  have hf : ∀ f, featureAt x.regs f = featureAt s.regs f := by
    intro f; simp only [featureAt, hFIX]
  have ic : ∀ u, ExecInvW (censusWritesFp d.witness) x u → CycleInterruptEntryConfig u.regs :=
    fun _ hi => ⟨hi.1.1.2.1.1.1,
      ((leaves.execInvW_featureAt_eq hi _).trans (hf _)).trans H.intCfg.2.1,
      hi.1.1.2.1.1.2.1,
      ((leaves.execInvW_featureAt_eq hi _).trans (hf _)).trans H.intCfg.2.2.2⟩
  exact liftSystems (fun u a => systemAtCall gap cfgX cen.1.2.2.2.1 ic u a)
    (d.witness.effects.calls_ok cs form.1 real d.fields) _ (facts.esbRunR_callArgs H reach form)

theorem every (real : Type) [SailReal real] [SailReal.Laws real] : Every real :=
  every_of_systems real (systemArgs real)

end IsaWitness.Release.Export.SvcOnly
