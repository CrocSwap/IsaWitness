/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6SveByteFrame
public import IsaWitness.Release.Export.SveV1.V.ByteSites
public import IsaWitness.Release.Export.SveV1.V.Fault
public import IsaWitness.Release.Export.SveV1.V.Events
public import IsaWitness.Release.Export.L6SveByteNormal
public import IsaWitness.Release.Export.L6SveAccess
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
public import IsaWitness.Release.Export.L6SveGateFrame
public import IsaWitness.Release.Export.L6SveBaseLog
public import IsaWitness.Release.Export.SveV1.V.Fetch
public import IsaWitness.Release.Export.SveV1.P.Decode
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3Undef

public section
open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.SimdLength IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.ModelIface.Step.SveV1
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

theorem byteErrorMemory {real : Type} [SailReal real] {key : DeltaKey}
    (p : Program key) (step : Step p) (body : Bool → p.Fields → Prog)
    (casesEq : p.cases = IsaWitness.Forms.Impl.EodCases.cases body key.desc.see [])
    (fields : p.Fields) (x : State) (ready : Ready key x) (matched : MatchesChipFull gb10 x.regs)
    (inv : ExecInvW [] x x) (k : Nat → Prog)
    (form : ∀ b, body b fields = withVL fun vl => gate b (EodCases.eodW b (checkSVE (k vl))))
    (finish : ∀ u : State, u.regs = Register.SEE.set key.desc.see x.regs → u.mem = x.mem →
      ∀ e t, (k (lengthAt x.regs).toNat).run u = .error (.User e) t →
        e = .Error_ExceptionTaken () ∧ ∃ va a, SveAbortTrace va a u.regs t)
    {e : exception} {z : State}
    (bad : (__DecodeExecute (real := real) .__A64 (p.encode fields) : SailM Unit) x =
      .error (.User e) z) :
    z.mem = x.mem ∨ e = .Error_ExceptionTaken () ∧
      ∃ va a, SveAbortTrace va a (Register.SEE.set key.desc.see x.regs) z := by
  let s : State := {x with regs := Register.SEE.set key.desc.see x.regs}
  have seen : CycleExecReady s :=
    IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready key.desc.see inv.1.1.1
  have run := (byteGateDispatchAt (real := real) p step body casesEq fields x ready matched
    inv false k form (fun _ u hr hm ex t err => (finish u hr hm ex t err).1)).1
  by_cases h : ∃ u, GateFrame s u ∧ (k (lengthAt x.regs).toNat).run u = .error (.User e) z
  · obtain ⟨u, frame, err⟩ := h
    obtain ⟨eq, trace⟩ := finish u frame.1 frame.2.1 e z err
    rw [frame.1] at trace
    exact .inr ⟨eq, trace⟩
  · exact .inl (lengthGateErrorSafe (featureAt x.regs .FEAT_BTI) k
      (fun u frame err => h ⟨u, frame, err⟩) seen matched (run.symm.trans bad)).2.1

theorem siteErrorMemory {real : Type} [SailReal real] {base : Nat} {s f x z : State}
    {w : BitVec 32} {key : DeltaKey} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {e : exception}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (site : (s.regs._PC.toNat - base, w, key) ∈ Libc.sites)
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .error (.User e) z) :
    z.mem = x.mem ∨ e = .Error_ExceptionTaken () ∧
      ∃ va a, SveAbortTrace va a (Register.SEE.set key.desc.see x.regs) z := by
  obtain ⟨phase, ram, mem, inv⟩ := sveFetchFrame H reach (by cases H.tr <;> assumption)
  obtain ⟨mt, enc⟩ := reachedMatch H matched reach
  have ready := (reachedReady H reach).1
  have hit := maskOfSelection (Libc.selectedAt site)
  by_cases reg : RegisterKey key
  · have log := registerFrameLog (real := real) reg hit (ready _) phase enc mt
    rw [bad] at log
    exact .inl log.2.1
  rcases Libc.siteCases site with ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, a, rfl, baseReg⟩ | ⟨rfl, a, rfl, baseReg, width⟩
  · exact (reg trivial).elim
  · exact (reg trivial).elim
  · refine byteErrorMemory _ ld1bBiStep IsaWitness.Forms.Impl.Forms.Sve.Ld1bBi.body
      rfl a x (ready _) mt inv (Ld1bBi.finish a) (fun _ => rfl) ?_ bad
    intro u hr hm ex t err
    rcases loadSite a (lengthAt x.regs).toNat baseReg ram mem inv hr hm with
      ⟨_, _, run, _⟩ | ⟨_, run, fault⟩
    · cases err.symm.trans run
    · cases err.symm.trans run
      exact ⟨rfl, byteFaultEntry (.inl ⟨a, fault⟩)⟩
  · refine byteErrorMemory _ st1bBiStep IsaWitness.Forms.Impl.Forms.Sve.St1bBi.body
      rfl a x (ready _) mt inv (St1bBi.finish a) (fun _ => rfl) ?_ bad
    intro u hr hm ex t err
    rcases storeSite a (lengthAt x.regs).toNat baseReg width ram mem inv hr hm with
      ⟨_, run, _⟩ | ⟨_, run, fault⟩
    · cases err.symm.trans run
    · cases err.symm.trans run
      exact ⟨rfl, byteFaultEntry (.inr ⟨a, fault⟩)⟩

end IsaWitness.Std.SveV1
