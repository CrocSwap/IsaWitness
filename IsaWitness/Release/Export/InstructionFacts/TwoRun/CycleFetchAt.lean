/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleFetchAt
public import IsaWitness.ModelIface.Step.Export.UserMappedPage
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Entry
import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFrame
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.Release.Export.SveV1.Step

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
set_option autoImplicit false
set_option maxRecDepth 20000

namespace SPairAt
export _root_.IsaWitness.Release.TwoRun.SPairAt (of_assoc)
end SPairAt

theorem assocInput : ∃ (er : Event → Event) (α β γ δ : Type) (Se S' : SLab)
    (W : γ → δ → Prop) (m : SailM α) (f : α → SailM β) (g : β → SailM γ)
    (m' : SailM α) (f' : α → SailM β) (g' : β → SailM δ) (s s' : State),
    SPairAt er Se S' W ((m >>= f) >>= g) ((m' >>= f') >>= g') s s' := by
  let L : SLab := ⟨⟨[.field ._PC], fun _ => True, fun _ => True⟩, fun t => t = start⟩
  refine ⟨id, Unit, Unit, Unit, Unit, L, L, Eq, pure (), pure, pure, pure (), pure, pure,
    start, start, rfl, ⟨[], [], by simp, by simp, rfl⟩,
    ⟨?_, rfl, rfl, fun _ _ => rfl, trivial, trivial⟩, rfl, rfl⟩
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  rfl

open ArmFull.Functions IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.Release.Instruction.Atomic.Synthetic (st user)
attribute [local instance] SveV1.stepSupplier
export _root_.IsaWitness.Release.TwoRun (fetchAt_spair)

theorem fetchAddress : ∃ er : Event → Event, Arch.S3Fetch.Facts ∧
    ∃ (S Se S1 S2 : SLab) (P : __InstrEnc × BitVec 32 → Prop),
    (∀ s, S.sinv s → s.regs.PSTATE.nRW = 0#1) ∧
    SPairM er S Se S1 Eq userFetchAddr userFetchAddr ∧
    SFetchPairAt er S1 Se S2 (fun _ => True) ∧
    (∀ u t f, S1.sinv u →
      (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) u = .ok f t → P f) := by
  haveI : Arch.S3Fetch.Facts := prefixInput.1
  let u := {st with regs := fetchAddrSet st.regs}
  let L : Lab := ⟨[.field ._PC], fun _ => True, fun _ => True⟩
  let T : SLab := ⟨L, fun _ => True⟩
  have low (s : State) : Low L s s := by
    refine ⟨?_, rfl, rfl, fun _ _ => rfl, trivial, trivial⟩
    intro l hl
    obtain rfl := List.mem_singleton.mp hl
    rfl
  have obs (t : State) : SameObs id u t u t := by
    have h : u.events.toList = [] := rfl
    exact ⟨t.events.toList, t.events.toList, by rw [h]; rfl, by rw [h]; rfl, rfl⟩
  refine ⟨id, inferInstance, ⟨L, fun s => s = st⟩, T, ⟨L, fun s => s = u⟩, T,
    fun _ => True, fun _ h => h ▸ user.aarch64, ?_, ?_, fun _ _ _ _ _ => trivial⟩
  · rintro s s' ⟨_, hs, hs'⟩
    change s = st at hs
    change s' = st at hs'
    subst s s'
    unfold SPairAt
    rw [userFetchAddr_run' st user.aarch64]
    exact ⟨rfl, ⟨[], [], by simp, by simp, rfl⟩, low u, rfl, rfl⟩
  · rintro s s' ⟨_, hs, hs'⟩
    change s = u at hs
    change s' = u at hs'
    subst s s'
    unfold SPairAt
    cases (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) u with
    | ok a t => exact ⟨⟨rfl, trivial⟩, obs t, low t, trivial, trivial⟩
    | error e t => exact ⟨rfl, obs t, low t, trivial, trivial⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun
