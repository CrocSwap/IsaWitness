/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Proof.SveV1.M.Prefix
public import IsaWitness.ModelIface.Step.Interface.S3Prefix
import IsaWitness.ModelIface.Step.Cycle.Internal.UserObserved

public section
open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.UserView Exception.SvcDecode
open IsaWitness.ModelIface.Arch.S3Fetch
set_option autoImplicit false

variable {s m f x : State} {c : Translate.Cfg} {acc : AccessDescriptor}
  {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
  [IsaWitness.ModelIface.Step.StepFacts]

theorem reachObserved (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w) :
    cycleA64Word s = some w :=
  IsaWitness.ModelIface.Step.Cycle.Internal.UserObserved.word_of_reach
    H.ready.aarch64 H.hnoReset H.ready.cfg.debugOff H.ready.cfg.cycleReady.edesrZero reach

variable [fa : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts]
  [ec : IsaWitness.ModelIface.Step.S3ExecChain.Facts]

theorem fetchSuccess (H : FetchHyp s c acc) (rf : ReachFetch s m drawn)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w) :
    ∃ f x, ReachExec s f x drawn w := by
  have init : Translate.InScope s s.regs._PC acc c := by cases H.tr <;> assumption
  have sc : FetchScopeF s := ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, aligned,
    H.ready.cfg.debugOff.mdscr.1, acc, c, H.hacc, init⟩
  have same := prefixFrame H.exec.1 rf
  have sc' := fa.fetchScopeF_of_same same
    (fa.fetchScopeF_ss _ true (fa.fetchScopeF_it _ false (fa.fetchScopeF_pipe s sc)))
  have pc : m.regs._PC = s.regs._PC := by rw [same.1]; rfl
  obtain ⟨entry, mem, _, regs⟩ := ec.reachFetch_step H.exec rf
  have scope : FetchScope m :=
    ⟨⟨sc'.1, sc'.2.1, sc'.2.2.1, sc'.2.2.2.1, by rw [regs]; exact H.noStep⟩,
      sc'.2.2.2.2.1, sc'.2.2.2.2.2⟩
  let v := _update_EDSCR_Type_PipeAdv (Exception.edscrB s.regs) 1#1
  have word : fetchWord? m m.regs._PC = some w := by
    rw [pc, fa.fetchWord_pref s m v _ same.1 mem]
    exact view
  obtain ⟨f, fetch⟩ := fa.s4_fetchInstr_mapped m sc' w word
  have ready := (ec.fetch_mapped_regs_step entry scope word fetch).2
  obtain ⟨x, mid, _⟩ := ec.userMid_step f .__A64 w ready
  rw [pc] at fetch
  exact ⟨f, x, m, rf, fetch, mid⟩

theorem observedOfPoll [hp : IsaWitness.ModelIface.Step.S3Prefix.Facts]
    (H : FetchHyp s c acc) {req : InterruptReq} {s0 s1 : State}
    (draw : cycleDraws s = .ok req s0) (poll : TakePendingInterrupts req s0 = .ok false s1)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w) :
    cycleA64Word s = some w := by
  obtain ⟨u, d, v, y, reset, pre, addr⟩ := hp.partPrefix_step s H.exec.1 req s0 s1 draw poll
  have rf : ReachFetch s y d := ⟨req, s0, s1, u, v, draw, poll, reset, pre, addr⟩
  obtain ⟨_, _, reach⟩ := fetchSuccess H rf aligned view
  exact reachObserved H reach
open Translate in
theorem fetchMapped (H : FetchHyp s c acc) (rf : ReachFetch s m drawn)
    (aligned : s.regs._PC.toNat % 4 = 0) {alt : Translate.Alt}
    (ha : alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts)
    {pa a g p} (ok : alt.outcome = .ok pa a g p) :
    ∃ f x, ReachExec s f x drawn (Cycle.readWordLE (applyUpdate c.ee s.mem alt.update) pa) := by
  apply fetchSuccess H rf aligned
  cases H.tr with
  | fault k l _ _ hf => rw [hf alt ha] at ok; cases ok
  | mapped scope _ allOk =>
    obtain ⟨_, _, _, _, mapped, mmio, _, back⟩ := allOk alt ha
    rw [ok] at mapped
    cases mapped
    refine fa.fetchWord_readWordLE s _ c pa alt.update scope.cfg aligned ?_ mmio back
    rw [← fa.ifetchAcc_access H.hacc]
    have len := fa.singleAlt c (memOf s) (accessOf acc true) s.regs._PC H.noResidual
    obtain ⟨only, eq⟩ := List.length_eq_one_iff.mp len
    rw [eq] at ha
    obtain rfl := List.mem_singleton.mp ha
    unfold okResult
    rw [eq]
    rcases alt with ⟨o, u⟩
    simp only at ok
    subst o
    rfl


end IsaWitness.Std.SveV1
