/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleFetchPair
public import IsaWitness.ModelIface.Step.Export.UserMappedPage

public import IsaWitness.Release.Export.InstructionFacts.TwoRun.FetchLabel
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.FetchReadySame
import IsaWitness.Release.TwoRun.CoreFrame

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open ArmFull IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config start)
set_option autoImplicit false

export _root_.IsaWitness.Release.TwoRun
  (agree_fetchInstrRegs)

theorem agreePc : ∃ (pub : List Loc) (r t : Regs), Agree pub r t := by
  refine ⟨[.field ._PC], start.regs, start.regs, ?_⟩
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  rfl

open IsaWitness.Std.TwoRun IsaWitness.Std.Leak IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.Release.Instruction.Atomic.Synthetic (st byte mem)
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

export _root_.IsaWitness.Release.TwoRun
  (sFetchPairAt_cyclePubE_ok sFetchPairAt_cyclePubE_ok_weak)

private theorem regsNone : fetchInstrRegs st.regs none = st.regs := by
  have h : Register.BTypeCompatible.set false st.regs = st.regs := rfl
  change Register.__InstructionStep.set false
    (Register.BTypeCompatible.set false st.regs) = st.regs
  rw [h]
  exact LocAlg.copy_self (.bBool .__InstructionStep) st.regs

private theorem regsLeaf : fetchInstrRegs st.regs (some false) = st.regs := by
  change Register.InGuardedPage.set false (fetchInstrRegs st.regs none) = st.regs
  rw [regsNone]
  exact LocAlg.copy_self (.bBool .InGuardedPage) st.regs

private theorem fetchMapped (s : State) (h : mappedLabel.sinv s) :
    FetchReady mappedLabel.lab.pubMem s :=
  FetchReadySame.fetchReady_same_regs_mem pairedReady h.1 h.2

private theorem sameUser (s t : State) (h : SLow mappedLabel s t) :
    UserContentRegsEq s.regs t.regs := by
  rw [h.2.1.1, h.2.2.1]
  exact userContentRegsEq_refl _

private theorem sameWalkRegs (s t : State) (h : SLow mappedLabel s t) :
    WalkCongr.WalkRegsEq s.regs t.regs := by
  rw [h.2.1.1, h.2.2.1]
  exact WalkCongr.walkRegsEq_refl _

private theorem noUpdate (p : Nat) (u : Option LeafUpdate)
    (h : okResult (translate config byte fetchAccess 0#64) = some (p, u)) : u = none := by
  have hx : ((okResult (translate config byte fetchAccess 0#64)).map
      (fun a => a.2.isNone)) = some true := by decide +kernel
  rw [h] at hx
  cases u <;> first | rfl | cases hx

private theorem keepFetch : ∀ s t (c : Cfg) pa upd, mappedLabel.sinv s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → mappedLabel.sinv t := by
  intro s t c pa upd h hc hok hr hm _
  have he : cfgAt {s with regs := fetchInstrRegs s.regs none} s.regs._PC =
      cfgAt st s.regs._PC := cfgAt_sameRegs (h := by
        change fetchInstrRegs s.regs none = st.regs
        rw [h.1, regsNone]) _
  have hp : s.regs._PC = 0#64 := by rw [h.1]; rfl
  rw [he, hp] at hc
  have hcfg : config = c := Option.some.inj hc
  subst c
  have hmem : memOf s = byte := by
    rw [← mem]
    unfold memOf
    rw [h.2]
  rw [hp, hmem] at hok hr
  have hg : fetchInstrGp (translate config byte fetchAccess 0#64) = some false := by
    decide +kernel
  rw [hg, h.1, regsLeaf] at hr
  rw [noUpdate _ _ hok, h.2] at hm
  exact ⟨hr, hm⟩

theorem labelOccupied : SLow mappedLabel st st :=
  ⟨⟨fun l _ => LocAlg.copy_self l _, rfl, rfl, fun _ _ => rfl, trivial, trivial⟩,
    ⟨rfl, rfl⟩, rfl, rfl⟩

theorem fetchStrong : ∃ S : SLab, S.lab.pub = cyclePubE ∧
    (∀ s₁ s₂, SLow S s₁ s₂ → UserContentRegsEq s₁.regs s₂.regs) ∧
    (∀ s, S.sinv s → FetchReady S.lab.pubMem s) ∧
    (∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp)) ∧
    (∀ s t (c : Cfg) pa upd, S.sinv s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t) :=
  ⟨mappedLabel, rfl, sameUser, fetchMapped, fun _ _ _ => trivial, keepFetch⟩

theorem fetchWeak : ∃ S : SLab, S.lab.pub = cyclePubE ∧
    (∀ s₁ s₂, SLow S s₁ s₂ → WalkCongr.WalkRegsEq s₁.regs s₂.regs) ∧
    (∀ s, S.sinv s → FetchReady S.lab.pubMem s) ∧
    (∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp)) ∧
    (∀ s t (c : Cfg) pa upd, S.sinv s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t) :=
  ⟨mappedLabel, rfl, sameWalkRegs, fetchMapped, fun _ _ _ => trivial, keepFetch⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun
