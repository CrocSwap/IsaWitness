/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunBodyOk
public import IsaWitness.Release.Export.TwoRunCycleFetchPairHDE

/-!
# `Release.TwoRun.CycleFetchPFH`: the fetched instruction step from a fetch pair (D2122 T6 (3))

* `sFetchPairAt_walkPairHDE₀` / `sFetchPairAt_weakHDE₀`: `CycleFetchPairHDE`'s `WalkRegsEqHDE`
  fetch pair from start states `⟨S.lab, q₀⟩` to `S` (as `CycleFetchS0` for `WalkRegsEq`).
* `instructionExecute_spair_fetchedW_nuPFH`, `instructionExecute_spair_fetchedW_nuPFokH`,
  `bodyNS_nuPFokH`: `nuPF`, `nuPFok`, `bodyNS_nuPFok` taking the fetch pair `hF` in place of
  its discharge premises, so a card whose labels give `WalkRegsEqHDE` (`_EDSCR` secret) uses
  `sFetchPairAt_weakHDE₀`.

-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Leak
open IsaWitness.Std.Regime IsaWitness.Std.UserView IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)
open IsaWitness.Std.Cycle (resetCheck)
set_option autoImplicit false
set_option maxRecDepth 8192

/-- `sFetchPairAt_walkPairHDE` from start states `⟨S.lab, q₀⟩` (`FetchReady` at `q₀`) to `S`. -/
theorem sFetchPairAt_walkPairHDE₀ {S : SLab} {q₀ : State → Prop}
    (hpcPub : Loc.field ._PC ∈ S.lab.pub)
    (hfetch : ∀ s, q₀ s → FetchReady S.lab.pubMem s)
    (hinvF : ∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t (c : Cfg) pa upd, q₀ s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t)
    {s₁ s₂ : State} (hs : SLow ⟨S.lab, q₀⟩ s₁ s₂)
    (hwregs : WalkCongr.WalkRegsEqHDE s₁.regs s₂.regs) :
    ∃ (w : BitVec 32) (t₁ t₂ : State) (es₁ es₂ : List Event),
      (__FetchInstr s₁.regs._PC : SailM (__InstrEnc × BitVec 32)) s₁ = .ok (.__A64, w) t₁ ∧
      (__FetchInstr s₂.regs._PC : SailM (__InstrEnc × BitVec 32)) s₂ = .ok (.__A64, w) t₂ ∧
      t₁.events.toList = s₁.events.toList ++ es₁ ∧
      t₂.events.toList = s₂.events.toList ++ es₂ ∧
      es₁.map eraseValue = es₂.map eraseValue ∧
      SLow S t₁ t₂ ∧ WalkCongr.WalkRegsEqHDE t₁.regs t₂.regs := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hpcEq : s₁.regs._PC = s₂.regs._PC := by
    have h := congrArg Regs._PC (hs.1.regs (Loc.field ._PC) hpcPub)
    simpa [Loc.copy] using h
  have hf₁ := hfetch s₁ hs.2.1
  have hf₂ := hfetch s₂ hs.2.2
  obtain ⟨acc₁, c₁, pa₁, upd₁, hacc₁, hifetch₁, hreg₁, hI₁, hok₁, hcode₁⟩ := hf₁.inScope
  obtain ⟨acc₂, c₂, _, _, hacc₂, _, _, hI₂, _, _⟩ := hf₂.inScope
  have hcfgEq : c₁ = c₂ := by
    have hwN := WalkCongr.walkRegsEqHDE_fetchInstrRegs hwregs none
    have hce := cfgAt_eq_of_walkRegsEqHDE
      (s₁ := { s₁ with regs := fetchInstrRegs s₁.regs none })
      (s₂ := { s₂ with regs := fetchInstrRegs s₂.regs none }) hwN s₁.regs._PC
    have h1 := hI₁.cfg
    have h2 : cfgAt { s₂ with regs := fetchInstrRegs s₂.regs none } s₁.regs._PC = some c₂ := by
      rw [hpcEq]; exact hI₂.cfg
    rw [h1, h2] at hce
    exact Option.some.inj hce
  subst hcfgEq
  have hI₂' : InScope { s₂ with regs := fetchInstrRegs s₂.regs none } s₁.regs._PC acc₂ c₁ := by
    rw [hpcEq]; exact hI₂
  have htab : ∀ a ∈ (translate c₁ (memOf s₁) fetchAccess s₁.regs._PC).reads,
      ∀ i < 8, S.lab.pubMem (a + i) :=
    hf₁.tables s₁.regs._PC c₁ fetchAccess hI₁.cfg
  obtain ⟨w, t₁, t₂, es₁, es₂, hfi₁, hfi₂, hev₁, hev₂, hevEq, htregs₁, htregs₂,
      htcs₁, htcs₂, htocc, htmem₁, htmem₂⟩ :=
    fetchInstr_pair_weakHDE hpcEq hf₁.aligned hf₁.a64 hf₂.a64 hf₁.legal hf₂.legal hf₁.el0 hf₂.el0
      hf₁.no32 hf₂.no32 hf₁.secValid hf₂.secValid hf₁.nonSecure hf₂.nonSecure
      hf₁.ssOff hf₂.ssOff hacc₁ hacc₂ hreg₁ hf₁.mdeOff hf₁.hdeOff hf₁.tlbOff hf₁.rmeOff
      hwregs hs.1.choice hs.1.occ hs.1.mem htab hifetch₁ hI₁ hI₂' hf₁.lse2On hf₂.lse2On
      hok₁ hcode₁
  have htrEq : translate c₁ (memOf s₂) fetchAccess s₂.regs._PC =
      translate c₁ (memOf s₁) fetchAccess s₁.regs._PC := by
    rw [← hpcEq]
    refine IsaWitness.Std.Translate.readSetLocal c₁ fetchAccess s₁.regs._PC (memOf s₁) (memOf s₂)
      fun a ha i hi => ?_
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    rw [hs.1.mem (a + i) (htab a ha i hi)]
  let gp := fetchInstrGp (translate c₁ (memOf s₁) fetchAccess s₁.regs._PC)
  refine ⟨w, t₁, t₂, es₁, es₂, hfi₁, hfi₂, hev₁, hev₂, hevEq, ?_, ?_⟩
  · refine ⟨⟨?_, htcs₁.trans (hs.1.choice.trans htcs₂.symm), htocc, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [htregs₁, htregs₂]; exact agree_fetchInstrRegs hs.1.regs gp
    · intro a ha
      rw [htmem₁, htmem₂]
      exact applyUpdate_get?_agree hs.1.mem upd₁ a ha
    · rw [htregs₁]; exact hinvF s₁.regs gp hs.1.inv
    · rw [htregs₂]; exact hinvF s₂.regs gp hs.1.inv'
    · exact hsinvF s₁ t₁ c₁ pa₁ upd₁ hs.2.1 hI₁.cfg hok₁ htregs₁ htmem₁ htcs₁
    · exact hsinvF s₂ t₂ c₁ pa₁ upd₁ hs.2.2 hI₂.cfg (htrEq ▸ hok₁) (htrEq ▸ htregs₂) htmem₂ htcs₂
  · rw [htregs₁, htregs₂]
    exact WalkCongr.walkRegsEqHDE_fetchInstrRegs hwregs gp

/-- `sFetchPairAt_weak₀` with `WalkRegsEqHDE` (`_EDSCR` outside the walk's read bits free). -/
theorem sFetchPairAt_weakHDE₀ {S : SLab} {q₀ : State → Prop}
    (hpcPub : Loc.field ._PC ∈ S.lab.pub)
    (hwregs : ∀ s₁ s₂, SLow ⟨S.lab, q₀⟩ s₁ s₂ → WalkCongr.WalkRegsEqHDE s₁.regs s₂.regs)
    (hfetch : ∀ s, q₀ s → FetchReady S.lab.pubMem s)
    (hinvF : ∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t (c : Cfg) pa upd, q₀ s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t) :
    SFetchPairAt eraseValue ⟨S.lab, q₀⟩ S S (fun _ => True) := by
  intro s₁ s₂ hs
  obtain ⟨w, t₁, t₂, es₁, es₂, hfi₁, hfi₂, hev₁, hev₂, hevEq, hslow, _⟩ :=
    sFetchPairAt_walkPairHDE₀ hpcPub hfetch hinvF hsinvF hs (hwregs s₁ s₂ hs)
  unfold SPairAt
  rw [hfi₁, hfi₂]
  exact ⟨⟨rfl, trivial⟩, ⟨es₁, es₂, hev₁, hev₂, hevEq⟩, hslow⟩

variable {real : Type} [SailReal real]
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- `instructionExecute_spair_fetchedW_nuPF` from the fetch pair `hF` itself (any fetch-pair
discharge: `sFetchPairAt_weak₀`, `sFetchPairAt_weakHDE₀`). -/
theorem instructionExecute_spair_fetchedW_nuPFH [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    {F S E : SLab} {q₀ : State → Prop} (hok : CyclePubOK F.lab.pub)
    (hokE : CyclePubOK E.lab.pub)
    (hFS : F.Le S) (hSE : S.Le E) (hS₀ : ∀ s, q₀ s → F.sinv s)
    {P : __InstrEnc × BitVec 32 → Prop} (hPa : ∀ f, P f → f.1 = .__A64)
    -- before the fetch, at the start label
    (hsinvP₀ : ∀ s, q₀ s → q₀ (setReg pipeReg () s))
    (hsinvA₀ : ∀ s, q₀ s → q₀ { s with regs := fetchAddrSet s.regs })
    -- the fetch
    (hF : SFetchPairAt eraseValue ⟨F.lab, q₀⟩ F F (fun _ => True))
    (hP : ∀ u t f, q₀ u →
      (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) u = .ok f t → P f)
    -- no SEE / UNDEFINED / UNPREDICTABLE error from the caught block (single run)
    (hund : ∀ t e r, q₀ t → caughtBlock real t = .error (.User e) r → ¬ UndefLike e)
    -- the quiet PMU/SPE draws
    (hpmuS : QuietChoicePair F (PMUEvent PMU_EVENT_INST_SPEC))
    (hspe : QuietChoicePair F (SPEPreExecution ()))
    (hpmuR : QuietChoicePair E (PMUEvent PMU_EVENT_INST_RETIRED))
    -- the decode, `S → E`
    (hdec : ∀ f, P f → SPairM eraseValue S S E Eq (__DecodeExecute (real := real) f.1 f.2)
      (__DecodeExecute (real := real) f.1 f.2))
    -- frames before the decode, at `F`
    (hz : ∀ s, F.sinv s → EdesrZero s.regs)
    (hinvP : ∀ r, F.lab.inv r → F.lab.inv (pipeReg.set () r))
    (ha64 : ∀ s, F.sinv s → s.regs.PSTATE.nRW = 0#1)
    (hinvA : ∀ r, F.lab.inv r → F.lab.inv (fetchAddrSet r))
    (hemu : ∀ s, F.sinv s → Register.__emulator_termination_opcode.get s.regs = none)
    (hoff : ∀ s, F.sinv s → Debug.Off s) (huser : ∀ s, F.sinv s → Debug.UserCtx s)
    (hinvQ : ∀ r r', F.lab.inv r → Footprint.restore CycleAmbient r r' = r → F.lab.inv r')
    (hinvR : ∀ w r, F.lab.inv r → F.lab.inv (midRest w r))
    (hinvC : ∀ r c, F.lab.inv r → F.lab.inv (condSet c r))
    (hsinvM : ∀ w (u : State) (c : BitVec 4), F.sinv u → F.sinv (midState w u c))
    -- after the decode, at `E`
    (hoffE : ∀ s, E.sinv s → Debug.Off s) (huserE : ∀ s, E.sinv s → Debug.UserCtx s)
    (hinvQE : ∀ r r', E.lab.inv r → Footprint.restore CycleAmbient r r' = r → E.lab.inv r')
    (hready : ∀ s, E.sinv s → StepInt.CycleEpilogueReady s)
    (hinvE : ∀ r, E.lab.inv r → E.lab.inv (endCoreFn r))
    (hsinvE : ∀ s t : State, E.sinv s → t.regs = endCoreFn s.regs → nonOcc t = nonOcc s →
      E.sinv t) :
    SPairM eraseValue ⟨F.lab, q₀⟩ S E Eq (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ()) := by
  have hpre : SPairM eraseValue ⟨F.lab, q₀⟩ S ⟨F.lab, q₀⟩ Eq userPrefix userPrefix :=
    userPrefix_spair (S := ⟨F.lab, q₀⟩) (fun s h => hz s (hS₀ s h)) hok.no hinvP hsinvP₀
  have hfa : SPairM eraseValue ⟨F.lab, q₀⟩ F ⟨F.lab, q₀⟩ Eq userFetchAddr userFetchAddr :=
    userFetchAddr_spair (S := ⟨F.lab, q₀⟩) (fun s h => ha64 s (hS₀ s h)) hok.pc hok.fpA
      hinvA hsinvA₀
  have hff := fetchAt_spair (fun s h => ha64 s (hS₀ s h)) hfa hF hP
  refine instructionExecute_spairAt_nu (S1 := ⟨F.lab, q₀⟩) (S2 := F) (S3 := F) (Se := S)
    (SLab.Le.refl S) hSE hpre
    (SPairM.mono (SLab.Le.refl _) hFS (SLab.Le.refl _) (fun _ _ h => h) hff)
    ?_ (fun f hf => SPairM.mono hFS (SLab.Le.refl _) (SLab.Le.refl _) (fun _ _ h => h) (hdec f hf))
    (retired_spair hoffE huserE hokE.amb hinvQE hpmuR)
    hund ?_
  · rintro ⟨enc, w⟩ hPf
    obtain rfl : enc = .__A64 := hPa _ hPf
    exact userMid_spair w hemu hoff huser hok.amb hinvQ hpmuS hspe hok.cond hok.rest (hinvR w)
      hinvC (hsinvM w)
  · rw [← stepInt_userEnd]
    exact userEnd_spair_discharged hready hokE.reads hokE.fpE hinvE hokE.en hokE.ss hsinvE

end IsaWitness.Release.TwoRun
