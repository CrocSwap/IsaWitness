/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleInstr

/-!
# `Release.TwoRun.CycleFetchAt`: the narrowed fetch premise (C6 b3.2, boss (A))

`SFetchPairAt` (named OPEN premise): the fetch at each state's own `_PC` pairs. It is weaker than
`SFetchPair` (every `pc`), so the results here are stronger. The body fetches at the address
`userFetchAddr` returns, which is `_PC` (`userFetchAddr_run'`), so this is all the cycle uses.
* `SPairAt.withResult`: strengthen a pairing's result relation by a single-run fact.
* `fetchAt_spair`: `userFetchAddr` then the fetch pairs, from `userFetchAddr_spair`'s pairing
  and `SFetchPairAt` with `P := True`, with the results' property `P` from a single-run fact
  `hP`.
* `instructionExecute_spair_fetchAt`: `instructionExecute_spair_pubE` with `SFetchPairAt`.
Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)
set_option autoImplicit false

/-- OPEN (named, D1678 b1, narrowed): the fetch at each state's own `_PC` pairs. -/
@[expose] def SFetchPairAt (er : Event → Event) (S Se S' : SLab)
    (P : __InstrEnc × BitVec 32 → Prop) : Prop :=
  ∀ s s', SLow S s s' → SPairAt er Se S' (fun a b => a = b ∧ P a)
    (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) (__FetchInstr s'.regs._PC) s s'

variable {er : Event → Event}

/-- Strengthen a pairing's result relation by a fact about the first run's results. -/
theorem SPairAt.withResult {ε α β : Type} {Se S' : SLab} {V : α → β → Prop}
    {Q : α → Prop}
    {m : EStateM ε State α} {m' : EStateM ε State β} {s s' : State}
    (h : SPairAt er Se S' V m m' s s') (hq : ∀ a t, m s = .ok a t → Q a) :
    SPairAt er Se S' (fun a b => V a b ∧ Q a) m m' s s' := by
  unfold SPairAt at h ⊢
  cases h₁ : m s with
  | ok a t => cases h₂ : m' s' with
    | ok b t' => rw [h₁, h₂] at h; exact ⟨⟨h.1, hq a t h₁⟩, h.2⟩
    | error e t' => rw [h₁, h₂] at h; exact h.elim
  | error e t => cases h₂ : m' s' with
    | ok b t' => rw [h₁, h₂] at h; exact h.elim
    | error e' t' => rw [h₁, h₂] at h; exact h

theorem fetchAddrSet_pc (r : Regs) : (fetchAddrSet r)._PC = r._PC := rfl

/-- `userFetchAddr` then the fetch at its result pairs, from `SFetchPairAt`. -/
theorem fetchAt_spair [IsaWitness.ModelIface.Arch.S3Fetch.Facts] {S Se S1 S2 : SLab}
    {P : __InstrEnc × BitVec 32 → Prop}
    (ha64 : ∀ s, S.sinv s → s.regs.PSTATE.nRW = 0#1)
    (hfa : SPairM er S Se S1 Eq userFetchAddr userFetchAddr)
    (hF : SFetchPairAt er S1 Se S2 (fun _ => True))
    (hP : ∀ u t f, S1.sinv u →
      (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) u = .ok f t → P f) :
    SPairM er S Se S2 (fun a b => a = b ∧ P a)
      (userFetchAddr >>= fun pc => (__FetchInstr pc : SailM (__InstrEnc × BitVec 32)))
      (userFetchAddr >>= fun pc => (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))) := by
  intro s s' hs
  have h1 := hfa s s' hs
  unfold SPairAt at h1 ⊢
  rw [userFetchAddr_run' s (ha64 s hs.2.1), userFetchAddr_run' s' (ha64 s' hs.2.2)] at h1
  obtain ⟨-, ho, hl⟩ := h1
  show SResRel er Se S2 _ s s' (EStateM.bind userFetchAddr _ s) (EStateM.bind userFetchAddr _ s')
  simp only [EStateM.bind, userFetchAddr_run' s (ha64 s hs.2.1),
    userFetchAddr_run' s' (ha64 s' hs.2.2)]
  have h2 := SPairAt.withResult (Q := P) (hF _ _ hl) (fun f t e => hP _ t f hl.2.1 e)
  unfold SPairAt at h2
  rw [fetchAddrSet_pc, fetchAddrSet_pc] at h2
  exact SResRel.prefix ho (SResRel.mono (SLab.Le.refl _) (SLab.Le.refl _)
    (fun a b h => ⟨h.1.1, h.2⟩) h2)

/-- Reassociate a pairing of `(m >>= f) >>= g` to `m >>= fun a => f a >>= g`. -/
theorem SPairAt.of_assoc {α β γ δ : Type} {Se S' : SLab} {W : γ → δ → Prop}
    {m : SailM α} {f : α → SailM β} {g : β → SailM γ}
    {m' : SailM α} {f' : α → SailM β} {g' : β → SailM δ} {s s' : State}
    (h : SPairAt er Se S' W ((m >>= f) >>= g) ((m' >>= f') >>= g') s s') :
    SPairAt er Se S' W (m >>= fun a => f a >>= g) (m' >>= fun a => f' a >>= g') s s' := by
  rwa [bind_assoc, bind_assoc] at h

variable {real : Type} [SailReal real]
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- `instructionExecute_spair` with the fetch address and the fetch paired together. -/
theorem instructionExecute_spairAt {S S1 S2 S3 S4 S5 S' Se E : SLab}
    {P : __InstrEnc × BitVec 32 → Prop} (hle : Se.Le E)
    (hpre : SPairM er S E S1 Eq userPrefix userPrefix)
    (hff : SPairM er S1 Se S2 (fun a b => a = b ∧ P a)
      (userFetchAddr >>= fun pc => (__FetchInstr pc : SailM (__InstrEnc × BitVec 32)))
      (userFetchAddr >>= fun pc => (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))))
    (hmid : ∀ f, P f → SPairM er S2 Se S3 Eq (userMid f.1 f.2) (userMid f.1 f.2))
    (hdec : ∀ f, P f → SPairM er S3 Se S4 Eq (__DecodeExecute (real := real) f.1 f.2)
      (__DecodeExecute (real := real) f.1 f.2))
    (hret : SPairM er S4 Se S5 Eq (PMUEvent PMU_EVENT_INST_RETIRED)
      (PMUEvent PMU_EVENT_INST_RETIRED))
    (hh : ∀ (d : __InstrEnc × BitVec 32) (e : exception),
      SPairM er Se E S5 Eq (execHandler d.1 d.2 e) (execHandler d.1 d.2 e))
    (hend : SPairM er S5 E S' Eq userEnd userEnd) :
    SPairM er S E S' Eq (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ()) := by
  rw [userStep real, stepInt_userPrefix, stepInt_userFetchAddr, stepInt_userMid,
    stepInt_execHandler, stepInt_userEnd]
  intro s s' hs
  refine SPairAt.bind (hpre s s' hs) (fun d d' t t' hd ht => ?_)
  subst hd
  refine SPairAt.bind (V := Eq) (SPairAt.tryCatch hle ?_ (fun e u u' hu => hh d e u u' hu))
    (fun _ _ u u' _ hu => hend u u' hu)
  refine SPairAt.of_assoc (SPairAt.bind (hff t t' ht) (fun f f' v v' hf hv => ?_))
  obtain ⟨rfl, hP⟩ := hf
  refine SPairAt.bind (hmid f hP v v' hv) (fun _ _ w w' _ hw => ?_)
  refine SPairAt.bind (hdec f hP w w' hw) (fun _ _ x x' _ hx => ?_)
  exact hret x x' hx

/-- `instructionExecute_spair_pubE` with the narrowed fetch premise `SFetchPairAt` (`P := True`)
and the results' property `P` from a single-run fact `hP`. -/
theorem instructionExecute_spair_fetchAt [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    {S : SLab} (hS : S.lab.pub = cyclePubE)
    {P : __InstrEnc × BitVec 32 → Prop} (hPa : ∀ f, P f → f.1 = .__A64)
    (hF : SFetchPairAt er S S S (fun _ => True))
    (hP : ∀ u t f, S.sinv u →
      (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) u = .ok f t → P f)
    (hexc : SPairM er S S S Eq (AArch64_UndefinedFault () : SailM Unit)
      (AArch64_UndefinedFault ()))
    (hpmuS : QuietChoicePair S (PMUEvent PMU_EVENT_INST_SPEC))
    (hpmuR : QuietChoicePair S (PMUEvent PMU_EVENT_INST_RETIRED))
    (hspe : QuietChoicePair S (SPEPreExecution ()))
    (hdec : ∀ f, P f → SPairM er S S S Eq (__DecodeExecute (real := real) f.1 f.2)
      (__DecodeExecute (real := real) f.1 f.2))
    (hz : ∀ s, S.sinv s → EdesrZero s.regs)
    (hinvP : ∀ r, S.lab.inv r → S.lab.inv (pipeReg.set () r))
    (hsinvP : ∀ s, S.sinv s → S.sinv (setReg pipeReg () s))
    (ha64 : ∀ s, S.sinv s → s.regs.PSTATE.nRW = 0#1)
    (hinvA : ∀ r, S.lab.inv r → S.lab.inv (fetchAddrSet r))
    (hsinvA : ∀ s, S.sinv s → S.sinv { s with regs := fetchAddrSet s.regs })
    (hemu : ∀ s, S.sinv s → Register.__emulator_termination_opcode.get s.regs = none)
    (hoff : ∀ s, S.sinv s → Debug.Off s) (huser : ∀ s, S.sinv s → Debug.UserCtx s)
    (hinvQ : ∀ r r', S.lab.inv r → Footprint.restore CycleAmbient r r' = r → S.lab.inv r')
    (hinvR : ∀ w r, S.lab.inv r → S.lab.inv (midRest w r))
    (hinvC : ∀ r c, S.lab.inv r → S.lab.inv (condSet c r))
    (hsinvM : ∀ w (u : State) (c : BitVec 4), S.sinv u → S.sinv (midState w u c))
    (hu32 : ∀ s, S.sinv s → (UsingAArch32 () : SailM Bool) s = .ok false s)
    (hready : ∀ s, S.sinv s → StepInt.CycleEpilogueReady s)
    (hinvE : ∀ r, S.lab.inv r → S.lab.inv (endCoreFn r))
    (hsinvE : ∀ s t : State, S.sinv s → t.regs = endCoreFn s.regs → nonOcc t = nonOcc s →
      S.sinv t) :
    SPairM er S S S Eq (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ()) := by
  obtain ⟨hno, hfpA, hamb, hcond, hrest, -, hfpE, hreads, hen, hss, -⟩ := cyclePubE_joint
  rw [← hS] at hno hfpA hamb hcond hrest hfpE hreads hen hss
  refine instructionExecute_spairAt (SLab.Le.refl S) (userPrefix_spair hz hno hinvP hsinvP)
    (fetchAt_spair ha64 (userFetchAddr_spair ha64 (hS ▸ cyclePubE_pc) hfpA hinvA hsinvA) hF hP)
    ?_ hdec (retired_spair hoff huser hamb hinvQ hpmuR)
    (fun d e => execHandler_spair d.1 d.2 e (SLab.Le.refl S) (SLab.Le.refl S) hu32 hexc) ?_
  · rintro ⟨enc, w⟩ hPf
    obtain rfl : enc = .__A64 := hPa _ hPf
    exact userMid_spair w hemu hoff huser hamb hinvQ hpmuS hspe hcond hrest (hinvR w) hinvC
      (hsinvM w)
  · rw [← stepInt_userEnd]
    exact userEnd_spair_discharged hready hreads hfpE hinvE hen hss hsinvE

end IsaWitness.Release.TwoRun
