/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Fetch
public import IsaWitness.ModelIface.Arch.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord

@[expose] public noncomputable section
/-!
# IsaWitness.ModelIface.Arch.Fetch.Internal.S4Mapped

NEW (SPRINT-90, D799, cycle-design; private to ModelIface.Arch): the mapped case of the signed S4
(`FetchTranslationOutcome.mapped`), under the two hypotheses v10 used for the same fetch
(`S3Fetch.fetch_cases`) that the card S4 does not carry: `residuals = []` and `PSTATE.SS = 0`.
`bytes_word` and `fetchWord_readWordLE` are verbatim v10 (`S3FetchFrames`, `S3Fetch`); the case
proof follows the v10 mapped branch of `fetch_cases`.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- NEW fact (SPRINT-90, D819, cycle-design; no v10 source: the v10 S4 card had no `htags` or
`hchoice`): a successful EL0 fetch leaves allocation tags and the oracle choice state as they were.
The fetch writes neither: oracle draws are functions of the choice state and the occurrence label
(the translation part is `TranslateEquiv`'s `choiceState` clause), and the only memory write is the
descriptor update. -/
class _root_.IsaWitness.ModelIface.Arch.Fetch.Internal.S4Mapped.Facts
    [IsaWitness.ModelIface.ModelFacts.ForArch] :
    Prop where
  fetch_tagsChoice : ∀ (s : State) (w : BitVec 32) (t : State), FetchScopeNS s →
    (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) t →
    t.tags = s.tags ∧ t.choiceState = s.choiceState

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts
variable
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryReportRuns.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortTarget.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]

theorem bytes_word (b0 b1 b2 b3 : BitVec 8) :
    ((b3 ++ b2 ++ b1 ++ b0).cast (by decide) : BitVec 32) =
      b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) ||| (b2.zeroExtend 32 <<< 16) |||
        (b3.zeroExtend 32 <<< 24) := by
  ext i hi
  simp only [BitVec.getElem_cast, BitVec.getElem_append, BitVec.getElem_or,
    BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, BitVec.truncate_eq_setWidth,
    BitVec.zeroExtend_eq_setWidth]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 from by omega, show i < 24 from by omega]
  · have g0 : b0.getLsbD i = false := BitVec.getLsbD_of_ge b0 i (by omega)
    have e16 : i - 8 - 8 = i - 16 := by omega
    have e24 : i - 8 - 8 - 8 = i - 24 := by omega
    by_cases h16 : i < 16
    · simp [h8, h16, g0, show i < 24 from by omega, show i - 8 < 8 from by omega]
    · have g1 : b1.getLsbD (i - 8) = false := BitVec.getLsbD_of_ge b1 (i - 8) (by omega)
      by_cases h24 : i < 24
      · simp [h8, h16, h24, g0, g1, e16, show i - 16 < 8 from by omega,
          show ¬ (i - 8 < 8) from by omega]
      · have g2 : b2.getLsbD (i - 16) = false := BitVec.getLsbD_of_ge b2 (i - 16) (by omega)
        have e24' : i - 16 - 8 = i - 24 := by omega
        simp [h8, h16, h24, g0, g1, g2, e16, e24, e24', show ¬ (i - 16 < 8) from by omega,
          show ¬ (i - 8 < 8) from by omega, BitVec.getLsbD_eq_getElem,
          show i - 24 < 8 from by omega]

theorem fetchWord_readWordLE (s : State) (va : BitVec 64) (c : Translate.Cfg) (pa : Nat)
    (u : Option LeafUpdate)
    (config : cfgAt s va = some c) (aligned : va.toNat % 4 = 0)
    (translated : okResult (translate c (memOf s) fetchAccess va) = some (pa, u))
    (nonDevice : ∀ i < 4, isMMIO (pa + i) = false)
    (backed : ∀ i < 4, ((applyUpdate c.ee s.mem u).get? (pa + i)).isSome) :
    fetchWord? s va = some (readWordLE (applyUpdate c.ee s.mem u) pa) := by
  have lane (i : Nat) (hi : i < 4) :
      el0FetchByte? s (va + BitVec.ofNat 64 i) = (applyUpdate c.ee s.mem u).get? (pa + i) := by
    obtain ⟨cfg, address⟩ := fetchWord_translateLane s va c config aligned pa u translated i hi
    simp [el0FetchByte?, cfg, address, need, nonDevice i hi]
  obtain ⟨b0, h0⟩ := Option.isSome_iff_exists.1 (backed 0 (by decide))
  obtain ⟨b1, h1⟩ := Option.isSome_iff_exists.1 (backed 1 (by decide))
  obtain ⟨b2, h2⟩ := Option.isSome_iff_exists.1 (backed 2 (by decide))
  obtain ⟨b3, h3⟩ := Option.isSome_iff_exists.1 (backed 3 (by decide))
  have e0 : el0FetchByte? s va = some b0 := by simpa using (lane 0 (by decide)).trans h0
  have e1 : el0FetchByte? s (va + 1) = some b1 := (lane 1 (by decide)).trans h1
  have e2 : el0FetchByte? s (va + 2) = some b2 := (lane 2 (by decide)).trans h2
  have e3 : el0FetchByte? s (va + 3) = some b3 := (lane 3 (by decide)).trans h3
  have g0 : (applyUpdate c.ee s.mem u).getD pa 0 = b0 := by
    rw [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    simpa using congrArg (·.getD 0) h0
  have g1 : (applyUpdate c.ee s.mem u).getD (pa + 1) 0 = b1 := by
    rw [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, h1]; rfl
  have g2 : (applyUpdate c.ee s.mem u).getD (pa + 2) 0 = b2 := by
    rw [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, h2]; rfl
  have g3 : (applyUpdate c.ee s.mem u).getD (pa + 3) 0 = b3 := by
    rw [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, h3]; rfl
  unfold fetchWord?
  rw [e0, e1, e2, e3]
  show some _ = some _
  congr 1
  simp only [readWordLE, g0, g1, g2, g3]
  exact bytes_word b0 b1 b2 b3

/-- NEW (SPRINT-90, D799): the mapped case of the signed S4, i.e. `FetchOutcome.ok` without its
`htags`/`hchoice` frame fields and with `InGuardedPage` = the leaf GP bit (`gp`, the 4th
field of `Outcome.ok`; the card writes the 3rd, `nG`), under `hres` and `hss` (the v10 S3 fetch's
hypotheses, absent from
the card S4). The proof follows the v10 mapped branch of `S3Fetch.fetch_cases`. -/
theorem s4_fetch_mapped_case
    [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts]
    (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (hready : UserReadyCycle s) (hacc : ifetchAcc s = some acc)
    (inScope : Translate.InScope s s.regs._PC acc c)
    (allOk : ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
          s.regs._PC).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧
          (∀ i < 4, Translate.isMMIO (pa + i) = false) ∧ pa + 4 < 2 ^ 56 ∧
          (∀ i < 4, ((Translate.applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome))
    (hres : (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).residuals = [])
    (hIL : s.regs.PSTATE.IL = 0#1) (hal : s.regs._PC.toNat % 4 = 0) :
    ∃ (w : BitVec 32) (t : State),
      __FetchInstr s.regs._PC s = .ok (.__A64, w) t ∧
      ∃ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
          s.regs._PC).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧
          t.mem = Translate.applyUpdate c.ee s.mem alt.update ∧
          w = readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa ∧
          Register.InGuardedPage.get t.regs = p := by
  have scope0 : FetchScopeNS s :=
    ⟨hready.el0, hready.aarch64, hIL, hal, hready.cfg.debugOff.mdscr.1,
      ⟨acc, c, hacc, inScope⟩⟩
  obtain ⟨a', st, -, ha', -, hfa, -, -⟩ := ifetchAcc_run hacc
  subst ha'
  have hlen := IsaWitness.Std.Translate.singleAlt c (memOf s)
    (accessOf a' true) s.regs._PC hres
  obtain ⟨alt, halt⟩ : ∃ alt, (translate c (memOf s) (accessOf a' true) s.regs._PC).alts = [alt] :=
      by
    cases hx : (translate c (memOf s) (accessOf a' true) s.regs._PC).alts with
    | nil => rw [hx] at hlen; cases hlen
    | cons x l =>
      cases l with
      | nil => exact ⟨x, rfl⟩
      | cons y l => rw [hx] at hlen; simp at hlen
  have hmem' : alt ∈ (translate c (memOf s) (accessOf a' true) s.regs._PC).alts := by
    rw [halt]; simp
  obtain ⟨pa, a, g, p, hok, hmmio, -, hbacked⟩ := allOk alt hmem'
  have hokRes : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, alt.update) :=
      by
    rw [← hfa]; unfold okResult; rw [halt]
    rcases alt with ⟨o, u⟩
    simp only at hok
    subst hok
    rfl
  have hw : fetchWord? s s.regs._PC = some (readWordLE (applyUpdate c.ee s.mem alt.update) pa) :=
    fetchWord_readWordLE s _ c pa alt.update inScope.cfg hal hokRes hmmio hbacked
  obtain ⟨t, c', pa', u', hrun, hcfg', hok', -, hmemT, hgp⟩ := s4_fetchInstr_mapped s scope0 _ hw
  have hcc : c' = c := Option.some.inj (hcfg'.symm.trans inScope.cfg)
  subst hcc
  have hpu : (pa', u') = (pa, alt.update) := Option.some.inj (hok'.symm.trans hokRes)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpu
  have hgpEq : el0FetchGuarded? s s.regs._PC = some p := by
    unfold el0FetchGuarded?
    rw [inScope.cfg]
    show okGuarded (translate c' (memOf s) fetchAccess s.regs._PC) = some p
    rw [← hfa]; unfold okGuarded; rw [halt]
    rcases alt with ⟨o, u⟩
    simp only at hok
    subst hok
    rfl
  refine ⟨_, t, hrun, alt, hmem', pa', a, g, p, hok, hmemT, rfl, ?_⟩
  exact (Option.some.inj (hgp.symm.trans hgpEq))

end IsaWitness.Std.Cycle.Proof
