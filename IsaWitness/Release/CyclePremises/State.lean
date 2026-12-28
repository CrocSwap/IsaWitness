/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.CyclePremises.Regs
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Fetch
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainBacked
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainWalk
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccMemory
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.StorePair
public import IsaWitness.ModelIface.Core.Export.InstructionFacts.P.Model.Summary.Laws.Core
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.ModelIface.Step.Export.GprsScope
public import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Release.Export.DataRegime86
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
public import IsaWitness.ModelIface.Arch.Export.ArchFacts
public import IsaWitness.ModelIface.Step.Export.InstructionData.MappedState
/-! Concrete EL0 state `stW w` carrying the 32-bit word `w` at PA `0x20000` (mapped from VA 0). -/


@[expose] public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Release IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Arch.L3A.Chain
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config okAt)
open IsaWitness.Release.Instruction.Atomic.Synthetic

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

namespace IsaWitness.Release.Export.CyclePremises

local instance : IsaWitness.ModelIface.Step.StepFacts := stepSupplier

/-- `Synthetic.st` with the four little-endian bytes of `w` written at PA `0x20000..0x20003`. -/
noncomputable def stW (w : BitVec 32) : State :=
  let m0 := st.mem.insert 0x20000 (w.extractLsb' 0 8)
  let m1 := m0.insert 0x20001 (w.extractLsb' 8 8)
  let m2 := m1.insert 0x20002 (w.extractLsb' 16 8)
  let m3 := m2.insert 0x20003 (w.extractLsb' 24 8)
  { st with mem := m3 }

/-- The EL0 instruction-fetch access descriptor at `st` (and every `stW w`). -/
noncomputable def request : AccessDescriptor :=
  (ifetchAcc st).get (by decide +kernel)

theorem stW_regs (w : BitVec 32) : (stW w).regs = st.regs := rfl

theorem stW_get?_0 (w : BitVec 32) :
    (stW w).mem.get? 0x20000 = some (w.extractLsb' 0 8) := by
  simp only [stW, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
  rfl

theorem stW_get?_1 (w : BitVec 32) :
    (stW w).mem.get? 0x20001 = some (w.extractLsb' 8 8) := by
  simp only [stW, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
  rfl

theorem stW_get?_2 (w : BitVec 32) :
    (stW w).mem.get? 0x20002 = some (w.extractLsb' 16 8) := by
  simp only [stW, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
  rfl

theorem stW_get?_3 (w : BitVec 32) :
    (stW w).mem.get? 0x20003 = some (w.extractLsb' 24 8) := by
  simp only [stW, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
  rfl

theorem stW_get?_other (w : BitVec 32) {x : Nat} (h : x < 0x20000 ∨ 0x20004 ≤ x) :
    (stW w).mem.get? x = st.mem.get? x := by
  have h0 : (0x20000 == x) = false := by rw [beq_eq_false_iff_ne]; omega
  have h1 : (0x20001 == x) = false := by rw [beq_eq_false_iff_ne]; omega
  have h2 : (0x20002 == x) = false := by rw [beq_eq_false_iff_ne]; omega
  have h3 : (0x20003 == x) = false := by rw [beq_eq_false_iff_ne]; omega
  simp only [stW, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert,
    h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]

theorem stW_isSome (w : BitVec 32) (x : Nat) (h : (st.mem.get? x).isSome = true) :
    ((stW w).mem.get? x).isSome = true := by
  by_cases hx : x < 0x20000 ∨ 0x20004 ≤ x
  · rw [stW_get?_other w hx]; exact h
  · have : x = 0x20000 ∨ x = 0x20001 ∨ x = 0x20002 ∨ x = 0x20003 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rw [stW_get?_0]; rfl
    · rw [stW_get?_1]; rfl
    · rw [stW_get?_2]; rfl
    · rw [stW_get?_3]; rfl

theorem stW_memOf_other (w : BitVec 32) {x : Nat} (h : x < 0x20000 ∨ 0x20004 ≤ x) :
    memOf (stW w) x = memOf st x := by
  change (stW w).mem.getD x 0 = st.mem.getD x 0
  simp only [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
    stW_get?_other w h]

theorem stW_backed (w : BitVec 32) (x : Nat)
    (h : x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000)) : BackedRam (stW w) x := by
  have hb := backed x h
  exact ⟨stW_isSome w x hb.1, hb.2⟩

private theorem blt_true {a b : Nat} (h : a < b) : (a <b b) = true := Nat.blt_eq.mpr h
private theorem blt_false {a b : Nat} (h : ¬ a < b) : (a <b b) = false :=
  Bool.eq_false_iff.mpr (mt Nat.blt_eq.mp h)

theorem stW_readWordLE (w : BitVec 32) : readWordLE (stW w).mem 0x20000 = w := by
  unfold readWordLE
  have e1 : (0x20000 : Nat) + 1 = 0x20001 := rfl
  have e2 : (0x20000 : Nat) + 2 = 0x20002 := rfl
  have e3 : (0x20000 : Nat) + 3 = 0x20003 := rfl
  rw [e1, e2, e3]
  simp only [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
    stW_get?_0, stW_get?_1, stW_get?_2, stW_get?_3, Option.getD_some]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  have hcase : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hcase with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [blt_true h, blt_true (by omega : i < 16), blt_true (by omega : i < 24)]
  · simp [blt_false (by omega : ¬ i < 8), blt_true (by omega : i < 16),
      blt_true (by omega : i < 24), blt_true (by omega : i - 8 < 8),
      blt_true (by omega : i - 8 < 32), show 8 + (i - 8) = i by omega]
  · simp [blt_false (by omega : ¬ i < 8), blt_false (by omega : ¬ i < 16),
      blt_true (by omega : i < 24), blt_false (by omega : ¬ i - 8 < 8),
      blt_true (by omega : i - 16 < 8), blt_true (by omega : i - 16 < 32),
      show 16 + (i - 16) = i by omega]
  · simp [blt_false (by omega : ¬ i < 8), blt_false (by omega : ¬ i < 16),
      blt_false (by omega : ¬ i < 24), blt_false (by omega : ¬ i - 8 < 8),
      blt_false (by omega : ¬ i - 16 < 8), blt_true (by omega : i - 24 < 8),
      blt_true (by omega : i - 24 < 32), show 24 + (i - 24) = i by omega]

private theorem readDesc_stW (w : BitVec 32) (ee : Bool) {a : Nat} (ha : a + 8 ≤ 0x4000) :
    readDesc (memOf (stW w)) ee a = readDesc (memOf st) ee a := by
  unfold readDesc
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil,
    stW_memOf_other w (Or.inl (by omega : a + 0 < 0x20000)),
    stW_memOf_other w (Or.inl (by omega : a + 1 < 0x20000)),
    stW_memOf_other w (Or.inl (by omega : a + 2 < 0x20000)),
    stW_memOf_other w (Or.inl (by omega : a + 3 < 0x20000)),
    stW_memOf_other w (Or.inl (by omega : a + 4 < 0x20000)),
    stW_memOf_other w (Or.inl (by omega : a + 5 < 0x20000)),
    stW_memOf_other w (Or.inl (by omega : a + 6 < 0x20000)),
    stW_memOf_other w (Or.inl (by omega : a + 7 < 0x20000))]

private theorem agree_stW_regs (w : BitVec 32) (ls : List Loc) :
    Agree ls st.regs (stW w).regs :=
  fun l _ => IsaWitness.Std.SummaryPhase0.agree_refl l List.mem_cons_self

theorem stW_tableBytesAgree (w : BitVec 32) (va : BitVec 64) :
    ArchFacts.TableBytesAgree st (stW w) va := by
  intro c acc hc a ha i hi
  obtain ⟨l, hl, _, bound, _⟩ :=
    IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainBacked.chain_reads
      (layout va c hc) acc va a ha
  unfold tbM at bound
  exact (stW_memOf_other w (Or.inl (by omega))).symm

theorem stW_cfgAt (w : BitVec 32) (va : BitVec 64) :
    cfgAt (stW w) va = cfgAt st va :=
  (IsaWitness.Export.C2.translationStable st (stW w) va
    (agree_stW_regs w _) (stW_tableBytesAgree w va)).1

theorem stW_translate (w : BitVec 32) {va : BitVec 64} {c : Cfg}
    (hc : cfgAt st va = some c) (acc : Access) :
    translate c (memOf (stW w)) acc va = translate c (memOf st) acc va :=
  (IsaWitness.Export.C2.translationStable st (stW w) va
    (agree_stW_regs w _) (stW_tableBytesAgree w va)).2.1 c acc hc

theorem stW_layout (w : BitVec 32) (va : BitVec 64) (c : Cfg) (hc : cfgAt (stW w) va = some c) :
    ChainLayout c (memOf (stW w)) tbM tbM 0x20000 := by
  rw [stW_cfgAt] at hc
  obtain ⟨g4, ia48, base0, tbAligned, entIn, zero, table, leaf, pageAligned⟩ :=
    (IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainWalk.chainLayout_iff).1
      (layout va c hc)
  refine (IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainWalk.chainLayout_iff).2
    ⟨g4, ia48, base0, tbAligned, entIn, ?_, ?_, ?_, pageAligned⟩
  · intro l hl a h1 h2 h3 hne
    rw [readDesc_stW w c.ee (by unfold tbM at *; omega)]
    exact zero l hl a h1 h2 h3 hne
  · intro l hl
    rw [readDesc_stW w c.ee (by unfold tbM at *; omega)]
    exact table l hl
  · rw [readDesc_stW w c.ee (by unfold tbM at *; omega)]
    exact leaf

private theorem stW_bigEndian (w : BitVec 32) (k : AccessType) :
    runVal (BigEndian k) (stW w) = some false :=
  IsaWitness.Release.Export.little86 (stW w) user.el0 user.aarch64 user.aa64el0 user.noAArch32Above
    (by rw [stW_regs]; decide +kernel) (by rw [stW_regs]; decide +kernel) k

theorem stW_dataBacked (w : BitVec 32) : DataMemoryBacked (stW w) := by
  refine IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainBacked.dataMemoryBacked_of_chain
    (stW w) tbM tbM 0x20000 ?_ ?_ ?_ (by decide) ?_ ?_ (by decide) ?_ ?_
  · intro va; rw [stW_cfgAt]; exact total va
  · exact fun va c h => .inr (stW_layout w va c h)
  · intro l hl; unfold tbM; omega
  · intro l hl i hi; apply stW_backed; unfold tbM; omega
  · intro i hi; apply stW_backed; omega
  · intro l hl; unfold tbM; omega
  · exact stW_bigEndian w

theorem st_cfgAt0 : cfgAt st 0#64 = some config := rfl

theorem st_ifetchAcc : ifetchAcc st = some request :=
  (Option.some_get _).symm

theorem st_inScope : InScope st 0#64 request config := by
  obtain ⟨c, acc, fh, _⟩ := mappedFetch
  have hacc : acc = request := Option.some.inj (fh.hacc.symm.trans st_ifetchAcc)
  subst hacc
  have hIn : InScope st st.regs._PC request c := by cases fh.tr <;> assumption
  have hpc : st.regs._PC = 0#64 := rfl
  rw [hpc] at hIn
  have hc : c = config := Option.some.inj (hIn.cfg.symm.trans st_cfgAt0)
  subst hc
  exact hIn

theorem stW_user (w : BitVec 32) : Debug.UserCtx (stW w) :=
  ⟨user.el0, user.aarch64, user.noAArch32Above, user.securityEncoding,
   user.aa64el0, user.pmuCounters⟩

theorem stW_off (w : BitVec 32) : Debug.Off (stW w) := by
  refine ⟨?_, ⟨⟨2#32, ?_, rfl, rfl, .inr rfl⟩, ?_, ?_⟩,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs (stW_user w) secure software, rfl,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs (stW_user w) secure software⟩
  · exact off.mdscr
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDSCR.get t.regs) 30 29
      (BitVec.slice (Register.MDCCSR_EL0.get t.regs) 29 2)) t = _
    rw [h.1, stW_regs]
    congr 1
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDECCR.get t.regs) 31 0
      (BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32)) t = _
    rw [h.1, stW_regs]
    congr 1
  · exact off.noHalt.edecr

theorem stW_ready (w : BitVec 32) : UserReadyCycle (stW w) :=
  ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
   ready.implementationParameters, ready.securityEncoding, ready.census,
   ready.seeClean, ready.noTx,
   ⟨ready.cfg.software, stW_off w,
    by unfold Exception.CatchQuiet; rw [stW_regs]; exact ready.cfg.catchQuiet,
    ready.cfg.cycleReady⟩⟩

theorem stW_hacc (w : BitVec 32) : ifetchAcc (stW w) = some request :=
  (IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccMemory.ifetchAcc_of_same_draw
    (s := st) (t := stW w) st_inScope rfl rfl rfl).trans st_ifetchAcc

theorem stW_memCfg (w : BitVec 32) : Mem.Store.MemPremises (stW w) :=
  IsaWitness.ModelIface.Step.Export.GprsScope.memPremises_sameRegs (s := st) (t := stW w)
    premises rfl rfl

theorem stW_inScope (w : BitVec 32) : InScope (stW w) 0#64 request config :=
  IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.StorePair.inScope_transport
    (s := st) (t := stW w) st_inScope rfl
    (congrArg Translate.Result.reads (stW_translate w st_cfgAt0 (accessOf request true)))
    (stW_isSome w)

theorem stW_leafFetch (w : BitVec 32) {alt : Alt}
    (ha : alt ∈ (translate config (memOf (stW w)) (accessOf request true) 0#64).alts) :
    (∃ a g p, alt.outcome = .ok 0x20000 a g p) ∧ alt.update = none := by
  rw [stW_translate w st_cfgAt0 (accessOf request true), mem] at ha
  have chk : (translate config byte (accessOf request true) 0#64).alts.all okAt = true := by
    decide +kernel
  have ok := List.all_eq_true.mp chk alt ha
  unfold okAt at ok
  split at ok
  · rename_i pa a g p e
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at ok
    exact ⟨⟨a, g, p, by rw [e, ok.1]⟩, ok.2⟩
  · cases ok

theorem stW_tr (w : BitVec 32) :
    FetchTranslationOutcome (stW w) (stW w).regs._PC config request := by
  change FetchTranslationOutcome (stW w) 0#64 config request
  refine .mapped (stW_inScope w) (stW_memCfg w) ?_
  intro alt ha
  obtain ⟨⟨a, g, p, e⟩, upd⟩ := stW_leafFetch w ha
  refine ⟨_, a, g, p, e, ?_, by decide, ?_⟩
  · exact fun i hi => (stW_backed w _ (by omega)).2
  · rw [upd]
    exact fun i hi => (stW_backed w (0x20000 + i) (by omega)).1

theorem stW_noResidual (w : BitVec 32) :
    (translate config (memOf (stW w)) (accessOf request true) (stW w).regs._PC).residuals = [] := by
  change (translate config (memOf (stW w)) (accessOf request true) 0#64).residuals = []
  rw [stW_translate w st_cfgAt0 (accessOf request true), mem]
  apply List.isEmpty_iff.mp
  decide +kernel

theorem stW_fetchHyp (w : BitVec 32) : SveV1.FetchHyp (stW w) config request :=
  ⟨stW_ready w, stW_hacc w, stW_tr w, stW_noResidual w,
   noStep, hnoReset, hnoIllegal, syncCfg, nonSecure, stW_dataBacked w⟩

theorem stW_el20 (w : BitVec 32) :
    runVal (TranslationRegime EL0) (stW w) = some .Regime_EL20 :=
  IsaWitness.ModelIface.Step.Export.GprsScope.el20_of_cfgAt
    ((stW_cfgAt w 0#64).trans st_cfgAt0) rfl

end IsaWitness.Release.Export.CyclePremises
