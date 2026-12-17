/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.W1Seal
public import IsaWitness.Release.Export.S3RebuildStart
public import IsaWitness.Release.Export.CycleKeepsUserSplitPLWitness
/-!
# IsaWitness.Release.Export.W1SealStart

The first cycle's `Start` at the seal state `stP` (contract W1, surge): the entry facts
(`LtbSealWitnessRStart`'s proofs re-run at `stP`, PC 0, code page PA `0x20000`), the code bytes
of the seal prefix decided per byte (as `S3RebuildStartW11`), and `start_of_entry` for the word
`SVC #0` (`0xd4000001`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace IsaWitness.Release.Export.W1Seal
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.L6.L3A IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release.Export.S3Rebuild
open IsaWitness.Release.Export.S3RebuildStart
open Sail ArmFull ArmFull.Functions

section B
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
open IsaWitness.Std.Cycle.Proof

/-- The EL0 read of VA `i` hits PA `0x20000 + i` with no update, its fetch is mapped, and the
configuration's output size is below 56 bits. -/
def chk (i : Nat) : Option Cfg → Bool
  | some cc => (match okResult (translate cc byteP ⟨false, true, false, true⟩ (BitVec.ofNat 64 i))
      with | some (pa, u) => pa == 0x20000 + i && u.isNone | none => false) &&
    (okResult (translate cc byteP ⟨true, false, false, true⟩ (BitVec.ofNat 64 i))).isSome &&
    decide (cc.oaBits < 56)
  | none => false

/-- The check over the seal prefix's 16 bytes (one configuration: the lower half's). -/
theorem chkAll : (List.range 16).all (fun i => chk i (cfgAt stP 0#64)) = true := by
  decide +kernel

theorem chkAll0 : chk 0 (cfgAt stP 0#64) = true :=
  List.all_eq_true.mp chkAll 0 (List.mem_range.mpr (by decide))

theorem cfgAt_low (i : Nat) (hi : i < 16) : cfgAt stP (BitVec.ofNat 64 i) = cfgAt stP 0#64 :=
  IsaWitness.Release.Export.SvebViewKeep.cfgAt_sameHalf stP _ _ (by
    simp only [BitVec.getLsbD_ofNat]
    simp [Nat.testBit_lt_two_pow (show i < 2 ^ 55 by omega)])

/-- **The seal prefix's EL0 view at `stP`.** VA `i < 16` reads the code page's byte `i` and is
fetchable. -/
theorem readByte (i : Nat) (hi : i < 16) :
    el0ReadByte? stP (BitVec.ofNat 64 i) = some (pageByte i) ∧
      (el0FetchPA? stP (BitVec.ofNat 64 i)).isSome := by
  have hc : chk i (cfgAt stP (BitVec.ofNat 64 i)) = true := by
    rw [cfgAt_low i hi]
    exact List.all_eq_true.mp chkAll i (List.mem_range.mpr hi)
  unfold el0ReadByte? el0FetchPA?
  rcases h : cfgAt stP (BitVec.ofNat 64 i) with _ | cc
  · rw [h] at hc; cases hc
  rw [h] at hc
  simp only [chk, Bool.and_eq_true] at hc
  obtain ⟨⟨hr, hf⟩, -⟩ := hc
  rw [mem]
  rcases hR : okResult (translate cc byteP ⟨false, true, false, true⟩ (BitVec.ofNat 64 i))
    with _ | ⟨pa, u⟩
  · rw [hR] at hr; cases hr
  rw [hR] at hr
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hr
  obtain ⟨rfl, rfl⟩ := hr
  rcases hF : okResult (translate cc byteP ⟨true, false, false, true⟩ (BitVec.ofNat 64 i))
    with _ | ⟨pf, uf⟩
  · rw [hF] at hf; cases hf
  have hb := backed (0x20000 + i) (.inr ⟨by omega, by omega⟩)
  have hpg : byteP (0x20000 + i) = pageByte i := by
    have h32 : (0x20000 + i) / 4096 = 32 := by omega
    have hmod : (0x20000 + i) % 4096 = i := by omega
    simp only [byteP, h32, hmod, ite_true]
  refine ⟨?_, ?_⟩
  · simp only [Option.bind_eq_bind, Option.bind_some, hR, need, applyUpdate]
    rw [show isMMIO (0x20000 + i) = false from hb.2]
    simp only [Bool.not_false, ite_true, Option.bind_some, lookup]
    simp only [(W11.in_ram (0x20000 + i)).mpr (.inr ⟨by omega, by omega⟩), ↓reduceIte, hpg]
  · simp [hF]

/-- `stP` is already a cycle start (`SEE = -1`). -/
theorem seeReset_stP : seeReset stP = stP := by
  have h : stP.regs.bank_Int .SEE = -1 := by decide +kernel
  have e : Register.SEE.set (-1) stP.regs = stP.regs := by
    simp only [Register.SEE, Regs.ref_Int_set]
    rw [← h, IsaWitness.Std.UserView.LocAlg.regmap_set_self]
  unfold seeReset
  rw [e]

private theorem bttB : (match stP.regs.Branchtypetaken with
    | .BranchType_RESET => false | _ => true) = true := by decide +kernel

theorem bttNotReset : IsaWitness.Std.UserView.BttNotReset stP.regs := by
  unfold IsaWitness.Std.UserView.BttNotReset
  have h := bttB
  intro e
  rw [e] at h
  cases h

theorem entryRun : IsaWitness.Release.Export.S3RebuildStart.EntryRun stP :=
  ⟨el, by decide +kernel, by decide +kernel, by decide +kernel, bttNotReset, il⟩

theorem userP : IsaWitness.Release.Export.CycleKeepsUserOk.userP stP := by
  unfold IsaWitness.Release.Export.CycleKeepsUserOk.userP; decide +kernel

theorem emu : ModelEmulatorOff stP := by unfold ModelEmulatorOff; decide +kernel

private theorem regimeB : (match runVal (TranslationRegime EL0) stP with
    | some .Regime_EL20 => true | _ => false) = true := by decide +kernel

theorem regime : runVal (TranslationRegime EL0) stP = some .Regime_EL20 := by
  have h := regimeB
  cases hr : runVal (TranslationRegime EL0) stP with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; cases r <;> first | rfl | cases h
theorem tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get stP.regs) = 1#1 := by decide +kernel
theorem irq : _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get stP.regs) = 0#1 := by decide +kernel

private def goodAlt (alt : Translate.Alt) : Bool :=
  alt.update.isNone && match alt.outcome with
    | .ok pa _ _ _ => pa == 0x20000
    | _ => false

private def isSomeNS : Option SecurityState → Bool
  | some .SS_NonSecure => true
  | _ => false

private theorem eq_of_isSomeNS {o : Option SecurityState} (h : isSomeNS o = true) :
    o = some .SS_NonSecure := by
  rcases o with _ | ss
  · cases h
  · cases ss <;> first | rfl | cases h

private def isIFetch : AccessType → Bool
  | .AccessType_IFETCH => true
  | _ => false

private abbrev Conj (cc : Translate.Cfg) (aa : AccessDescriptor) : Prop :=
  ((translate cc byteP (accessOf aa true) 0#64).alts.all goodAlt = true) ∧
  ((translate cc byteP (accessOf aa true) 0#64).residuals.isEmpty = true) ∧
  (isIFetch aa.acctype = true) ∧
  (runVal (AlignmentEnforced ()) stP = some false) ∧
  (runVal (AArch64_S1Enabled cc.regime aa.acctype) stP = some true) ∧
  (isSomeNS (some aa.ss) = true) ∧
  (isSomeNS (runVal (CurrentSecurityState ()) stP) = true) ∧
  (runVal (AArch64_GenerateDebugExceptions ()) stP = some true ∨ runVal
      (AArch64_GenerateDebugExceptions ()) stP = some false) ∧
  (runVal (HaltOnBreakpointOrWatchpoint ()) stP = some false) ∧
  (_get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get stP.regs) = 0#1) ∧
  (aa.el = EL0) ∧
  (aa.transactional = false ∧ aa.nonfault = false ∧ aa.firstfault = false ∧ aa.ls64 = false ∧
      aa.tagaccess = false ∧ aa.a32lsmd = false) ∧
  Register.SEE.get stP.regs < 0 ∧ featureAt stP.regs .FEAT_LS64 = false

private def check : Option Translate.Cfg → Option AccessDescriptor → Bool
  | some cc, some aa => decide (Conj cc aa)
  | _, _ => false

private theorem checked : check (cfgAt stP 0#64) (ifetchAcc stP) = true := by decide +kernel

private theorem fetchScope {c : Translate.Cfg} {acc : AccessDescriptor}
    (hc : cfgAt stP 0#64 = some c) (h : Conj c acc) :
    InScope stP 0#64 acc c := by
  obtain ⟨_, _, kind, _, onS1, ss, ns, gen, halt, mde, el, plain, _⟩ := h
  have secure : acc.ss = .SS_NonSecure := Option.some.inj (eq_of_isSomeNS ss)
  refine ⟨hc, el, secure, .inr (.inl ?_), plain, onS1, rfl, rfl, chip.aa64el0,
    chip.noAArch32Above, ?_, rfl, ⟨?_, halt⟩, ?_⟩
  · cases e : acc.acctype <;> rw [e] at kind <;> first | rfl | cases kind
  · rw [secure]; exact eq_of_isSomeNS ns
  · rcases gen with g | g
    · exact ⟨true, g, .inr mde⟩
    · exact ⟨false, g, .inr mde⟩
  · intro a ha i hi
    obtain ⟨l, hl, _, bound, _⟩ := chain_reads (layout _ c hc) _ _ a ha
    unfold W11.tbM at bound
    obtain ⟨present, mmio⟩ := backed (a + i) (by omega)
    simpa only [isMMIO, Bool.or_eq_false_iff, beq_eq_false_iff_ne] using And.intro present mmio

/-- The entry's fetch configuration: in scope at the PC, output size below 56 bits. -/
theorem cfg0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc stP = some acc ∧
    Translate.InScope stP stP.regs._PC acc c ∧ c.oaBits < 56 := by
  have h := checked
  cases hc : cfgAt stP 0#64 <;> rw [hc] at h
  · cases h
  rename_i c
  cases ha : ifetchAcc stP <;> rw [ha] at h
  · cases h
  rename_i acc
  have facts : Conj c acc := of_decide_eq_true h
  have h0 : chk 0 (cfgAt stP 0#64) = true := chkAll0
  rw [hc] at h0
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h0
  exact ⟨c, acc, rfl, by rw [pc]; exact fetchScope hc facts, h0.2⟩

theorem code_stP : CodeAtPC stP stP.regs._PC 0x01#8 0x00#8 0x00#8 0xd4#8 := by
  have b0 := readByte 0 (by omega)
  have b1 := readByte 1 (by omega)
  have b2 := readByte 2 (by omega)
  have b3 := readByte 3 (by omega)
  unfold CodeAtPC
  rw [pc, show (0#64 + 1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
    show (0#64 + 2 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
    show (0#64 + 3 : BitVec 64) = BitVec.ofNat 64 3 from rfl]
  exact ⟨by rw [b0.1]; decide, by rw [b1.1]; decide, by rw [b2.1]; decide, by rw [b3.1]; decide,
    b0.2, b1.2, b2.2, b3.2⟩

theorem svc_word : codeWord 0x01#8 0x00#8 0x00#8 0xd4#8 = 0xd4000001#32 := by decide

end B

section S
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
open IsaWitness.Std.Cycle.Proof IsaWitness.Release.Export.CycleKeepsUserOk

/-- The `SVC #0` word's per-word facts at `stP`. -/
theorem next_svc : NextWordFacts IsaWitness.Release.Export.L6Retry.fullInventory stP
    0x01#8 0x00#8 0x00#8 0xd4#8 where
  hcfg := cfg0
  hal := by rw [pc]; decide
  hcode := code_stP
  hcls := by
    rw [svc_word]
    exact ⟨.svc_aarch64_instrs_system_exceptions_runtime_svc, by decide +kernel,
      by decide +kernel⟩
  hldxp := by rw [svc_word]; decide +kernel
  himp := by rw [svc_word]; decide +kernel
  hesb := by rw [svc_word]; decide +kernel
  h357 := by
    rw [svc_word]
    exact ⟨by decide +kernel, (fun h => by cases h), (fun h => by cases h)⟩
  hretry := by
    rw [svc_word]; intro f0 f h0 hab
    have cl : classifyForm 0xd4000001#32 =
        some .svc_aarch64_instrs_system_exceptions_runtime_svc := by
      decide +kernel
    rw [cl] at h0; cases h0
    have above : (match classifyFormAbove
        Form.svc_aarch64_instrs_system_exceptions_runtime_svc.seeIndex
        0xd4000001#32 with
      | some g => (IsaWitness.Release.Export.L6Retry.fullInventory g).isSome
      | none => true) = true := by decide +kernel
    rw [hab] at above; exact above

/-- **The first seal cycle's `Start`** at `stP` (word `SVC #0`). -/
theorem start_stP (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      Start real IsaWitness.Release.Export.L6Retry.fullInventory stP c acc
        (codeWord 0x01#8 0x00#8 0x00#8 0xd4#8) sF :=
  start_of_entry (s := stP) (by rw [seeReset_stP]; exact chip)
    (by rw [seeReset_stP]; exact maintained) (by rw [seeReset_stP]; exact entryRun)
    (by rw [seeReset_stP]; exact cfgScope) (by rw [seeReset_stP]; exact emu)
    (by rw [seeReset_stP]; exact userP) (by rw [seeReset_stP]; exact next_svc)
    (fun h => by rw [seeReset_stP] at h; exact absurd h (by decide +kernel)) (fun _ _ h => h)

end S

/-! ## D2049 joint witnesses (rwcheck C17) -/

/-- `cfgAt_low`'s hypothesis holds (VA 0). -/
theorem cfgAt_low_w : ∃ i : Nat, i < 16 := ⟨0, by decide⟩

/-- `readByte`'s hypothesis holds (VA 0). -/
theorem readByte_w : ∃ i : Nat, i < 16 := ⟨0, by decide⟩

end IsaWitness.Release.Export.W1Seal
