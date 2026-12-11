/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Defs
public import IsaWitness.Std.Cycle.AllForms
public import IsaWitness.Std.Cycle.Proof.S4Fetch
public import IsaWitness.Std.Cycle.Proof.S5EndOfInstr
public import IsaWitness.Std.Cycle.Proof.PilotAddImm
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
public import IsaWitness.Std.Forms.System.PacHint
public import IsaWitness.Std.UserView.Decode.Forms.Internal.PacHintRetry
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Decode.Forms.Internal.PacHintRetry

@[expose] public section

/-!
# Pilot C2: Overlapping-Pair `SEE` Retry Path Through `__TopLevel ()`

Exercises an overlapping form pair from the 28 in `Std.Cycle.AllForms`:
* `Autia.form` (`autia_aarch64_instrs_integer_pac_autia_hint`, mask `0xFFFFFDDF`, value `0xD503219F`, `SEE = 63`)
* `Hint.form` (`hint_aarch64_instrs_system_hints`, mask `0xFFFFF01F`, value `0xD503201F`, `SEE = 104`)

On `Autia.encode ⟨0#1, 1#1⟩ = 0xD50321BF#32` (which matches BOTH forms):
1. First `__DecodeA64` hits `Autia.form` at `SEE = 63` and throws `.error (.User (.Error_See "HINT"))`
   with `SEE` latched to `63`;
2. `__DecodeExecute` catches `IsSEE` and retries `__TryDecodeExecute` at `SEE = 63`;
3. The retried `__DecodeA64` dispatches to `Hint.form` (`decode_hint_aarch64_instrs_system_hints 5#3 1#4`)
   at `SEE = 104`, runs `__ArmCertEndOfDecode ()`, and ends cleanly via `EndOfInstruction ()`
   (which throws `Error_ExceptionTaken ()` with `__BranchTaken = false`);
4. `__InstructionExecute` catches `Error_ExceptionTaken ()` and runs `endOfInstruction` (S5),
   advancing `_PC` by `4` at EL0.

Includes `pilotC2_autiaHint_seeRetry_sat` (full hypothesis-set satisfiability witness) and
`pilotC2_autiaHint_seeRetry` (end-to-end `__TopLevel ()` theorem). Zero new public definitions.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

private abbrev c2Word : BitVec 32 := Autia.encode ⟨0#1, 1#1⟩

/-- `Autia.encode ⟨0#1, 1#1⟩` matches `Autia.form` and overlaps `Hint.form`'s mask/value. -/
theorem pilotC2_overlap_pair :
    matchesForm Autia.form (Autia.encode ⟨0#1, 1#1⟩) = true ∧
    (Autia.encode ⟨0#1, 1#1⟩ &&& Hint.form.mask = Hint.form.value) := by
  unfold matchesForm
  decide

/-! ## Concrete Satisfiability Witness (Witness First) -/

private def c2Entries : List (Nat × BitVec 8) :=
  (List.range 8).map (fun i => (i, byteOf64 0x0000000000002003#64 i)) ++
  (List.range 8).map (fun i => (0x2000 + i, byteOf64 0x0000000000000741#64 i)) ++
  (List.range 4).map (fun i => (0x4000 + i, byteOf32 c2Word i))

private def c2Mem : Std.ExtHashMap Nat (BitVec 8) := insertEntries c2Entries ∅

private theorem memOf_c2Mem :
    memOf (witState c2Mem) = fun a => (lookupEntries c2Entries a).getD 0#8 := by
  funext a
  exact insertEntries_getD c2Entries a

private theorem c2Cfg_isSome : (cfgAt (witState c2Mem) 0x4000#64).isSome = true := by
  decide +kernel

private noncomputable def c2Cfg : Translate.Cfg :=
  (cfgAt (witState c2Mem) 0x4000#64).get c2Cfg_isSome

private theorem c2Cfg_eq : cfgAt (witState c2Mem) 0x4000#64 = some c2Cfg :=
  (Option.some_get c2Cfg_isSome).symm

private theorem c2Acc_isSome : (ifetchAcc (witState c2Mem)).isSome = true := by
  decide +kernel

private noncomputable def c2Acc : AccessDescriptor :=
  (ifetchAcc (witState c2Mem)).get c2Acc_isSome

private theorem c2Acc_eq : ifetchAcc (witState c2Mem) = some c2Acc :=
  (Option.some_get c2Acc_isSome).symm

private theorem c2Access : accessOf c2Acc true = fetchAccess := by
  obtain ⟨a, _, _, rfl, _, access, _, _⟩ := ifetchAcc_run c2Acc_eq
  exact access

private theorem c2Reads :
    (translate c2Cfg (memOf (witState c2Mem)) (accessOf c2Acc true) 0x4000#64).reads =
      [0, 0x2000] := by
  rw [memOf_c2Mem, c2Access]
  decide +kernel

private theorem c2_inScope : InScope (witState c2Mem) 0x4000#64 c2Acc c2Cfg where
  cfg := c2Cfg_eq
  el0 := by decide +kernel
  nonsecure := Option.some.inj (eq_of_isSomeNS (by decide +kernel))
  kind := by
    have fetch := congrArg Access.fetch c2Access
    change (c2Acc.acctype == .AccessType_IFETCH) = true at fetch
    cases kind : c2Acc.acctype
    all_goals first
      | exact Or.inr (Or.inl rfl)
      | (rw [kind] at fetch; cases fetch)
  plain := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  s1on := by decide +kernel
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := witRegs_feat_aa64el0
  noA32 := ⟨witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  curSS := by
    have ns : c2Acc.ss = .SS_NonSecure :=
      Option.some.inj (eq_of_isSomeNS (by decide +kernel))
    rw [ns]
    exact eq_of_isSomeNS (by decide +kernel)
  noSPE := rfl
  debugQuiet := ⟨⟨true, by decide +kernel, Or.inr witRegs_mdscr_mde⟩, by decide +kernel⟩
  descMem := by
    intro a ha i hi
    rw [c2Reads] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;>
    · match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
        refine ⟨?_, by decide +kernel, by decide +kernel⟩
        show ((insertEntries c2Entries ∅).get? _).isSome = true
        rw [insertEntries_get?_empty]
        decide

private theorem c2_fetchScope : FetchScope (witState c2Mem) where
  ready := ⟨rfl, rfl, rfl, by decide, rfl⟩
  softwareStepOff := witRegs_mdscr_ss
  scope := ⟨c2Acc, c2Cfg, c2Acc_eq, c2_inScope⟩

private theorem c2_fetchByte (k : Nat)
    (hcfg : (cfgAt (witState c2Mem) (0x4000#64 + BitVec.ofNat 64 k)).isSome = true)
    (htr : isOkPaNone (0x4000 + k) (okResult (translate
      ((cfgAt (witState c2Mem) (0x4000#64 + BitVec.ofNat 64 k)).get hcfg)
      (fun a => (lookupEntries c2Entries a).getD 0#8)
      fetchAccess (0x4000#64 + BitVec.ofNat 64 k))) = true)
    (hmmio : (!isMMIO (0x4000 + k)) = true) :
    el0FetchByte? (witState c2Mem) (0x4000#64 + BitVec.ofNat 64 k) = lookupEntries c2Entries (0x4000 + k) := by
  unfold el0FetchByte?
  rw [(Option.some_get hcfg).symm, memOf_c2Mem]
  simp only [Bind.bind, Option.bind, eq_of_isOkPaNone htr, Translate.need, hmmio, ite_true, applyUpdate]
  exact insertEntries_get?_empty c2Entries (0x4000 + k)

private theorem c2_wordAtPC : fetchWord? (witState c2Mem) (witState c2Mem).regs._PC = some c2Word := by
  have hb0 : el0FetchByte? (witState c2Mem) 0x4000#64 = lookupEntries c2Entries 0x4000 :=
    c2_fetchByte 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hb1 : el0FetchByte? (witState c2Mem) (0x4000#64 + 1) = lookupEntries c2Entries 0x4001 :=
    c2_fetchByte 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hb2 : el0FetchByte? (witState c2Mem) (0x4000#64 + 2) = lookupEntries c2Entries 0x4002 :=
    c2_fetchByte 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hb3 : el0FetchByte? (witState c2Mem) (0x4000#64 + 3) = lookupEntries c2Entries 0x4003 :=
    c2_fetchByte 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change fetchWord? (witState c2Mem) 0x4000#64 = some c2Word
  unfold fetchWord?
  simp only [hb0, hb1, hb2, hb3]
  decide

private theorem c2_noPendingInt :
    ∃ req s0 s1,
      UserView.cycleDraws (witState c2Mem) = .ok req s0 ∧
      TakePendingInterrupts req s0 = .ok false s1 := by
  have h : witNoPendingIntCheck c2Mem = true := by decide +kernel
  unfold witNoPendingIntCheck at h
  split at h
  · rename_i req s0 h0
    split at h
    · rename_i s1 h1
      exact ⟨req, s0, s1, h0, h1⟩
    · cases h
  · cases h

/-- Satisfiability witness for the full hypothesis set of `pilotC2_autiaHint_seeRetry`. -/
theorem pilotC2_autiaHint_seeRetry_sat :
    ∃ s : State,
      UserReadyCycle s ∧
      Register.Branchtypetaken.get s.regs ≠ BranchType.BranchType_RESET ∧
      FetchScope s ∧
      NonSecureCycle s.regs ∧
      s.regs.PSTATE.BTYPE = 0#2 ∧
      fetchWord? s s.regs._PC = some (Autia.encode ⟨0#1, 1#1⟩) ∧
      (∃ req s0 s1, UserView.cycleDraws s = .ok req s0 ∧ TakePendingInterrupts req s0 = .ok false s1) :=
  ⟨witState c2Mem,
   witState_userReadyCycle c2Mem,
   witRegs_btt,
   c2_fetchScope,
   ((UserView.cycleExecReady_iff _).mp
     (UserView.prefetch_to_exec ((UserView.cyclePreFetchReady_iff _).mpr
       ⟨witState_stepReady c2Mem, c2_fetchScope⟩))).2,
   rfl,
   c2_wordAtPC,
   c2_noPendingInt⟩

/-! ## Pilot C2 Theorem: `SEE` Retry Through `__TopLevel ()` -/

private theorem eod_ok_of_noBti (s : State) (nrw : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) (noBti : s.regs.PSTATE.BTYPE = 0#2) :
    __ArmCertEndOfDecode () s = .ok () s := by
  cases hbti : featureAt s.regs .FEAT_BTI
  · exact eod_off s hbti
  · rw [eod_on_btc s hbti nrw aa64, btc_run s hbti nrw aa64]
    have hbf : btiFault s = false := by
      unfold btiFault
      simp [noBti]
    simp [hbf]

/-- **Pilot C2 (overlapping-pair `SEE` retry through `__TopLevel ()`).**
Single-state hypotheses ONLY (non-vacuous via `pilotC2_autiaHint_seeRetry_sat`).
Chains:
1. `s → s0 → s1 → sPref → sAddr → sFetch` (mapped fetch of `Autia.encode ⟨0#1, 1#1⟩ = 0xD50321BF#32`);
2. `sFetch → sMid` (`userMid`);
3. First `__DecodeA64` on `sMid` hits `Autia.form` (`SEE = 63`) and throws `.Error_See "HINT"` at `sSee`;
4. Retried `__DecodeA64` on `sSee` dispatches to `Hint.form` (`decode_hint_aarch64_instrs_system_hints 5#3 1#4`)
   at `SEE = 104`, runs `__ArmCertEndOfDecode ()` cleanly, and ends via `EndOfInstruction ()` at `sRet`;
5. `endOfInstruction` (S5) runs on `sRet` to produce `t` with `EndOfInstructionPost sRet t`,
   `t.regs._PC = s.regs._PC + 4#64`, `t.regs.PSTATE.EL = 0#2`, and `__TopLevel () s = .ok () t`. -/
theorem pilotC2_autiaHint_seeRetry
    (real : Type) [SailReal real] [SailReal.Laws real]
    (s : State)
    (hready : UserReadyCycle s)
    (hbtt : Register.Branchtypetaken.get s.regs ≠ BranchType.BranchType_RESET)
    (hscope : FetchScope s)
    (_hns : NonSecureCycle s.regs)
    (hnoBti : s.regs.PSTATE.BTYPE = 0#2)
    (hword : fetchWord? s s.regs._PC = some (Autia.encode ⟨0#1, 1#1⟩))
    (hnoPend : ∃ req s0 s1, UserView.cycleDraws s = .ok req s0 ∧ TakePendingInterrupts req s0 = .ok false s1) :
    (∀ err t, (__TopLevel (real := real) () : SailM Unit) s ≠ .error err t) ∧
    ∃ (sMid sSee sRet t : State),
      (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧
      sMid.regs._PC = s.regs._PC ∧
      sSee = { sMid with regs := Register.SEE.set Autia.form.seeIndex sMid.regs } ∧
      (__DecodeA64 (real := real) sMid.regs._PC.toNat (Autia.encode ⟨0#1, 1#1⟩) : SailM Unit) sMid =
        .error (.User (.Error_See "HINT")) sSee ∧
      (__DecodeA64 (real := real) sSee.regs._PC.toNat (Autia.encode ⟨0#1, 1#1⟩) : SailM Unit) sSee =
        decode_hint_aarch64_instrs_system_hints 5#3 1#4
          { sMid with regs := Register.SEE.set Hint.form.seeIndex sMid.regs } ∧
      (__DecodeExecute (real := real) .__A64 (Autia.encode ⟨0#1, 1#1⟩) : SailM Unit) sMid =
        .error (.User (.Error_ExceptionTaken ())) sRet ∧
      sRet.regs = Register.SEE.set Hint.form.seeIndex sMid.regs ∧
      EndOfInstructionPost sRet t ∧
      t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.PSTATE.EL = 0#2 := by
  have hStepInit : StepReady s := userReadyCycle_to_stepReady hready hbtt
  -- 1. Prefix chain: s → s0 → s1 → sPref → sAddr
  obtain ⟨req, drawn, s0, s1, sPref, sAddr, hDraws, hPend, hPref, hAddr,
    hStepAddr, hScopeAddr, hReadyAddr, hPcAddr, hPsAddr, hFiAddr, hScrAddr,
    hItAddr, hSsAddr, _, _, hWordEq⟩ :=
    prefix_chain s hready hbtt hscope hnoPend
  have hNsAddr : NonSecureCycle sAddr.regs :=
    ((UserView.cycleExecReady_iff sAddr).mp (UserView.prefetch_to_exec
      ((UserView.cyclePreFetchReady_iff sAddr).mpr ⟨hStepAddr, hScopeAddr⟩))).2
  have hEndRouting : featureAt sAddr.regs .FEAT_RME = false ∧
      haveEL sAddr.regs EL3 = true ∧
      _get_SCR_EL3_Type_NS (Register.SCR_EL3.get sAddr.regs) = 1#1 := by
    have hEpi := (UserView.cycleEpilogueReady_iff sAddr).mp
      (UserView.exec_to_end ((UserView.cycleExecReady_iff sAddr).mpr ⟨hStepAddr, hNsAddr⟩))
    have hR := (UserView.cycleEndRouting_iff sAddr).mp (hEpi.2 hSsAddr)
    exact ⟨hR.1, hR.2.1, hR.2.2.1⟩
  -- 2. S4 mapped fetch: sAddr → sFetch
  have hWordAddr : fetchWord? sAddr sAddr.regs._PC = some c2Word := by
    rw [hWordEq, hPcAddr]; exact hword
  obtain ⟨sFetch, _, _, _, hFetch, _, _, hFetchRegs, _, _⟩ :=
    s4_fetchInstr_mapped sAddr hScopeAddr c2Word hWordAddr
  have hStepFetch : StepReady sFetch := by
    obtain ⟨t', hF', hSt', _⟩ :=
      CycleExecuteFrames.fetch_success_ready_config sAddr hStepAddr hScopeAddr c2Word hWordAddr
    have hteq : t' = sFetch := (EStateM.Result.ok.inj (hF'.symm.trans hFetch)).2
    exact hteq ▸ hSt'
  have hReadyFetch : UserReadyCycle sFetch := by
    have h32 : sFetch.regs.bank_BitVec_32 = sAddr.regs.bank_BitVec_32 := by rw [hFetchRegs]; rfl
    have h64 : sFetch.regs.bank_BitVec_64 = sAddr.regs.bank_BitVec_64 := by rw [hFetchRegs]; rfl
    have hInt : sFetch.regs.bank_Int = sAddr.regs.bank_Int := by rw [hFetchRegs]; rfl
    have hFi : sFetch.regs.FeatureImpl = sAddr.regs.FeatureImpl := by rw [hFetchRegs]; rfl
    have hTs : sFetch.regs.TSTATE = sAddr.regs.TSTATE := by rw [hFetchRegs]; rfl
    have hSpe : sFetch.regs.bank_Bool .SPESampleInFlight = sAddr.regs.bank_Bool .SPESampleInFlight := by
      rw [hFetchRegs]; simp [fetchRegs, Register.InGuardedPage, Register.__InstructionStep,
        Register.BTypeCompatible, Regs.ref_Bool, RegMap.set]
    have hKerFetch : KernelMaintainedCfg sFetch.regs := by
      refine ⟨?_, ?_, mair_congr hFi (by rw [h64]) (by rw [h64]) (by rw [h64]) hReadyAddr.cfg.software.mair,
        EL0E0pd1.congr64 hFi h64 (by rw [h32]) hReadyAddr.cfg.software.e0pd1⟩
      · intro a ha
        have hold := hReadyAddr.cfg.software.atoms a ha
        simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simpa [Atom.holds, h32, h64, hSpe] using hold
      · rcases hReadyAddr.cfg.software.edscrNonDebug with h1 | h2
        · exact Or.inl (by simpa [Atom.holds, h32] using h1)
        · exact Or.inr (by simpa [Atom.holds, h32] using h2)
    exact {
      el0 := hStepFetch.user.el0
      aarch64 := hStepFetch.user.aarch64
      aa64el0 := hStepFetch.user.aa64el0
      noAArch32Above := hStepFetch.user.noAArch32Above
      implementationParameters := by
        have hfeat : ∀ f, featureAt sFetch.regs f = featureAt sAddr.regs f := fun f => by simp [featureAt, hFi]
        have hsve : sFetch.regs.bank_Int .__max_implemented_sveveclen = sAddr.regs.bank_Int .__max_implemented_sveveclen :=
          congrFun hInt .__max_implemented_sveveclen
        have hsme : sFetch.regs.bank_Int .__max_implemented_smeveclen = sAddr.regs.bank_Int .__max_implemented_smeveclen :=
          congrFun hInt .__max_implemented_smeveclen
        simpa [ImplementationParametersWellFormed, maximumNonStreamingVectorLength,
          Register.__max_implemented_sveveclen, Register.__max_implemented_smeveclen,
          Regs.ref_Int, hsve, hsme, hfeat] using hReadyAddr.implementationParameters
      securityEncoding := hStepFetch.user.securityEncoding
      census := censusReady_of_fields hFi hInt (by rw [h64]) (by rw [h64]) (by rw [h64])
        (by rw [h64]) (by rw [h64]) (by rw [h64]) (by rw [h64]) (by rw [h64]) (by rw [h64])
        (by rw [h64]) (by rw [h64]) (by rw [h64]) (by rw [h64]) hReadyAddr.census
      seeClean := by rw [show Register.SEE.get sFetch.regs = Register.SEE.get sAddr.regs from by rw [hFetchRegs]; rfl]; exact hReadyAddr.seeClean
      noTx := by
        have hfeat : featureAt sFetch.regs .FEAT_TME = featureAt sAddr.regs .FEAT_TME := by simp [featureAt, hFi]
        rw [hfeat, hTs]; exact hReadyAddr.noTx
      cfg := {
        software := hKerFetch
        debugOff := hStepFetch.off
        catchQuiet := by unfold Exception.CatchQuiet; rw [h64]; exact hReadyAddr.cfg.catchQuiet
        cycleReady := hStepFetch.cycle
      }
    }
  -- 3. userMid: sFetch → sMid
  have hItFetch : Register.ShouldAdvanceIT.get sFetch.regs = false := by rw [hFetchRegs]; exact hItAddr
  have hSsFetch : Register.ShouldAdvanceSS.get sFetch.regs = true := by rw [hFetchRegs]; exact hSsAddr
  obtain ⟨sMid, hMid, hStepMid, hReadyMid, hPcMid, hPsMid, hFiMid, hScrMid,
    hEncMid, hBtMid, hItMid, hSsMid⟩ :=
    userMid_chain sFetch c2Word hStepFetch hReadyFetch hItFetch hSsFetch
  have hPcFetch : sFetch.regs._PC = sAddr.regs._PC := by rw [hFetchRegs]; rfl
  have hPsFetch : sFetch.regs.PSTATE = sAddr.regs.PSTATE := by rw [hFetchRegs]; rfl
  have hFiFetch : sFetch.regs.FeatureImpl = sAddr.regs.FeatureImpl := by rw [hFetchRegs]; rfl
  have hScrFetch : sFetch.regs.bank_BitVec_64 .SCR_EL3 = sAddr.regs.bank_BitVec_64 .SCR_EL3 := by rw [hFetchRegs]; rfl
  have hPcMidS : sMid.regs._PC = s.regs._PC := hPcMid.trans (hPcFetch.trans hPcAddr)
  have hNoBtiMid : sMid.regs.PSTATE.BTYPE = 0#2 := by
    rw [hPsMid, hPsFetch, hPsAddr]; exact hnoBti
  -- 4. SEE retry path through __DecodeExecute (PacHintRetry.autiaAlias_exact)
  have hAutiaReady : UserReady Autia.form sMid := {
    el0 := hReadyMid.el0
    aarch64 := hReadyMid.aarch64
    aa64el0 := hReadyMid.aa64el0
    seeLt := by
      have hsee : Register.SEE.get sMid.regs < 0 := hReadyMid.seeClean
      have hidx : (Autia.form.seeIndex : Int) = 63 := rfl
      omega
    seeGe := fun _ hf => by cases hf
    noAArch32Above := hReadyMid.noAArch32Above
    implementationParameters := hReadyMid.implementationParameters
    securityEncoding := hReadyMid.securityEncoding
    census := hReadyMid.census
  }
  let sSee : State := { sMid with regs := Register.SEE.set Autia.form.seeIndex sMid.regs }
  have hFirstSee :
      (__DecodeA64 (real := real) sMid.regs._PC.toNat c2Word : SailM Unit) sMid =
        .error (.User (.Error_See "HINT")) sSee :=
    Autia.decode_eq (featureAt sMid.regs .FEAT_BTI) real ⟨0#1, 1#1⟩ sMid.regs._PC.toNat sMid hAutiaReady rfl
  have hRetryHint :
      (__DecodeA64 (real := real) sSee.regs._PC.toNat c2Word : SailM Unit) sSee =
        decode_hint_aarch64_instrs_system_hints 5#3 1#4
          { sMid with regs := Register.SEE.set Hint.form.seeIndex sMid.regs } :=
    autiaAlias_dispatch sMid
  let sRet : State := BtiStep.bumpsState [4018] { sMid with regs := Register.SEE.set Hint.form.seeIndex sMid.regs }
  have hRetRegs : sRet.regs = Register.SEE.set Hint.form.seeIndex sMid.regs := rfl
  have hEodRet : __ArmCertEndOfDecode () sRet = .ok () sRet :=
    eod_ok_of_noBti sRet
      (by rw [hRetRegs]; exact hStepMid.user.aarch64)
      (by
        have hfi : sRet.regs.FeatureImpl = sMid.regs.FeatureImpl := by rw [hRetRegs]; rfl
        simp [featureAt, hfi]; exact hStepMid.user.aa64el0)
      (by rw [hRetRegs]; exact hNoBtiMid)
  have hDecExec :
      (__DecodeExecute (real := real) .__A64 c2Word : SailM Unit) sMid =
        .error (.User (.Error_ExceptionTaken ())) sRet := by
    rw [autiaAlias_exact sMid hAutiaReady hStepMid.off]
    change (EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ())) sRet = _
    simp only [EStateM.bind, hEodRet]
    rfl
  -- 5. S5 endOfInstruction on sRet → t
  have hStepRet : StepReady sRet := by
    have hExecMid : CycleExecReady sMid :=
      (UserView.cycleExecReady_iff sMid).mpr ⟨hStepMid,
        UserView.nonSecure_of_config (Prod.ext (hFiMid.trans hFiFetch) (hScrMid.trans hScrFetch)) hNsAddr⟩
    have hExecSee := UserView.cycleExecReady_see sMid Hint.form.seeIndex hExecMid
    have hStepSee : StepReady { sMid with regs := Register.SEE.set Hint.form.seeIndex sMid.regs } :=
      ((UserView.cycleExecReady_iff _).mp hExecSee).1
    exact stepReady_of_same (s := { sMid with regs := Register.SEE.set Hint.form.seeIndex sMid.regs }) (t := sRet) ⟨rfl, rfl, rfl, rfl⟩ hStepSee
  have hCfgRet : Cfg sRet := {
    software := by
      have h32 : sRet.regs.bank_BitVec_32 = sMid.regs.bank_BitVec_32 := by rw [hRetRegs]; rfl
      have h64 : sRet.regs.bank_BitVec_64 = sMid.regs.bank_BitVec_64 := by rw [hRetRegs]; rfl
      have hbool : sRet.regs.bank_Bool = sMid.regs.bank_Bool := by rw [hRetRegs]; rfl
      have hfi : sRet.regs.FeatureImpl = sMid.regs.FeatureImpl := by rw [hRetRegs]; rfl
      refine ⟨?_, ?_, mair_congr hfi (by rw [h64]) (by rw [h64]) (by rw [h64]) hReadyMid.cfg.software.mair,
        EL0E0pd1.congr64 hfi h64 (by rw [h32]) hReadyMid.cfg.software.e0pd1⟩
      · intro a ha
        have hold := hReadyMid.cfg.software.atoms a ha
        simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simpa [Atom.holds, h32, h64, hbool] using hold
      · rcases hReadyMid.cfg.software.edscrNonDebug with h1 | h2
        · exact Or.inl (by simpa [Atom.holds, h32] using h1)
        · exact Or.inr (by simpa [Atom.holds, h32] using h2)
    debugOff := hStepRet.off
    catchQuiet := by
      have h64 : sRet.regs.bank_BitVec_64 = sMid.regs.bank_BitVec_64 := by rw [hRetRegs]; rfl
      unfold Exception.CatchQuiet; rw [h64]; exact hReadyMid.cfg.catchQuiet
    cycleReady := hStepRet.cycle
  }
  have hFiEq : sRet.regs.FeatureImpl = sAddr.regs.FeatureImpl :=
    (by rw [hRetRegs]; rfl : sRet.regs.FeatureImpl = sMid.regs.FeatureImpl).trans (hFiMid.trans hFiFetch)
  have hScrEq : sRet.regs.bank_BitVec_64 .SCR_EL3 = sAddr.regs.bank_BitVec_64 .SCR_EL3 :=
    (by rw [hRetRegs]; rfl : sRet.regs.bank_BitVec_64 .SCR_EL3 = sMid.regs.bank_BitVec_64 .SCR_EL3).trans
      (hScrMid.trans hScrFetch)
  have hFeatRet : ∀ f, featureAt sRet.regs f = featureAt sAddr.regs f := fun f => by simp [featureAt, hFiEq]
  have hEoiSS : Register.ShouldAdvanceSS.get sRet.regs = true →
      featureAt sRet.regs .FEAT_RME = false ∧
      haveEL sRet.regs EL3 = true ∧
      _get_SCR_EL3_Type_NS (Register.SCR_EL3.get sRet.regs) = 1#1 ∧
      noAArch32Above sRet.regs ∧
      featureAt sRet.regs .FEAT_AA64EL0 = true := fun _ =>
    ⟨by rw [hFeatRet]; exact hEndRouting.1,
     by simpa [haveEL, hFeatRet] using hEndRouting.2.1,
     by simpa [Register.SCR_EL3, Regs.ref_BitVec_64, hScrEq] using hEndRouting.2.2,
     hStepRet.user.noAArch32Above,
     hStepRet.user.aa64el0⟩
  obtain ⟨t, hEoi, hEoiPost⟩ := s5_endOfInstruction sRet hCfgRet
    hStepRet.user.el0
    hStepRet.user.aarch64
    (by rw [hRetRegs]; exact hEncMid)
    (by rw [hRetRegs]; exact hItMid)
    hEoiSS
  -- 6. Assemble __TopLevel () s = .ok () t
  have hTop : (__TopLevel (real := real) () : SailM Unit) s = .ok () t := by
    have hEq := UserView.topLevel_userBody (real := real) UserView.cycleSplit UserView.userStep s hStepInit.off
    rw [hEq]
    have hBtt1 : s1.regs.Branchtypetaken ≠ BranchType.BranchType_RESET := by
      have hSame1 := takePending_false_same hStepInit.user.aarch64 (cycleDraws_state hDraws ▸ hPend)
      rw [hSame1.1]; exact hbtt
    have hBttBeq : (BEq.beq s1.regs.Branchtypetaken BranchType.BranchType_RESET) = false := by
      cases hb : s1.regs.Branchtypetaken <;> first | rfl | exact absurd hb hBtt1
    have hBody : UserView.userBody (real := real) s1 = .ok () t := by
      unfold UserView.userBody
      simp only [bind, EStateM.bind, hPref, PreSail.sailTryCatch, sailTryCatch,
        EStateM.tryCatch, hAddr, hFetch, hMid, hDecExec]
      change endOfInstruction sRet = .ok () t
      exact hEoi
    simp only [bind, EStateM.bind, hDraws, PreSail.sailTryCatch, sailTryCatch,
      EStateM.tryCatch, hPend, Bool.not_false, ↓reduceIte,
      PreSail.readReg_apply, Register.Branchtypetaken, hBttBeq, Bool.false_eq_true, hBody]
  have hPcRet : sRet.regs._PC = s.regs._PC := by rw [hRetRegs]; exact hPcMidS
  have hBtRet : Register.__BranchTaken.get sRet.regs = false := by rw [hRetRegs]; exact hBtMid
  have hPcFinal : t.regs._PC = s.regs._PC + 4#64 := by
    have hp := hEoiPost.pcAdvance
    simp only [hBtRet, Bool.false_eq_true, ↓reduceIte, hPcRet] at hp
    exact hp
  have hElFinal : t.regs.PSTATE.EL = 0#2 :=
    hEoiPost.elPreserved.trans hStepRet.user.el0
  exact ⟨(fun err t' hErr => by rw [hTop] at hErr; cases hErr),
    ⟨sMid, sSee, sRet, t, hTop, hPcMidS, rfl, hFirstSee, hRetryHint, hDecExec, hRetRegs,
      hEoiPost, hPcFinal, hElFinal⟩⟩


end IsaWitness.Std.Cycle.Proof
