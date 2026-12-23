/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.SeeRetry
public import IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
public import IsaWitness.Cycle.Proof.S3V2.SeeRetryAboveCert
public import IsaWitness.Cycle.Proof.S7Sound
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Run
public import IsaWitness.ModelIface.Step.Interface.SeeRetryDecode
import IsaWitness.Base.Tools.HostRegime

public noncomputable section

/-!
# Generic arms (a), (b), (c) for `s3_partSeeRetryV2_proved` (D1009)
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.S3V2.SeeRetry
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Cycle.Proof.S3V2.SeeAboveCert
set_option autoImplicit false

namespace IsaWitness.Cycle.Proof.S3V2.SeeRetryArms

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hRun : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts]
  [hSD : IsaWitness.ModelIface.Step.SeeRetryDecode.Facts]

private theorem halted_of_off' {s : State} (hoff : Debug.Off s) :
    Halted () s = .ok false s := by
  obtain ⟨w, hw, _, _, hst⟩ := hoff.noHalt.edscr
  obtain ⟨u, hred, _⟩ := hw s ⟨rfl, rfl, rfl, rfl⟩
  have hweq : w = IsaWitness.Std.Exception.edscrB s.regs :=
    (EStateM.Result.ok.inj (hred.symm.trans (hRun.edscr_read_run s))).1
  subst hweq
  have hhb : IsaWitness.Std.Exception.haltedB s.regs = false := by
    unfold IsaWitness.Std.Exception.haltedB
    rcases hst with h1 | h1 <;> simp [h1]
  rw [hRun.halted_run s, hhb]

theorem userReady_sameRegs {f : Form} {s t : State} (h : t.regs = s.regs) (u : UserReady f s) :
    UserReady f t := by
  rcases u with ⟨a, b, c, d, e, g, i, j, k⟩
  exact ⟨h ▸ a, h ▸ b, h ▸ c, h ▸ d, h ▸ e, h ▸ g, h ▸ i, h ▸ j, h ▸ k⟩

private theorem seeSet_frames (k : Int) : Footprint.Frames [.bInt .SEE] (Register.SEE.set k) :=
  fun r => by
    simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
      Register.SEE, Regs.ref_Int, Regs.ref_Int_set]
    have h : (r.bank_Int.set .SEE k).set .SEE (r.bank_Int .SEE) = r.bank_Int := by
      funext x; by_cases hx : x = .SEE <;> simp [RegMap.set, hx]
    rw [h]

private theorem debugOff_sameRegs {s t : State} (h : t.regs = s.regs) (hm : t.mem = s.mem)
    (ht : t.tags = s.tags) (he : t.events = s.events) (hoff : Debug.Off s) : Debug.Off t := by
  have ans : ∀ {α : Type} {p : SailM α} {v : α}, Debug.Answers p s v → Debug.Answers p t v := by
    intro α p v ha u hu
    exact ha u ⟨hu.1.trans h, hu.2.1.trans hm, hu.2.2.1.trans ht, hu.2.2.2.trans he⟩
  exact ⟨by rw [h]; exact hoff.mdscr,
    ⟨let ⟨w, hw, hde, tda, hst⟩ := hoff.noHalt.edscr; ⟨w, ans hw, hde, tda, hst⟩,
     ans hoff.noHalt.edeccr, by rw [h]; exact hoff.noHalt.edecr⟩,
    ans hoff.speOff, by rw [h]; exact hoff.speIdle, by rw [h]; exact ans hoff.brbeOff⟩

private theorem bumpsState_same (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).regs = s.regs ∧
    (BtiStep.bumpsState ks s).mem = s.mem ∧
    (BtiStep.bumpsState ks s).tags = s.tags ∧
    (BtiStep.bumpsState ks s).events = s.events := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons k ks ih => exact ih (bumpState k s)

theorem bumpsState_withRegs (ks : List Nat) (s : State) (r : Regs) :
    BtiStep.bumpsState ks { s with regs := r } = { BtiStep.bumpsState ks s with regs := r } := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

private theorem seeSet_userReady {f0 f1 : Form} {s : State} (k : Int) (hU : UserReady f0 s)
    (hLt : k < f1.seeIndex) (hGe : ∀ fl, f1.seeFloor = some fl → fl ≤ k) :
    UserReady f1 { s with regs := Register.SEE.set k s.regs } := by
  have hSee : Register.SEE.get (Register.SEE.set k s.regs) = k := by
    simp [Register.SEE, Regs.ref_Int, RegMap.set]
  have hInt : ∀ bk : Bank_Int, bk ≠ .SEE →
      (Register.SEE.set k s.regs).bank_Int bk = s.regs.bank_Int bk := fun bk hne => by
    simp [Register.SEE, Regs.ref_Int, RegMap.set, hne]
  have hfeat : ∀ f, featureAt (Register.SEE.set k s.regs) f = featureAt s.regs f := fun _ => rfl
  have h64 : ∀ bk, (Register.SEE.set k s.regs).bank_BitVec_64 bk = s.regs.bank_BitVec_64 bk :=
    fun _ => rfl
  have hImpl : ImplementationParametersWellFormed (Register.SEE.set k s.regs) := by
    have hi := hU.implementationParameters
    unfold ImplementationParametersWellFormed maximumNonStreamingVectorLength at hi ⊢
    have h1 : Register.__max_implemented_sveveclen.get (Register.SEE.set k s.regs) =
        Register.__max_implemented_sveveclen.get s.regs :=
      hInt .__max_implemented_sveveclen (by decide)
    have h2 : Register.__max_implemented_smeveclen.get (Register.SEE.set k s.regs) =
        Register.__max_implemented_smeveclen.get s.regs :=
      hInt .__max_implemented_smeveclen (by decide)
    simpa only [hfeat, h1, h2] using hi
  have hCensus : CensusReady (Register.SEE.set k s.regs) := by
    have hc := hU.census
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
    · have ⟨hd1, hd2, hd3⟩ := hc.debugResources
      have h1 := hInt .NUM_BREAKPOINTS (by decide)
      have h2 := hInt .__num_ctx_breakpoints (by decide)
      have h3 := hInt .NUM_WATCHPOINTS (by decide)
      refine ⟨?_, ?_, ?_⟩
      · change DebugCountOk (debugCountLimit s.regs)
          ((Register.SEE.set k s.regs).bank_Int .NUM_BREAKPOINTS)
        rw [h1]; exact hd1
      · change DebugCountOk (debugCountLimit s.regs)
          ((Register.SEE.set k s.regs).bank_Int .NUM_WATCHPOINTS)
        rw [h3]; exact hd2
      · change (Register.SEE.set k s.regs).bank_Int .__num_ctx_breakpoints = -1 ∨
          (1 ≤ (Register.SEE.set k s.regs).bank_Int .__num_ctx_breakpoints ∧
            (Register.SEE.set k s.regs).bank_Int .__num_ctx_breakpoints ≤
              if (Register.SEE.set k s.regs).bank_Int .NUM_BREAKPOINTS = -1 then 2
              else (Register.SEE.set k s.regs).bank_Int .NUM_BREAKPOINTS)
        rw [h2, h1]; exact hd3
    · have hd := hc.pmuCounters
      have h1 := hInt .NUM_PMU_COUNTERS (by decide)
      unfold PmuCountersWellFormed at hd ⊢
      change 0 ≤ (Register.SEE.set k s.regs).bank_Int .NUM_PMU_COUNTERS ∧
        (Register.SEE.set k s.regs).bank_Int .NUM_PMU_COUNTERS ≤ 31
      rw [h1]; exact hd
    · have hd := hc.paMax
      have h1 := hInt .__supported_pa_size (by decide)
      unfold PAMaxWellFormed at hd ⊢
      change (Register.SEE.set k s.regs).bank_Int .__supported_pa_size ∈ _
      rw [h1]; exact hd
    · exact hc.zeroBlock
    · exact hc.brbeRecords
    · exact hc.rmeDependencies
    · exact hc.encoding.res0Walk
    · exact hc.encoding.mairEncodings.congr rfl rfl rfl rfl rfl rfl
    · exact hc.encoding.gptConfig
    · exact hc.encoding.realmEL2
  exact {
    el0 := hU.el0, aarch64 := hU.aarch64, aa64el0 := hU.aa64el0,
    seeLt := by rw [hSee]; exact hLt,
    seeGe := fun fl hfl => by rw [hSee]; exact hGe fl hfl,
    noAArch32Above := hU.noAArch32Above,
    implementationParameters := hImpl,
    securityEncoding := hU.securityEncoding,
    census := hCensus }

private theorem userCtx_sameRegs {s t : State} (hr : t.regs = s.regs) (u : Debug.UserCtx s) :
    Debug.UserCtx t := by
  rcases u with ⟨a, b, c, d, e, f⟩
  exact ⟨hr ▸ a, hr ▸ b, hr ▸ c, hr ▸ d, hr ▸ e, hr ▸ f⟩

private theorem seeSet_cycleExecReady (hOff : SeeFramesDebugOff) {s : State} (k : Int)
    (hE : CycleExecReady s) :
    CycleExecReady { s with regs := Register.SEE.set k s.regs } := by
  have hInt : ∀ bk : Bank_Int, bk ≠ .SEE →
      (Register.SEE.set k s.regs).bank_Int bk = s.regs.bank_Int bk := fun bk hne => by
    simp [Register.SEE, Regs.ref_Int, RegMap.set, hne]
  have hPmu : PmuCountersWellFormed (Register.SEE.set k s.regs) := by
    have hd := hE.1.user.pmuCounters
    have h1 := hInt .NUM_PMU_COUNTERS (by decide)
    unfold PmuCountersWellFormed at hd ⊢
    change 0 ≤ (Register.SEE.set k s.regs).bank_Int .NUM_PMU_COUNTERS ∧
      (Register.SEE.set k s.regs).bank_Int .NUM_PMU_COUNTERS ≤ 31
    rw [h1]; exact hd
  have hU1 : Debug.UserCtx { s with regs := Register.SEE.set k s.regs } :=
    { hE.1.user with pmuCounters := hPmu }
  exact ⟨⟨hOff.keeps s (Register.SEE.set k) (seeSet_frames k) hE.1.off,
    hU1, { hE.1.cycle with }, hE.1.btt⟩, hE.2⟩

/-- The state after a SEE raise keeps the readiness facts of the pre-decode state. -/
theorem retry_state (hOff : SeeFramesDebugOff) {f0 : Form} {sX : State} (k : Int) (ks : List Nat)
    (hU : UserReady f0 sX) (hE : CycleExecReady sX) (hM : Mem.Store.MemPremises sX) :
    Register.SEE.get (BtiStep.bumpsState ks { sX with regs := Register.SEE.set k sX.regs }).regs =
      k ∧
    Halted () (BtiStep.bumpsState ks { sX with regs := Register.SEE.set k sX.regs }) =
      .ok false (BtiStep.bumpsState ks { sX with regs := Register.SEE.set k sX.regs }) ∧
    CycleExecReady (BtiStep.bumpsState ks { sX with regs := Register.SEE.set k sX.regs }) ∧
    Mem.Store.MemPremises (BtiStep.bumpsState ks { sX with regs := Register.SEE.set k sX.regs }) ∧
    ∀ f1 : Form, k < f1.seeIndex → (∀ fl, f1.seeFloor = some fl → fl ≤ k) →
      UserReady f1 (BtiStep.bumpsState ks { sX with regs := Register.SEE.set k sX.regs }) := by
  let s1 : State := { sX with regs := Register.SEE.set k sX.regs }
  obtain ⟨hr, hm, ht, he⟩ := bumpsState_same ks s1
  have hE1 : CycleExecReady s1 := seeSet_cycleExecReady hOff k hE
  have hEb : CycleExecReady (BtiStep.bumpsState ks s1) :=
    ⟨⟨debugOff_sameRegs hr hm ht he hE1.1.off, userCtx_sameRegs hr hE1.1.user,
      hr ▸ hE1.1.cycle, hr ▸ hE1.1.btt⟩, hr ▸ hE1.2⟩
  refine ⟨?_, halted_of_off' hEb.1.off, hEb,
    hSD.memPremises_seeSet sX k ks hU.el0 hU.noAArch32Above hU.securityEncoding hM,
    fun f1 hLt hGe => userReady_sameRegs hr (seeSet_userReady k hU hLt hGe)⟩
  rw [hr]; simp [s1, Register.SEE, Regs.ref_Int, RegMap.set]

theorem classifyAbove_of_form {inv : InventoryWitnesses} {k : Int} {w : BitVec 32} {g : Form}
    (hg : classifyFormAbove k w = some g) (hW : (inv g).isSome) :
    ∃ d : DecodedForm inv, classifyAbove inv k w = some d ∧ d.form = g := by
  have hp := List.find?_some hg
  simp only [Bool.and_eq_true, decide_eq_true_eq, matchesForm, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hp
  obtain ⟨-, hmask, hres⟩ := hp
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 hW
  unfold classifyAbove
  split
  · rename_i h; rw [hg] at h; cases h
  · rename_i f hf
    rw [hg] at hf
    cases hf
    split
    · rename_i h; rw [hW] at h; cases h
    · split
      · exact ⟨_, rfl, rfl⟩
      · rename_i hn; exact absurd ⟨hmask, hres⟩ hn

theorem classifyAbove_none {inv : InventoryWitnesses} {k : Int} {w : BitVec 32}
    (h : classifyFormAbove k w = none) : classifyAbove inv k w = none := by
  unfold classifyAbove; rw [h]

theorem step_lawful {form : Form} (W : FormWitness form) : StepTheoremLawful W.spec := by
  have h := W.step
  unfold FormSpec.Step at h
  split at h
  · exact h
  · intro c hc real _ _ x pc s hU hctx
    exact h c hc real x pc s hU hctx

theorem armA (real : Type) [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {k : Int} {w : BitVec 32} {g : Form} {s1 : State}
    (hg : classifyFormAbove k w = some g) (hfloor : ∀ fl, g.seeFloor = some fl → fl ≤ k)
    (hW : (inv g).isSome) (hSee : Register.SEE.get s1.regs = k)
    (hHalt : Halted () s1 = .ok false s1) (hE : CycleExecReady s1)
    (hM : Mem.Store.MemPremises s1)
    (hReady : ∀ f1 : Form, k < f1.seeIndex → (∀ fl, f1.seeFloor = some fl → fl ≤ k) →
      UserReady f1 s1)
    (hNS : ∀ W : FormWitness g, inv g = some W → ∀ cs ∈ W.spec.cases, ∀ x,
      W.spec.encode x = w → ∀ e t, (cs.prog real x).run s1 = .error (.User e) t →
        IsSEE e = false) :
    RetryOutcome real inv w s1 := by
  obtain ⟨d, hd, hdf⟩ := classifyAbove_of_form (inv := inv) hg hW
  have hLt : k < g.seeIndex := by
    have hp := List.find?_some hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.1
  have hU : UserReady d.form s1 := hdf ▸ hReady g hLt hfloor
  obtain ⟨cs, hcs, hctx⟩ := d.witness.spec.covers s1 hU
  have henc : d.witness.spec.encode d.fields = w := by
    unfold classifyAbove at hd
    split at hd
    · cases hd
    · split at hd
      · cases hd
      · rename_i W _
        split at hd
        · rename_i hm
          injection hd with hdeq; subst hdeq
          exact Classical.choose_spec (W.spec.encode_onto w hm.1 hm.2)
        · cases hd
  refine Or.inl ⟨d, cs, hSee ▸ hd, hcs, hctx, hU, hHalt, hE, hM, ?_, ?_⟩
  · rw [← henc]
    exact step_lawful d.witness cs hcs real d.fields _ s1 hU hctx
  · obtain ⟨f, W, hinv, x⟩ := d
    simp only at hdf; subst hdf
    exact hNS W hinv cs hcs x henc

theorem armA_cert (real : Type) [SailReal real] [SailReal.Laws real]
    {canon inv : InventoryWitnesses} [hNR : NonRaiserNoSee canon]
    (hOff : SeeFramesDebugOff)
    (hDS_canon : ∀ (f : Form) (W : FormWitness f), canon f = some W →
      ∀ (c : Case W.spec.Fields), c ∈ W.spec.cases → ∀ x, (c.prog real x).DrawsSafe)
    {sX : State} {k : Int} {w : BitVec 32} {f0 : Form}
    (C : RetryCtx canon inv sX k w f0) (ks : List Nat) {M V : BitVec 32}
    (tgt : Int) (cube : w &&& M = V) (cert : certTarget k M V tgt = true)
    (notRaiser : (seeRaiserForms.all fun f => f.seeIndex != tgt) = true) :
    RetryOutcome real inv w
      (BtiStep.bumpsState ks { sX with regs := Register.SEE.set k sX.regs }) := by
  obtain ⟨g, hg, hidx, hfl⟩ := classifyFormAbove_target_of_cert cube cert
  obtain ⟨hS, hHalt, hE, hM, hReady⟩ := retry_state hOff k ks C.ready C.exec C.mem
  refine armA real hg hfl (C.retry g hg) hS hHalt hE hM hReady ?_
  intro W hW cs hcs x _ e t hrun
  have hC := C.canonSub g W hW
  exact hNR.noSee real g W hC (notRaiser_of_seeIndex hidx notRaiser) _ cs hcs x e t
    (hDS_canon g W hC cs hcs x) hrun

theorem armB (real : Type) [SailReal real] {inv : InventoryWitnesses} {k : Int} {w : BitVec 32}
    {s1 : State} (hnone : classifyFormAbove k w = none) (hSee : Register.SEE.get s1.regs = k)
    (hHalt : Halted () s1 = .ok false s1) (hE : CycleExecReady s1)
    (hM : Mem.Store.MemPremises s1)
    (hdec : (__DecodeA64 (real := real) (BitVec.toNat s1.regs._PC) w : SailM Unit) s1 =
      ((do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())) : SailM Unit) s1) :
    RetryOutcome real inv w s1 :=
  Or.inr (Or.inl ⟨hSee ▸ classifyAbove_none hnone, hHalt, hE, hM, hdec⟩)

theorem armC_autia (real : Type) [SailReal real] (sX : State) (ks : List Nat) :
    (__DecodeA64 (real := real)
        (BitVec.toNat
          (BtiStep.bumpsState ks { sX with regs := Register.SEE.set 63 sX.regs }).regs._PC)
        0xD50321BF#32 : SailM Unit)
        (BtiStep.bumpsState ks { sX with regs := Register.SEE.set 63 sX.regs }) =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ())
        (BtiStep.bumpsState [4018]
          { (BtiStep.bumpsState ks { sX with regs := Register.SEE.set 63 sX.regs }) with
            regs := Register.SEE.set 104
              (BtiStep.bumpsState ks { sX with regs := Register.SEE.set 63 sX.regs }).regs }) := by
  rw [bumpsState_withRegs, ← hMF.Model_BtiStep.bumpsState_regs ks sX]
  generalize BtiStep.bumpsState ks sX = t
  have hsee : Register.SEE.set 104 (Register.SEE.set 63 t.regs) = Register.SEE.set 104 t.regs := by
    simp only [Register.SEE, Regs.ref_Int_set, RegMap.set_set_same]
  have hpc : (Register.SEE.set 63 t.regs)._PC = t.regs._PC := rfl
  rw [hpc, hsee]
  exact hSD.armC_autia_decode t

theorem armC_autib (real : Type) [SailReal real] (sX : State) (ks : List Nat) :
    (__DecodeA64 (real := real)
        (BitVec.toNat
          (BtiStep.bumpsState ks { sX with regs := Register.SEE.set 65 sX.regs }).regs._PC)
        0xD50321FF#32 : SailM Unit)
        (BtiStep.bumpsState ks { sX with regs := Register.SEE.set 65 sX.regs }) =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ())
        (BtiStep.bumpsState [4018]
          { (BtiStep.bumpsState ks { sX with regs := Register.SEE.set 65 sX.regs }) with
            regs := Register.SEE.set 104
              (BtiStep.bumpsState ks { sX with regs := Register.SEE.set 65 sX.regs }).regs }) := by
  rw [bumpsState_withRegs, ← hMF.Model_BtiStep.bumpsState_regs ks sX]
  generalize BtiStep.bumpsState ks sX = t
  have hsee : Register.SEE.set 104 (Register.SEE.set 65 t.regs) = Register.SEE.set 104 t.regs := by
    simp only [Register.SEE, Regs.ref_Int_set, RegMap.set_set_same]
  have hpc : (Register.SEE.set 65 t.regs)._PC = t.regs._PC := rfl
  rw [hpc, hsee]
  exact hSD.armC_autib_decode t

end IsaWitness.Cycle.Proof.S3V2.SeeRetryArms
