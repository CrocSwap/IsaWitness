/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.CyclePremises.Statement
public import IsaWitness.Release.CyclePremises.State
public import IsaWitness.Release.Export.FullCensus
public import IsaWitness.Cycle.Export.SveV1.C
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcClassify
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.AllForms
public import IsaWitness.ModelIface.Arch.Export.S3Fetch
public import IsaWitness.ModelIface.Arch.Export.S4
public import IsaWitness.ModelIface.Arch.Export.S6
public import IsaWitness.ModelIface.Arch.Export.SpePre
public import IsaWitness.ModelIface.Arch.Export.Pmu
public import IsaWitness.ModelIface.Arch.Export.NoUserFrames
public import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
public import IsaWitness.ModelIface.Step.Export.S3ExecChain
public import IsaWitness.ModelIface.Step.Export.S3MemHelpers
/-! Generic `S3HypFullG`, `S3RunScope`, and `Premises` builders for `stW w`. -/


@[expose] public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Release IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config)
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.AllForms
open IsaWitness.Release.Instruction.Atomic.Synthetic

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

namespace IsaWitness.Release.Export.CyclePremises

local instance : IsaWitness.ModelIface.Step.StepFacts := stepSupplier

/-- Every successful fetch alternative of `stW w` reads the word `w`. -/
theorem stW_alt_word (w : BitVec 32) {alt : Alt}
    (ha : alt ∈ (translate config (memOf (stW w)) (accessOf request true) (stW w).regs._PC).alts)
    {pa a g p} (hout : alt.outcome = .ok pa a g p) :
    readWordLE (applyUpdate config.ee (stW w).mem alt.update) pa = w := by
  change alt ∈ (translate config (memOf (stW w)) (accessOf request true) 0#64).alts at ha
  obtain ⟨⟨a', g', p', hok⟩, hupd⟩ := stW_leafFetch w ha
  have hpa : pa = 0x20000 := by
    have := hout.symm.trans hok
    injection this
  subst hpa
  rw [hupd]
  exact stW_readWordLE w

/-- All 25 fields of `S3HypFullG` at `stW w`, given the five word-level conditions on `w`. -/
theorem s3HypFullW (w : BitVec 32)
    (hcls : classifyForm w ≠ none)
    (hwit : ∀ f, classifyForm w = some f → (fullInventory f).isSome)
    (hldxp : LdxpOverlap128Word w = false)
    (himp : ImpDefSysWord w = false)
    (hesb : EsbWord w = false) :
    S3HypFullG fullInventory fullInventory (stW w) config request where
  ready := stW_ready w
  hacc := stW_hacc w
  tr := stW_tr w
  witnessed := by
    intro alt ha pa a g p hout f hf
    rw [stW_alt_word w ha hout] at hf
    exact hwit f hf
  classified := by
    intro alt ha pa a g p hout
    rw [stW_alt_word w ha hout]
    exact hcls
  noResidual := stW_noResidual w
  noLdxpDefect := by
    intro alt ha pa a g p hout
    rw [stW_alt_word w ha hout]
    exact hldxp
  noStep := noStep
  hnoReset := hnoReset
  hnoIllegal := hnoIllegal
  syncCfg := syncCfg
  intCfg := intCfg
  ls64Out := ls64Out fullInventory
  nonSecure := nonSecure
  memCfg := stW_memCfg w
  gcsEnRes0 := gcsEnRes0
  invCanon := fun _ _ h => h
  ls64Dep := ls64Dep
  noImpDefSys := by
    intro alt ha pa a g p hout
    rw [stW_alt_word w ha hout]
    exact himp
  esbCfg := by
    intro alt ha pa a g p hout he
    rw [stW_alt_word w ha hout, hesb] at he
    cases he
  noMteStoreOnly := noMteStoreOnly
  pmuUserOff := pmuUserOff_of_regs rfl
  mte4PAuth2 := mte4PAuth2
  el3SysTrapRes0 := el3SysTrapRes0
  hdataBacked := stW_dataBacked w

/-- Any cycle reaching execution from `stW w` fetches the word `w`. -/
theorem stW_reachExec_word (w : BitVec 32) {sF sX : State} {drawn : __InstrEnc × BitVec 32}
    {w' : BitVec 32} (hreach : ReachExec (stW w) sF sX drawn w') : w' = w := by
  obtain ⟨s4, hRF, hF, _⟩ := hreach
  obtain ⟨_, _, _, _, _, _, _, alt, ha, pa, a, nG, gp, hout, _, hw'⟩ :=
    IsaWitness.Std.SveV1.fetchInstrOk
      IsaWitness.ModelIface.Arch.S3Fetch.Facts.singleAlt
      IsaWitness.Export.S4.s4_fetchInstr
      (stW_fetchHyp w) hRF hF
  exact hw'.trans (stW_alt_word w ha hout)

/-- If a word matches only form `f` in `allForms`, any `ExecForm` for it executes `f`. -/
theorem execForm_form_of_unique {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {w : BitVec 32} {sX sExec : State} {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    {f : Form} (huniq : allForms.all (fun f' => decide (f' = f) || !matchesForm f' w) = true)
    (hform : ExecForm real inv w sX sExec d cs) : d.form = f := by
  have hall := List.all_eq_true.mp huniq
  rcases hform.2.2 with ⟨hcl, _⟩ | ⟨_, _, _, _, _, _, _, _, hca, _⟩
  · have hcf := classify_form hcl
    unfold classifyForm at hcf
    have hp := List.find?_some hcf
    have hm := List.mem_of_find?_eq_some hcf
    have h := hall d.form hm
    simpa [hp] using h
  · have hcf := classifyAbove_form hca
    unfold classifyFormAbove at hcf
    have hp := List.find?_some hcf
    have hm := List.mem_of_find?_eq_some hcf
    simp only [Bool.and_eq_true] at hp
    have h := hall d.form hm
    simpa [hp.2] using h

/-- Extract the declared call list of a decoded form from `fullInstance.data`. -/
theorem witness_calls_of_fullData {f : Form} {dat : FormData f}
    (hData : fullInstance.data f = some dat)
    {d : DecodedForm fullInventory} (hf : d.form = f) :
    d.witness.effects.calls = dat.calls := by
  obtain ⟨f', W, hi, _⟩ := d
  dsimp only at hf ⊢
  subst hf
  unfold fullInventory IsaWitness.Forms.Api.Instance.inventory at hi
  split at hi
  · rename_i d' hd
    cases Option.some.inj (hd.symm.trans hData)
    cases Option.some.inj hi
    rfl
  · rename_i hd
    rw [hData] at hd
    cases hd

/-- Call kinds that are unconditionally allowed by `LandScopeQ357S`. -/
def safeCallKind : CallKind → Bool
  | .sys | .sysInstr128 | .defect _ => false
  | _ => true

private theorem landScope_of_safe {α : Type} (a : Call α) (s : State)
    (hs : safeCallKind a.kind = true) : LandScopeQ357S s a := by
  cases a with
  | sys op => cases op <;> simp [Call.kind, safeCallKind] at hs
  | defect op => simp [Call.kind, safeCallKind] at hs
  | _ => exact ⟨⟨trivial, trivial⟩, trivial⟩

private theorem callArgs_of_safe {ks : List CallKind} (hks : ks.all safeCallKind = true)
    {p : Prog} (hc : p.Calls ks) (G : Regs → Prop) :
    p.CallArgs @LandScopeQ357S G := by
  induction hc generalizing G with
  | done | raise => exact trivial
  | setRegs _ ih | bump _ ih | skip _ ih => exact ih _
  | peek _ ih | choose _ ih => exact fun v => ih v _
  | test _ _ iht ihe => exact ⟨iht _, ihe _⟩
  | call hck _ ih =>
    exact ⟨fun s _ => landScope_of_safe _ _ (List.all_eq_true.mp hks _ (hck s)), fun v => ih v _⟩

/-- `S3RunScope` for `stW w` when `w` matches a unique form whose declared calls are safe. -/
theorem s3RunScope_of_unique (w : BitVec 32) {f : Form} {dat : FormData f}
    (huniq : allForms.all (fun f' => decide (f' = f) || !matchesForm f' w) = true)
    (hData : fullInstance.data f = some dat)
    (hsafe : dat.calls.all safeCallKind = true) :
    ∀ (real : Type) [SailReal real] [SailReal.Laws real],
      S3RunScope real @LandScopeQ357S fullInventory (stW w) := by
  intro real _ _ sF sX sExec drawn w' d cs hreach hform
  have hw' : w' = w := stW_reachExec_word w hreach
  subst hw'
  have hf : d.form = f := execForm_form_of_unique huniq hform
  have hcalls : d.witness.effects.calls = dat.calls := witness_calls_of_fullData hData hf
  have hc : (cs.prog real d.fields).Calls dat.calls :=
    hcalls ▸ d.witness.effects.calls_ok cs hform.1 real d.fields
  exact callArgs_of_safe hsafe hc _

/-- Full `Premises` at `stW w` from the five word checks plus a unique safe form. -/
theorem premises_of_unique (w : BitVec 32) {f : Form} {dat : FormData f}
    (hcls : classifyForm w ≠ none)
    (hwit : ∀ f', classifyForm w = some f' → (fullInventory f').isSome)
    (hldxp : LdxpOverlap128Word w = false)
    (himp : ImpDefSysWord w = false)
    (hesb : EsbWord w = false)
    (huniq : allForms.all (fun f' => decide (f' = f) || !matchesForm f' w) = true)
    (hData : fullInstance.data f = some dat)
    (hsafe : dat.calls.all safeCallKind = true) :
    Premises (stW w) config request where
  hyp := s3HypFullW w hcls hwit hldxp himp hesb
  cfg := cfgScope_of_regs rfl
  retry := IsaWitness.Release.Export.Faults.fullRetry (stW w) config request
  scope := s3RunScope_of_unique w huniq hData hsafe

end IsaWitness.Release.Export.CyclePremises
