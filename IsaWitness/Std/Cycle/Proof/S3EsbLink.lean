/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3EsbWiring
public import IsaWitness.Std.Cycle.Proof.S3MemStateFacts
public import IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Cycle.Proof.S3EsbWiring
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts

/-!
# S3: the `ESB` word link (decision 150, cleanup 3.5)

`reachExec_esbCallFacts`: a fetched `ESB` word gives `EsbCallFacts` at the decode state, through the signed
`S3HypBase.esbCfg`. `execForm_esbWord`: a run that executes the `ESB` form fetched the `ESB` word.
`esbCallFacts_execInvW_of`: the facts reach any call state whose footprint avoids the five registers they read.
-/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- A fetched `ESB` word gives the three facts at the decode state. -/
theorem reachExec_esbCallFacts {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypBase inv s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) (hw : EsbWord w = true) : EsbCallFacts sX.regs := by
  refine esbCallFacts_reachExec H hReach ?_
  obtain ⟨s4, hRF, hFetch, _⟩ := hReach
  obtain ⟨w', hEqW, _, _, alt, halt, pa, attrs, nG, gp, hok, hwr⟩ :=
    fetchInstr_ok_facts inv s c acc H H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure
      s4 drawn hRF (.__A64, w) sF hFetch
  have hwEq : w = w' := (Prod.mk.inj hEqW).2
  rw [hwEq, hwr] at hw
  obtain ⟨hA, hV, hI⟩ := H.esbCfg alt halt pa attrs nG gp hok hw
  exact ⟨hA, by simpa [VEsbActive] using hV, hI⟩

theorem classify_mask {inv : InventoryWitnesses} {w : BitVec 32} {d : DecodedForm inv}
    (h : classify inv w = some d) : w &&& d.form.mask = d.form.value := by
  unfold classify at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i hm
        cases h
        exact hm.1
      · cases h

theorem classifyAbove_mask {inv : InventoryWitnesses} {see : Int} {w : BitVec 32} {d : DecodedForm inv}
    (h : classifyAbove inv see w = some d) : w &&& d.form.mask = d.form.value := by
  unfold classifyAbove at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i hm
        cases h
        exact hm.1
      · cases h

/-- The form an `ExecForm` executes matches the fetched word (directly, or above a `SEE`). -/
theorem execForm_mask {real : Type} [SailReal real] {inv : InventoryWitnesses} {w : BitVec 32} {sX sExec : State}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields} (hE : ExecForm real inv w sX sExec d cs) :
    w &&& d.form.mask = d.form.value :=
  hE.2.2.elim (fun h => classify_mask h.1) (fun ⟨_, _, _, _, _, _, _, _, hA, _⟩ => classifyAbove_mask hA)

/-- The `ESB` form's pattern is the single word `0xD503221F`. -/
theorem esbWord_of_mask {w : BitVec 32} (hm : w &&& Form.«esb_aarch64_instrs_system_hints».mask =
    Form.«esb_aarch64_instrs_system_hints».value) : EsbWord w = true := by
  have hM : Form.«esb_aarch64_instrs_system_hints».mask = 0xFFFFFFFF#32 := by decide
  have hV : Form.«esb_aarch64_instrs_system_hints».value = 0xD503221F#32 := by decide
  rw [hM, hV] at hm
  have : w &&& 0xFFFFFFFF#32 = w := by
    rw [show (0xFFFFFFFF#32 : BitVec 32) = BitVec.allOnes 32 by decide]; exact BitVec.and_allOnes
  rw [this] at hm
  simp [EsbWord, hm]

/-- A run executing the `ESB` form fetched the `ESB` word. -/
theorem execForm_esbWord {real : Type} [SailReal real] {inv : InventoryWitnesses} {w : BitVec 32} {sX sExec : State}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields} (hE : ExecForm real inv w sX sExec d cs)
    (hf : d.form = .«esb_aarch64_instrs_system_hints») : EsbWord w = true := by
  have hm := execForm_mask hE
  rw [hf] at hm
  exact esbWord_of_mask hm

/-- The three facts reach a call state whose footprint avoids `PSTATE.A`, `FeatureImpl`, `SCR_EL3`, `HCR_EL2`
and `_EDSCR`. -/
theorem esbCallFacts_execInvW_of {W : Footprint} {sX u : State}
    (hWA : ∀ l ∈ W, UserView.LocAlg.overlap (.pstate .A) l = false)
    (hWF : ∀ l ∈ W, UserView.LocAlg.overlap (.field .FeatureImpl) l = false)
    (hWS : ∀ l ∈ W, UserView.LocAlg.overlap (.bBitVec_64 .SCR_EL3) l = false)
    (hWH : ∀ l ∈ W, UserView.LocAlg.overlap (.bBitVec_64 .HCR_EL2) l = false)
    (hWE : ∀ l ∈ W, UserView.LocAlg.overlap (.bBitVec_32 ._EDSCR) l = false)
    (hI : ExecInvW W sX u) (h : EsbCallFacts sX.regs) : EsbCallFacts u.regs := by
  have gA := congrArg (fun r : Regs => r.PSTATE.A) (agreeAt_of_execInvW hI hWA)
  have gF := congrArg (fun r : Regs => r.FeatureImpl) (agreeAt_of_execInvW hI hWF)
  have gS := congrArg (fun r : Regs => r.bank_BitVec_64 .SCR_EL3) (agreeAt_of_execInvW hI hWS)
  have gH := congrArg (fun r : Regs => r.bank_BitVec_64 .HCR_EL2) (agreeAt_of_execInvW hI hWH)
  have gE := congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (agreeAt_of_execInvW hI hWE)
  simp [Loc.copy, PField.set, PField.get] at gA gF gS gH gE
  refine esbCallFacts_congr ?_ ?_ ?_ ?_ ?_ h
  · exact gA
  · exact gF
  · show u.regs.bank_BitVec_64 .SCR_EL3 = sX.regs.bank_BitVec_64 .SCR_EL3
    exact gS
  · show u.regs.bank_BitVec_64 .HCR_EL2 = sX.regs.bank_BitVec_64 .HCR_EL2
    exact gH
  · show _get_EDSCR_Type_INTdis (u.regs.bank_BitVec_32 ._EDSCR) = _get_EDSCR_Type_INTdis (sX.regs.bank_BitVec_32 ._EDSCR)
    rw [gE]

end

end IsaWitness.Std.Cycle.Proof
