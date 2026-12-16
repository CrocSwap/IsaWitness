/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.LtbWitness
public import IsaWitness.Release.L6.L3A.W11.Debug
public import IsaWitness.ModelIface.Arch.Export.QuietPoll
public import IsaWitness.Base.Interface.ReadinessCycle
import IsaWitness.Release.Export.SveV1.Step
/-!
# [X] Two lessThanBit entry states that differ only in a secret limb (CT0 non-vacuity, part 1)

For CT0's non-vacuity (review-ct HIGH-3): `stK k` (`k : Bool`) is surge's `LtbWitness.stC` with
`x1 = 0x40`, so the card's two objects are `a` at VA `0` (limbs at `0x08..0x28`) and `b` at VA
`0x40` (limbs at `0x48..0x68`), both on the code page below the card's words (`0x80..0x10b`).
The two states have the same registers (`regs_stK`) and differ only in the low limbs' low bytes,
PA `0x20008` (`a`'s) and `0x20048` (`b`'s): `stK true` has `a = 1, b = 0`, `stK false` has
`a = 0, b = 1` (`limbA_stK`, `limbB_stK`), so `a < b` differs between them. Every other byte is
`stC`'s (`mem_stK_agree`).

The register facts of CT0's deployment scope hold at both (they read only the shared registers):
`Debug.UserCtx`, `Debug.Off`, no FEAT_NMI, no FEAT_TME, `QuietPend`, `BttNotReset`, `EdesrZero`.

Model-level, witness-only layout (burn-3 20:55Z, reviewer-2): the limbs sit on the code page,
which is not Linux-realistic (real keys are not in text pages; the label is PA-granular, so this is
legal); it shows CT0's entry relation non-vacuous, not that a
scope state runs the card's 35 cycles (a separate run-existence fact).
-/
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Release
open IsaWitness.Release.L6.L3A IsaWitness.ModelIface.Arch.L3A.Chain
open IsaWitness.Release.Export.LtbWitness (stC pageByte)
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.LtbCt0Witness
set_option autoImplicit false
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier

/-- The shared registers: `stC`'s with `x1 = 0x40` (the second object's address). -/
noncomputable def regsK : Regs := { stC.regs with gpr := stC.regs.gpr.set 1 0x40#64 }

/-- The code page with the secret: `a`'s low limb byte at `0x08`, `b`'s at `0x48`. -/
def secByte (k : Bool) (o : Nat) : BitVec 8 :=
  if o = 0x08 then (if k then 1#8 else 0#8)
  else if o = 0x48 then (if k then 0#8 else 1#8)
  else pageByte o

/-- Physical memory: W11's table pages; the code page holds the card and the two objects. -/
def byteK (k : Bool) (x : Nat) : BitVec 8 :=
  if x / 4096 = 32 then secByte k (x % 4096) else W11.byte x

/-- The two entry states. -/
noncomputable def stK (k : Bool) : State :=
  { stC with regs := regsK, mem := W11.ram.foldl (fun m x => m.insert x (byteK k x)) ∅ }

theorem regs_stK (k : Bool) : (stK k).regs = regsK := rfl

theorem stK_choice (k k' : Bool) : (stK k).choiceState = (stK k').choiceState := rfl
theorem stK_occ (k k' : Bool) : (stK k).choiceOcc = (stK k').choiceOcc := rfl

private theorem lookup_aux (k : Bool) (x : Nat) (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)) :
    (l.foldl (fun a j => a.insert j (byteK k j)) m).get? x =
      if x ∈ l then some (byteK k x) else m.get? x := by
  revert m
  induction l with
  | nil => intro m; simp
  | cons a l ih =>
    intro m
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases h : a = x
    · subst a; simp [Std.ExtHashMap.get?_eq_getElem?]
    · simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, h, Ne.symm h]

theorem lookup (k : Bool) (x : Nat) :
    (stK k).mem.get? x = if x ∈ W11.ram then some (byteK k x) else none := by
  unfold stK
  dsimp only
  rw [lookup_aux, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]

/-- Off the two secret bytes the two memories agree (and are `stC`'s). -/
theorem byteK_agree (k k' : Bool) (x : Nat) (h1 : x ≠ 0x20008) (h2 : x ≠ 0x20048) :
    byteK k x = byteK k' x := by
  unfold byteK secByte
  split
  · have a : x % 4096 ≠ 0x08 := by omega
    have b : x % 4096 ≠ 0x48 := by omega
    simp only [a, b, ite_false]
  · rfl

theorem mem_stK_agree (k k' : Bool) (x : Nat) (h1 : x ≠ 0x20008) (h2 : x ≠ 0x20048) :
    (stK k).mem.get? x = (stK k').mem.get? x := by
  rw [lookup, lookup, byteK_agree k k' x h1 h2]

private theorem inRam (x : Nat) (h : 0x20000 ≤ x ∧ x < 0x21000) : x ∈ W11.ram :=
  (W11.in_ram x).mpr (.inr h)

/-- `a`'s low limb byte: `1` in `stK true`, `0` in `stK false`. -/
theorem limbA_stK (k : Bool) :
    (stK k).mem.get? 0x20008 = some (if k then 1#8 else 0#8) := by
  rw [lookup, ite_eq_left (inRam _ (by omega))]
  simp [byteK, secByte]

/-- `b`'s low limb byte: `0` in `stK true`, `1` in `stK false`. -/
theorem limbB_stK (k : Bool) :
    (stK k).mem.get? 0x20048 = some (if k then 0#8 else 1#8) := by
  rw [lookup, ite_eq_left (inRam _ (by omega))]
  simp [byteK, secByte]

theorem limbs_differ : (stK true).mem.get? 0x20008 ≠ (stK false).mem.get? 0x20008 := by
  rw [limbA_stK, limbA_stK]; decide

/-! ## Register facts (shared) -/

section Regs
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped

theorem x0 : regsK.gpr[0] = 0#64 := by decide +kernel
theorem x1 : regsK.gpr[1] = 0x40#64 := by decide +kernel
theorem pc : regsK._PC = 0x80#64 := by decide +kernel
theorem el : regsK.PSTATE.EL = 0#2 := by decide +kernel
theorem nRW : regsK.PSTATE.nRW = 0#1 := by decide +kernel
theorem il : regsK.PSTATE.IL = 0#1 := by decide +kernel
theorem ss : regsK.PSTATE.SS = 0#1 := by decide +kernel

private theorem bttB : (match regsK.Branchtypetaken with
    | .BranchType_RESET => false | _ => true) = true := by decide +kernel

theorem bttNotReset : IsaWitness.Std.UserView.BttNotReset regsK := by
  unfold IsaWitness.Std.UserView.BttNotReset
  have h := bttB
  intro e
  rw [e] at h
  cases h

theorem noNmi : featureAt regsK .FEAT_NMI = false := by decide +kernel
theorem noTme : featureAt regsK .FEAT_TME = false := by decide +kernel
theorem edesr : EdesrZero regsK := by unfold EdesrZero; decide +kernel

private theorem quietB : (Register.__GIC_Pending.get regsK).isNone &&
    (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get regsK) == 1#1) = true := by decide +kernel

theorem quiet : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend regsK := by
  have h := quietB
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at h
  exact ⟨h.1, .inl (of_decide_eq_true h.2)⟩

theorem mair : MairEncodingsWellFormed regsK := by
  have h : ∀ i : Fin 8, MairByteOk regsK (IsaWitness.Std.mairByte (Register.MAIR_EL1.get
      regsK) i.val) ∧
      MairByteOk regsK (IsaWitness.Std.mairByte (Register.MAIR_EL2.get regsK) i.val) ∧
      MairByteOk regsK (IsaWitness.Std.mairByte (Register.MAIR_EL3.get regsK) i.val) := by
    unfold MairByteOk
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

theorem census : CensusReady regsK := by
  have h : DebugResourcesWellFormed regsK ∧ PmuCountersWellFormed regsK ∧
      PAMaxWellFormed regsK ∧ ZeroBlockWellFormed regsK ∧ BrbeRecordsWellFormed regsK ∧
      RmeDependencies regsK ∧ Res0WalkWellFormed regsK ∧ GptConfigWellFormed regsK ∧
      RealmEL2 regsK := by
    unfold DebugResourcesWellFormed DebugCountOk ZeroBlockWellFormed BrbeRecordsWellFormed
      RmeDependencies Res0WalkWellFormed GptConfigWellFormed RealmEL2
    decide +kernel
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  exact ⟨a,b,c,d,e,f,g,mair,i,j⟩

theorem chip (k : Bool) : ChipPremises (stK k) := by
  have h : ImplementationParametersWellFormed regsK ∧ SecurityEncodingValid regsK ∧
    CycleInterruptEntryConfig regsK ∧ NonSecureCycle regsK ∧
    ( featureAt regsK .FEAT_GCS = false →
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get regsK) = 0#1) ∧
    ( featureAt regsK .FEAT_LS64_V = true ∨ featureAt regsK .FEAT_LS64_ACCDATA = true →
    featureAt regsK .FEAT_LS64 = true) ∧
    ( featureAt regsK .FEAT_MTE_STORE_ONLY = false) ∧
    ( featureAt regsK .FEAT_MTE4 = true → featureAt regsK .FEAT_PAuth2 = true) ∧
    (
    (featureAt regsK .FEAT_SME = false →
      _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get regsK) = 0#1) ∧
    (featureAt regsK .FEAT_S1PIE = false → featureAt regsK .FEAT_S1POE = false →
      _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get regsK) = 0#1)) := by
    unfold CycleInterruptEntryConfig Exception.EntryLivenessConfig noAArch32Above
      ImplementationParametersWellFormed ValidImplementedVectorLength SecurityEncodingValid
      NonSecureCycle
    decide +kernel
  obtain ⟨imp, sec, interrupt, ns, g, l, m, p, tr⟩ := h
  exact ⟨interrupt.1.1, interrupt.1.2.2.1, imp, sec, census, interrupt, ns, g, l, m, p, tr⟩

theorem software : KernelMaintainedCfg regsK := by
  have atoms : ∀ a ∈ kernelMaintainedCfgAtoms, a.holds regsK = true := by decide +kernel
  refine ⟨atoms, .inr ?_, mair, ?_⟩
  · decide +kernel
  · unfold EL0E0pd1 EL0E0pd1Of; decide +kernel

theorem user (k : Bool) : Debug.UserCtx (stK k) :=
  ⟨el, nRW, (chip k).noAArch32Above, (chip k).securityEncoding, (chip k).aa64el0,
    census.pmuCounters⟩

theorem off (k : Bool) : Debug.Off (stK k) := by
  haveI := SveV1.stepSupplier
  refine ⟨?_, ⟨⟨2#32, ?_, rfl, rfl, .inr rfl⟩, ?_, ?_⟩,
    speOff_of_regs (user k) (chip k).nonSecure software, rfl,
    brbeOff_of_regs (user k) (chip k).nonSecure software⟩
  · rw [regs_stK]; decide +kernel
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDSCR.get t.regs) 30 29
      (BitVec.slice (Register.MDCCSR_EL0.get t.regs) 29 2)) t = _
    rw [h.1]
    congr 1
    rw [regs_stK]; decide +kernel
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDECCR.get t.regs) 31 0
      (BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32)) t = _
    rw [h.1]
    congr 1
    rw [regs_stK]; decide +kernel
  · rw [regs_stK]; decide +kernel

end Regs

end IsaWitness.Release.Export.LtbCt0Witness
end
