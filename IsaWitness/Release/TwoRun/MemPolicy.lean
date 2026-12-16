/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Facts
public import IsaWitness.Forms.Export.TwoRun
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.Release.Export.SveV1.Step

/-!
# `Release.TwoRun.MemPolicy`: the policy class of `MemReadPair` (D1634)

`MemReadPair` (the OPEN premise of the load rules) can hold only for policies under which the
translation of a public address cannot differ between the runs. This module names that class:
* `memReadLocs`: the registers the EL0 translation and access checks read
  (`ArchFacts.translationControlLocs`), the system access controls of the load forms
  (`LdstKit.sysReads`, SP included) and `MDSCR_EL1` (debug exceptions: watchpoints are checked only
  when it enables them);
* `TablesPublic pubMem s`: every byte of every EL0 translation-table walk in `s` is in `pubMem`
  (8 bytes per walk read, as `ArchFacts.TableBytesAgree`: the class assumes no 128-bit
  descriptors, i.e. FEAT_D128 not in use; with D128 a walk reads 16 bytes per descriptor).

`translation_low`: for two low states of a policy in the class, every EL0 translation of every
address is the same (configuration, walk result, read/write PA), from the proved C2 fact
`ArchFacts.TranslationStable` (taken as the parameter `hTS`; it is
`IsaWitness.Export.C2.translationStable`). `tablesPublic_low`: the class condition transfers
across low pairs. So the PA, fault and hardware update of a load at a public address agree; what
remains OPEN in `MemReadPair` (stated, until discharged, for an arbitrary policy; its discharge
will take `memReadLocs ⊆ pub` and `TablesPublic` as hypotheses, reviewer-2 M9) is that the model's read of that PA (and its access-flag update,
events and draws) is two-run related, the C2 obligation (3-5 h, deferred).

Claim condition `CC-TR-UNKNOWN` (`Std.TwoRun.OraclePublic`) applies, as to every two-run rule.
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.ArchFacts
set_option autoImplicit false

/-- The registers a load at a public address needs public (see the module doc). -/
@[expose] noncomputable def memReadLocs : List Loc :=
  translationControlLocs ++ Forms.Impl.LdstKit.sysReads ++ [.bBitVec_64 .MDSCR_EL1]

/-- Every byte of every EL0 translation-table walk in `s` is public. -/
@[expose] noncomputable def TablesPublic (pubMem : Nat → Prop) (s : State) : Prop :=
  ∀ (va : BitVec 64) (c : Cfg) (acc : Access), cfgAt s va = some c →
    ∀ a ∈ (translate c (memOf s) acc va).reads, ∀ i < 8, pubMem (a + i)

theorem memOf_low {L : Lab} {s s' : State} (h : Low L s s') {pa : Nat} (hp : L.pubMem pa) :
    memOf s pa = memOf s' pa := by
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?]
  have := h.mem pa hp
  simp only [Std.ExtHashMap.get?_eq_getElem?] at this
  rw [this]

/-- Public tables and low memory: the walks read the same bytes. -/
theorem tableBytesAgree_of_low {L : Lab} {s s' : State} (h : Low L s s')
    (ht : TablesPublic L.pubMem s) (va : BitVec 64) : TableBytesAgree s s' va :=
  fun c acc hc a ha i hi => memOf_low h (ht va c acc hc a ha i hi)

/-- For a policy in the class, every EL0 translation is the same in both runs. -/
theorem translation_low (hTS : TranslationStable) {L : Lab}
    (hctl : ∀ l ∈ translationControlLocs, l ∈ L.pub) {s s' : State} (h : Low L s s')
    (ht : TablesPublic L.pubMem s) (va : BitVec 64) :
    cfgAt s' va = cfgAt s va ∧
    (∀ (c : Cfg) (acc : Access), cfgAt s va = some c →
      translate c (memOf s') acc va = translate c (memOf s) acc va) ∧
    el0ReadPA? s' va = el0ReadPA? s va ∧ el0Write? s' va = el0Write? s va := by
  obtain ⟨h1, h2, h3, _, h5⟩ := hTS s s' va (fun l hl => h.regs l (hctl l hl))
    (tableBytesAgree_of_low h ht va)
  exact ⟨h1, h2, h3, h5⟩

/-- The class condition transfers across low pairs. -/
theorem tablesPublic_low (hTS : TranslationStable) {L : Lab}
    (hctl : ∀ l ∈ translationControlLocs, l ∈ L.pub) {s s' : State} (h : Low L s s')
    (ht : TablesPublic L.pubMem s) : TablesPublic L.pubMem s' := by
  intro va c acc hc a ha i hi
  obtain ⟨h1, h2, _, _⟩ := translation_low hTS hctl h ht va
  rw [h1] at hc
  rw [h2 c acc hc] at ha
  exact ht va c acc hc a ha i hi

/-- `translation_low` with the C2 fact discharged (`Export.C2.translationStable`, over the release
step supplier). -/
theorem translation_low' {L : Lab} (hctl : ∀ l ∈ translationControlLocs, l ∈ L.pub)
    {s s' : State} (h : Low L s s') (ht : TablesPublic L.pubMem s) (va : BitVec 64) :
    cfgAt s' va = cfgAt s va ∧
    (∀ (c : Cfg) (acc : Access), cfgAt s va = some c →
      translate c (memOf s') acc va = translate c (memOf s) acc va) ∧
    el0ReadPA? s' va = el0ReadPA? s va ∧ el0Write? s' va = el0Write? s va :=
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  translation_low IsaWitness.Export.C2.translationStable hctl h ht va

end IsaWitness.Release.TwoRun
