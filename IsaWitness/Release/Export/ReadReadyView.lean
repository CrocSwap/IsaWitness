/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6ReadFlat

/-!
# `Release.Export.ReadReadyView`: the statement of `readReady_of_view` (M1b B1b-2)

`ReadReady s va acc n pair` (the premise of the flat-read contract `flatRead`) from view-level and
configuration facts, every one a function of `(s.regs, s.mem)` only:

* `AccScope acc`: the descriptor is an EL0, Non-secure, plain GPR/SIMD data access;
* `MachineScope s acc`: the state part of `InScope` (EL0 in AArch64, no AArch32 above, no SPE,
  debug quiet, stage 1 enabled for every configuration, current security state is `acc.ss`);
* `ReadDescDisjoint s`: no EL0-readable physical byte lies in a walked descriptor (the
  page-table invariant every L6 read/store export already takes);
* `DataMemoryBacked s`, `MemPremises s`, `DataLoadAcc acc`;
* the bytes are EL0-readable: `∀ i < n, (el0ReadByte? s (va + i)).isSome`;
* an unaligned access also needs `UnalignedReadOk` per byte: the EL0 unaligned data read
  translates (Normal memory; an unaligned access to a Device page takes an alignment fault, so
  `readPlan` fails there although `el0ReadByte?`, an aligned translation, succeeds);
* size, pair size, ordered ⇒ aligned, and `va.toNat + n ≤ 2 ^ 55` (no wrap, and every byte in
  the lower VA range, so one configuration covers all of them).

`ReadReadyOfView` is the theorem's statement as a `Prop`, so a consumer can take it as a named
hypothesis before the proof lands.
-/

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.ReadReadyView
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Model
open IsaWitness.Cycle.Proof.L6.L3A (ReadDescDisjoint)
set_option autoImplicit false

/-- The descriptor part of `InScope`: an EL0, Non-secure, plain GPR/SIMD data access. -/
structure AccScope (acc : AccessDescriptor) : Prop where
  el0 : acc.el = EL0
  nonsecure : acc.ss = SecurityState.SS_NonSecure
  kind : acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_ASIMD
  plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
    acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false

/-- The state part of `InScope` (every field but `cfg`, `descMem` and the descriptor fields), with
stage 1 enabled for every configuration the state assigns. -/
structure MachineScope (s : State) (acc : AccessDescriptor) : Prop where
  s1on : ∀ (va : BitVec 64) (c : Translate.Cfg), cfgAt s va = some c →
    runVal (ArmFull.Functions.AArch64_S1Enabled c.regime acc.acctype) s = some true
  execEL0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  noA32 : featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧
    featureAt s.regs .FEAT_AA32EL3 = false
  curSS : runVal (ArmFull.Functions.CurrentSecurityState ()) s = some acc.ss
  noSPE : Register.SPESampleInFlight.get s.regs = false
  debugQuiet : (∃ g, runVal (ArmFull.Functions.AArch64_GenerateDebugExceptions ()) s = some g ∧
      (g = false ∨
        ArmFull.Functions._get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)) ∧
    runVal (ArmFull.Functions.HaltOnBreakpointOrWatchpoint ()) s = some false

/-- The EL0 unaligned data read of `x` translates (true on Normal memory; an unaligned Device
access takes an alignment fault, `Release.L6.L5C.deviceAlignment_alts`). -/
def UnalignedReadOk (s : State) (x : BitVec 64) : Prop :=
  ∀ c : Translate.Cfg, cfgAt s x = some c →
    (okResult (translate c (memOf s) ⟨false, true, false, false⟩ x)).isSome

/-- **The statement of `readReady_of_view`.** -/
def ReadReadyOfView : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (pair : Bool),
    DataMemoryBacked s → MemPremises s → ReadDescDisjoint s →
    DataLoadAcc acc → AccScope acc → MachineScope s acc →
    (∀ i < n, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome) →
    (isAligned va n = false → ∀ i < n, UnalignedReadOk s (va + BitVec.ofNat 64 i)) →
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) → (pair = true → n = 8 ∨ n = 16) →
    ((acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va n = true) →
    va.toNat + n ≤ 2 ^ 55 →
    Leak.ReadReady s va acc n pair

/-- The EL0 GPR load descriptor is a data load, whatever descriptor `D` the model draws. -/
theorem dataLoadAcc_accGPR0 (D : AccessDescriptor) (r : Regs) :
    DataLoadAcc (Mem.accGPR0 .MemOp_LOAD false false true D r) :=
  ⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The EL0 GPR load descriptor is in scope, whatever descriptor `D` the model draws, when the EL0
security state is Non-secure and no transaction is open (both functions of the registers). -/
theorem accScope_accGPR0 (D : AccessDescriptor) (r : Regs)
    (hss : Mem.security0 r = SecurityState.SS_NonSecure) (htme : Mem.tmeFlag r = false) :
    AccScope (Mem.accGPR0 .MemOp_LOAD false false true D r) :=
  ⟨rfl, hss, Or.inl rfl, htme, rfl, rfl, rfl, rfl, rfl⟩

/-! ## P2: the read plan from the view -/

/-- A copy of `Mem.Store.translate_aligned_irrel` (a ModelIface internal): when the unaligned
translation succeeds, the alignment flag does not change the translation. -/
private theorem view_okResult_none_of {r : Result}
    (h : ∀ a ∈ r.alts, ∀ pa x y z, a.outcome ≠ .ok pa x y z) : okResult r = none := by
  unfold okResult
  split
  · next pa _ _ _ u heq =>
    exact absurd rfl (h _ (by rw [heq]; exact List.mem_singleton_self _) pa _ _ _)
  · rfl

private theorem view_aligned_irrel (c : Translate.Cfg) (m : PhysMem) (f r w : Bool) (va : BitVec 64)
    (x : Nat × Option LeafUpdate) (b : Bool)
    (h : okResult (translate c m { fetch := f, read := r, write := w, aligned := false } va) = some
        x) :
    translate c m { fetch := f, read := r, write := w, aligned := b } va =
      translate c m { fetch := f, read := r, write := w, aligned := false } va := by
  have hv : c.vaOutOfRange { fetch := f, read := r, write := w, aligned := b } va =
      c.vaOutOfRange { fetch := f, read := r, write := w, aligned := false } va := rfl
  have ha : ∀ dn, c.attrs { fetch := f, read := r, write := w, aligned := b } dn =
      c.attrs { fetch := f, read := r, write := w, aligned := false } dn := fun _ => rfl
  unfold translate at h ⊢
  rw [hv]
  simp only [ha]
  split
  · rfl
  · rename_i hif
    rw [if_neg hif] at h
    generalize c.walkFrom m va 4 c.startLevel c.tableBase0 {} = W at h ⊢
    obtain ⟨reads, w'⟩ := W
    cases w' with
    | error e => rfl
    | ok q =>
      obtain ⟨level, a, d, t⟩ := q
      dsimp only at h ⊢
      by_cases hd : (!f && (c.attrs { fetch := f, read := r, write := w, aligned := false }
          d.toNat).device) = true
      · exfalso
        have hd' : (!f && (c.attrs { fetch := f, read := r, write := w, aligned := false }
            d.toNat).device &&
            !false) = true := by simpa using hd
        rw [if_pos hd', view_okResult_none_of] at h
        · exact absurd h (by simp)
        · intro al hal pa x y z he
          simp only [List.mem_flatMap, List.mem_map] at hal
          obtain ⟨af, -, db, -, rfl⟩ := hal
          cases he
      · have h1 : (!f && (c.attrs { fetch := f, read := r, write := w, aligned := false }
          d.toNat).device &&
            !false) = false := by simpa using hd
        have h2 : (!f && (c.attrs { fetch := f, read := r, write := w, aligned := false }
            d.toNat).device &&
            !b) = false := by
          revert hd; cases f <;> cases b <;> simp
        rw [h1, h2]

/-- One byte: an EL0-readable byte (plus, for an unaligned access, the unaligned translation)
gives the plan entry `readAt?`, equal to the view's aligned translation, outside MMIO and present
after its own leaf update. -/
theorem readAt_of_view {s : State} {x : BitVec 64} {al : Bool}
    (hb : (el0ReadByte? s x).isSome) (hu : al = false → UnalignedReadOk s x) :
    ∃ (c : Translate.Cfg) (pa : Nat) (u : Option LeafUpdate), cfgAt s x = some c ∧
      readAt? s x al = some (pa, u) ∧
      okResult (translate c (memOf s) ⟨false, true, false, true⟩ x) = some (pa, u) ∧
      isMMIO pa = false ∧ ((applyUpdate c.ee s.mem u).get? pa).isSome := by
  unfold el0ReadByte? at hb
  cases hc : cfgAt s x with
  | none => simp [hc] at hb
  | some c =>
    cases ho : okResult (translate c (memOf s) ⟨false, true, false, true⟩ x) with
    | none => simp [hc, ho] at hb
    | some y =>
      obtain ⟨pa, u⟩ := y
      cases hm : isMMIO pa
      · refine ⟨c, pa, u, rfl, ?_, ho, hm, ?_⟩
        · unfold readAt?
          cases al
          · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hu rfl c hc)
            have e := view_aligned_irrel c (memOf s) false true false x z true hz
            simp only [hc, Option.bind_eq_bind, Option.bind_some]
            rw [← e]
            exact ho
          · simpa [hc] using ho
        · simpa [hc, ho, hm, need] using hb
      · simp [hc, ho, hm, need] at hb

/-- The read plan of an EL0-readable range: every entry is the byte's `readAt?`. -/
theorem readPlan_of_view {s : State} {va : BitVec 64} {n : Nat}
    (hb : ∀ i < n, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome)
    (hu : isAligned va n = false → ∀ i < n, UnalignedReadOk s (va + BitVec.ofNat 64 i)) :
    readPlan s va n = some ((List.range n).map fun i =>
      (readAt? s (va + BitVec.ofNat 64 i) (isAligned va n)).getD (0, none)) := by
  have one (i : Nat) (hi : i < n) : readAt? s (va + BitVec.ofNat 64 i) (isAligned va n) =
      some ((readAt? s (va + BitVec.ofNat 64 i) (isAligned va n)).getD (0, none)) := by
    obtain ⟨_, _, _, _, h, -⟩ := readAt_of_view (hb i hi) (fun h => hu h i hi)
    rw [h]
    rfl
  have aux (xs : List Nat) (bound : ∀ i ∈ xs, i < n) :
      xs.mapM (fun i => readAt? s (va + BitVec.ofNat 64 i) (isAligned va n)) =
        some (xs.map fun i =>
          (readAt? s (va + BitVec.ofNat 64 i) (isAligned va n)).getD (0, none)) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.mapM_cons, one i (bound i List.mem_cons_self),
        ih (fun j hj => bound j (List.mem_cons_of_mem _ hj))]
      rfl
  exact aux _ (fun _ h => List.mem_range.mp h)

end IsaWitness.Release.Export.ReadReadyView
