/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.WriteReadyViewDefs
public import IsaWitness.Release.Export.ReadReadyViewFacts
public import IsaWitness.Release.Export.SvebCycleTaken
public import IsaWitness.Release.Export.SvebSiteFrameFacts
public import IsaWitness.Release.Export.SvebSiteMemFacts

/-!
# `Release.Export.WriteReadyView`: `WriteReady` from view-level facts (the store analogue of
`ReadReadyView.readReady_of_view`)

`writeReady_of_view`: the store kits' premise `WriteReady s va acc n pair hi` from
* `DataMemoryBacked s` (its `pageBacked` gives the plan's PAs backed RAM below `2 ^ 56`, its
  `tablesProtected` keeps them off every walked descriptor), `MemPremises s`;
* `DataStoreAcc acc`, `AccScope acc`, `MachineScope s acc`;
* every byte EL0-writable: `∀ i < n, (el0Write? s (va + i)).isSome`;
* natural alignment (`isAligned va n = true`: the store kits take aligned stores only), size,
  pair size, ordered ⇒ aligned, and `va.toNat + n ≤ 2 ^ 55`.
Unlike the read side there is no disjointness premise: `DataMemoryBacked.tablesProtected` already
says an EL0-writable page holds no walked descriptor.
`store_writeReady` (a store Site at every reachable SEE-set state) takes one premise the read side
does not: `hnu`, the cycle's fetch walk makes no hardware update (AF/DBM). That is NOT generally
true under Linux: with hardware AF management (`TCR.HA`) the kernel's page aging clears AF, and the
next fetch from that code page updates it (reviewer-3). Consumers must carry `hnu` as a named
hypothesis, or discharge it from a premise with an argument (`HA = 0` in the deployment's TCR, or
code pages kept young) with a premises row; the alternative is C2 `TranslationStable`.
-/

open IsaWitness.Release.Export.ReadReadyView (AccScope MachineScope bit55_of byte_toNat)
@[expose] public noncomputable section
open IsaWitness.Release.Export.ReadReadyView
open IsaWitness.Release.Export.ReadReadyView.AccScope
open IsaWitness.Release.Export.ReadReadyView.MachineScope
open IsaWitness.Release.Export.SvebM1b
namespace IsaWitness.Release.Export.WriteReadyView
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.ReadReadyView IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

theorem access_store {acc : AccessDescriptor} (A : ArchExport.Mem.Store.DataStoreAcc acc) :
    accessOf acc true = ⟨false, false, true, true⟩ := by
  rcases A.data with h | h <;> simp only [accessOf, h, A.read, A.write] <;> rfl

theorem okResult_alt' {r : Result} {pa : Nat} {u : Option LeafUpdate}
    (h : okResult r = some (pa, u)) :
    ∃ alt ∈ r.alts, ∃ x y z, alt.outcome = .ok pa x y z := by
  unfold okResult at h
  split at h
  · next pa' a g p u' heq =>
    cases h
    exact ⟨_, by rw [heq]; exact List.mem_singleton_self _, a, g, p, rfl⟩
  · cases h

/-- One byte: an EL0-writable byte's configuration and translation. -/
theorem writeAt_of_view {s : State} {x : BitVec 64} (hw : (el0Write? s x).isSome) :
    ∃ (c : Translate.Cfg) (pa : Nat) (u : Option LeafUpdate), cfgAt s x = some c ∧
      el0Write? s x = some (pa, u) ∧
      okResult (translate c (memOf s) ⟨false, false, true, true⟩ x) = some (pa, u) := by
  unfold el0Write? at hw ⊢
  cases hc : cfgAt s x with
  | none => simp [hc] at hw
  | some c =>
    cases ho : okResult (translate c (memOf s) ⟨false, false, true, true⟩ x) with
    | none => simp [hc, ho] at hw
    | some y =>
      obtain ⟨pa, u⟩ := y
      exact ⟨c, pa, u, rfl, by simpa [hc] using ho, ho⟩

theorem wPlan_mem {s : State} {va : BitVec 64} {n : Nat} {q : Nat × Option LeafUpdate}
    (hq : q ∈ wPlan s va n) :
    ∃ i < n, q = (el0Write? s (va + BitVec.ofNat 64 i)).getD (0, none) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  exact ⟨i, List.mem_range.mp hi, rfl⟩

/-- The write plan of an aligned EL0-writable range. -/
theorem writePlan_of_view {s : State} {va : BitVec 64} {n : Nat} (hal : isAligned va n = true)
    (hw : ∀ i < n, (el0Write? s (va + BitVec.ofNat 64 i)).isSome) :
    ArchExport.Mem.Store.writePlan s va n = some (wPlan s va n) := by
  have one (i : Nat) (hi : i < n) :
      ArchExport.Mem.Store.writeAt? s (va + BitVec.ofNat 64 i) (isAligned va n) =
        some ((el0Write? s (va + BitVec.ofNat 64 i)).getD (0, none)) := by
    rw [hal]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hw i hi)
    change el0Write? s (va + BitVec.ofNat 64 i) = _
    rw [hv]
    rfl
  have aux (xs : List Nat) (bound : ∀ i ∈ xs, i < n) :
      xs.mapM (fun i => ArchExport.Mem.Store.writeAt? s (va + BitVec.ofNat 64 i)
          (isAligned va n)) =
        some (xs.map fun i => (el0Write? s (va + BitVec.ofNat 64 i)).getD (0, none)) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.mapM_cons, one i (bound i List.mem_cons_self),
        ih (fun j hj => bound j (List.mem_cons_of_mem _ hj))]
      rfl
  exact aux _ (fun _ h => List.mem_range.mp h)

/-- The write plan meets `PlanOk`: backed RAM (`pageBacked`), below `2 ^ 56`, and off every walked
descriptor (`tablesProtected`). -/
theorem planOk_of_view {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    (hb : DataMemoryBacked s) (hw : ∀ i < n, (el0Write? s (va + BitVec.ofNat 64 i)).isSome) :
    ArchExport.Mem.Store.PlanOk s va acc n (wPlan s va n) := by
  have page (q : Nat × Option LeafUpdate) (hq : q ∈ wPlan s va n) :
      ∃ (x : BitVec 64) (c : Translate.Cfg), cfgAt s x = some c ∧
        ∃ alt ∈ (translate c (memOf s) ⟨false, false, true, true⟩ x).alts,
          ∃ a g p, alt.outcome = .ok q.1 a g p := by
    obtain ⟨k, hk, rfl⟩ := wPlan_mem hq
    obtain ⟨c, pa, u, hc, hwk, ho⟩ := writeAt_of_view (hw k hk)
    rw [hwk]
    exact ⟨_, c, hc, okResult_alt' ho⟩
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨x, c, hc, alt, halt, a, g, p, hout⟩ := page q hq
    have hpg := (hb.pageBacked x c hc _ rfl alt halt q.1 a g p hout).2 (q.1 % 4096)
      (Nat.mod_lt _ (by decide))
    have e : pageBase q.1 + q.1 % 4096 = q.1 := by unfold pageBase; omega
    rw [e] at hpg
    exact hpg.2
  · intro q hq
    obtain ⟨x, c, hc, alt, halt, a, g, p, hout⟩ := page q hq
    have hpg := (hb.pageBacked x c hc _ rfl alt halt q.1 a g p hout).1
    unfold pageBase at hpg
    omega
  · intro i _ c' hc' d hd j hj q hq
    obtain ⟨x, c, hc, alt, halt, a, g, p, hout⟩ := page q hq
    have ht := hb.tablesProtected x c hc _ rfl rfl alt halt q.1 a g p hout _ c' hc' _ d hd
    unfold pageBase at ht
    omega

/-- The EL0 GPR store descriptor is a data store, whatever descriptor `D` the model draws. -/
theorem dataStoreAcc_accGPR0 (tc : Bool) (D : AccessDescriptor) (r : Regs) :
    ArchExport.Mem.Store.DataStoreAcc (Mem.accGPR0 .MemOp_STORE false false tc D r) :=
  ⟨Or.inl rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩

/-- The EL0 GPR store descriptor is in scope when the EL0 security state is Non-secure and no
transaction is open. -/
theorem accScope_accGPR0 (tc : Bool) (D : AccessDescriptor) (r : Regs)
    (hss : Mem.security0 r = SecurityState.SS_NonSecure) (htme : Mem.tmeFlag r = false) :
    AccScope (Mem.accGPR0 .MemOp_STORE false false tc D r) :=
  ⟨rfl, hss, Or.inl rfl, htme, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Transport: the same registers and memory -/

section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
variable [hBE : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
variable [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
variable [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
variable [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]

/-- **`writeReady_congr`**: `WriteReady` depends on the registers and memory only (as
`ReadReadyView.readReady_congr`). -/
theorem writeReady_congr {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    {pair hi : Bool} (hr : t.regs = s.regs) (hm : t.mem = s.mem)
    (h : Leak.WriteReady s va acc n pair hi) : Leak.WriteReady t va acc n pair hi := by
  obtain ⟨C, plan, I, A, M, size, pairSize, scope, planEq, ok, little, ordered, wrap, b55⟩ := h
  have hcfg : ∀ x, cfgAt t x = cfgAt s x := fun x => hFT.cfgAt_regs_only s t x hr
  have hmem : memOf t = memOf s := by unfold memOf; rw [hm]
  have tr : ∀ {x : BitVec 64} {c : Translate.Cfg}, InScope s x acc c → InScope t x acc c :=
    fun hs => hSP.inScope_transport hs hr (by rw [hmem]) (fun y hy => by rwa [hm])
  have hplan : ArchExport.Mem.Store.writePlan t va n = ArchExport.Mem.Store.writePlan s va n := by
    simp only [ArchExport.Mem.Store.writePlan, ArchExport.Mem.Store.writeAt?, hcfg, hmem]
  have endian (u : State) (hu : u.regs = s.regs) :
      runVal (ArmFull.Functions.BigEndian acc.acctype) u =
        some (LdstKit.BigEnd.bigEnd0 s.regs) := by
    have hp : LdstKit.BigEnd.bigEndPre u.regs := by
      rw [hu]; exact ⟨I.execEL0, I.aarch64, I.noA32, I.aa64el0⟩
    unfold runVal
    rw [hBE.bigEndian_run' _ (by rcases A.data with e | e <;> rw [e] <;> rfl) u hp, hu]
  refine ⟨C, plan, tr I, A, ⟨by rw [hr]; exact M.lse2, by rw [hr]; exact M.noMTE2,
    (hSP.runVal_regs (hSU.alignmentEnforced_det s I.execEL0) hr).trans M.noAlignCheck⟩,
    size, pairSize, fun i hi => tr (scope i hi), hplan.trans planEq, ?_,
    (endian t hr).trans ((endian s rfl).symm.trans little), ordered, wrap, b55⟩
  obtain ⟨o1, o2, o3⟩ := ok
  refine ⟨o1, o2, fun i hi c' hc' => ?_⟩
  rw [hmem]
  exact o3 i hi c' (by rw [← hcfg]; exact hc')

end

/-! ## A store site -/

end IsaWitness.Release.Export.WriteReadyView
