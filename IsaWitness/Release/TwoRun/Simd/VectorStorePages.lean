/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.S3V2.StraddleWriteP
public import IsaWitness.ModelIface.Step.Export.InstructionData.FlatAccess
public import IsaWitness.Release.Export.S3RebuildMem
public import IsaWitness.Release.Export.KitMemDefs
import IsaWitness.ModelIface.Arch.Export.UserWritePlanMem
import IsaWitness.Release.Export.SveV1Closed

/-! One store of a vector register, seen by the page tables. The store may set the access flag or make a writable page dirty.
`writeTaken`: the memory and the registers after it are one `TakenInv` step away from those before. It says nothing about tags.
`sameSeparation`: the bytes of a store stay apart from all descriptors over steps that leave translation and memory as they are.
A proof about a second store starts from these two. That the second store is ready is not proved here. -/
@[expose] public noncomputable section
namespace IsaWitness.Std.Simd
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.ModelIface.ModelFacts IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
open IsaWitness.Release.Export IsaWitness.Release.Export.KitMem
open IsaWitness.Std.Cycle.Proof.S3V2Surge (takenInv_store' takenInv_update_at' takenInv_congr')
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] SveV1Closed.missingSysValid SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] SveV1Closed.s3V2Top_Facts
attribute [local instance] SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] SveV1Closed.step_S3ExecSet
attribute [local instance] SveV1Closed.step_S3ExecChain
attribute [local instance] SveV1Closed.step_S3MemHelpers
attribute [local instance] SveV1Closed.arch_S3Fetch
attribute [local instance] SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] SveV1Closed.s3V2Top_Leaves
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] SveV1Closed.step_UserEndFrame
attribute [local instance] SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] SveV1Closed.step_S3Undef
attribute [local instance] SveV1Closed.arch_S3ProfileOff
attribute [local instance] SveV1Closed.arch_S3Interrupt
attribute [local instance] SveV1Closed.step_S3SyncEnd
attribute [local instance] SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
local instance : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
  IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts

section Taken
variable [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
variable {U : State} {m : Std.ExtHashMap Nat (BitVec 8)} {q : BitVec 64} {c : Translate.Cfg} {ac : Access}

omit hAS in
private theorem okAlt {r : Result} {pa : Nat} {up : Option LeafUpdate} (h : okResult r = some (pa, up)) :
    ∃ alt ∈ r.alts, alt.update = up ∧ ∃ x y z, alt.outcome = .ok pa x y z := by
  unfold okResult at h
  split at h
  · next pa' a g p u' heq =>
    cases h
    exact ⟨_, by rw [heq]; exact List.mem_singleton_self _, rfl, a, g, p, rfl⟩
  · cases h

private theorem walkAligned (c : Translate.Cfg) (m : PhysMem) (va : BitVec 64) :
    ∀ fuel level base perms, base % 8 = 0 → ∀ d ∈ (c.walkFrom m va fuel level base perms).1, d % 8 = 0 := by
  intro fuel
  induction fuel with
  | zero => intro level base perms _ d hd; simp [Translate.Cfg.walkFrom] at hd
  | succ f ih =>
    intro level base perms hbase d hd
    unfold Translate.Cfg.walkFrom at hd
    dsimp only at hd
    split at hd
    · simp at hd
    · simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hAS.descAddr_aligned c level base va hbase
      · split at hd
        · simp at hd
        · split at hd
          · exact ih _ _ _ (hAS.nextTable_aligned c _) d hd
          · split at hd
            · repeat' (split at hd <;> try simp at hd)
              all_goals simp at hd
            · simp at hd

private theorem readsAligned (c : Translate.Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64) :
    ∀ d ∈ (translate c m acc va).reads, d % 8 = 0 := by
  let hPW := (inferInstance : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts)
  by_cases hc : (c.epd || c.vaOutOfRange acc va || c.e0pd) = true
  · unfold translate; simp [hc]
  · rw [hPW.translate_reads c m acc va hc]
    exact walkAligned c m va 4 _ _ _ (hAS.tableBase0_aligned c)

/-- A descriptor update computed from the memory before the store, written into a later memory of the same store. -/
private theorem takenUpdate (h : TakenInv U { U with mem := m }) (hc : cfgAt U q = some c)
    {alt : Alt} (ha : alt ∈ (translate c (memOf U) ac q).alts) {u : LeafUpdate} (hu : alt.update = some u) :
    TakenInv U { U with mem := applyUpdate c.ee m (some u) } := by
  let hSP := (inferInstance : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts)
  have one : TakenInv U { U with mem := applyUpdate c.ee U.mem (some u) } :=
    takenInv_update_at' (S3RebuildMem.takenInv_refl U) hc ha hu rfl rfl
  obtain ⟨a8, ar, -⟩ := hAS.walkUpdateIsFlags c (memOf U) ac q alt u ha hu
  have mo : ∀ k : Std.ExtHashMap Nat (BitVec 8), memOf ({ U with mem := applyUpdate c.ee k (some u) } : State) =
      writeDesc (memOf ({ U with mem := k } : State)) c.ee u.addr u.new := by
    intro k
    unfold memOf
    exact hSP.memOf_applyUpdate c.ee k u
  refine ⟨rfl, fun a ne => ?_, fun y c' ac' hc' d hd => ?_,
    fun a hs => hSP.applyUpdate_isSome c.ee m (some u) a (h.2.2.2 a hs)⟩
  · by_cases e : (applyUpdate c.ee m (some u)).get? a = m.get? a
    · exact h.2.1 a (fun z => ne (e.trans z))
    · refine .inr ⟨q, c, ac, hc, u.addr, ar, ?_⟩
      apply Classical.byContradiction
      intro out
      apply e
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?]
      exact hAS.applyUpdate_get?_outside c.ee m (some u) a fun u' hu' i hi hia => by
        cases hu'; omega
  · obtain ⟨-, hee, -, -⟩ := hAS.cfgAtSharedWalkControls U q y c c' hc hc'
    by_cases hda : d = u.addr
    · subst hda
      have s := one.2.2.1 y c' ac' hc' _ hd
      rw [mo, hee, hAS.readDesc_writeDesc] at s
      rw [mo, hee, hAS.readDesc_writeDesc]
      exact s
    · rw [mo, hee, hAS.readDesc_writeDesc_other _ _ _ _ _ a8 (readsAligned c' _ ac' y d hd) hda]
      exact h.2.2.1 y c' ac' hc' d hd

private theorem takenByte (hB : DataMemoryBacked U) (h : TakenInv U { U with mem := m }) (hc : cfgAt U q = some c)
    (data : ac.fetch = false) (wr : ac.write = true) {alt : Alt} (ha : alt ∈ (translate c (memOf U) ac q).alts)
    {pa : Nat} {x : Attrs} {y z : Bool} (ho : alt.outcome = .ok pa x y z) (b : BitVec 8) :
    TakenInv U { U with mem := m.insert pa b } := by
  refine takenInv_store' (n := 1) hB h hc data wr ha ho b (fun i hi => ?_) rfl ?_
  · have : i = 0 := by omega
    subst this
    rfl
  · have e : BitVec.extractLsb' 0 8 b = b := by simp
    simp [IsaWitness.Std.Mem.Store.storeBytes, List.ofFn_succ, e]

private theorem takenFold (hB : DataMemoryBacked U) (values : Nat → BitVec 8) :
    ∀ (xs : List (Nat × Option LeafUpdate)) (k : Nat) (m : Std.ExtHashMap Nat (BitVec 8)),
      (∀ p ∈ xs, ∃ (q : BitVec 64) (al : Bool), cfgAt U q = some c ∧
        okResult (translate c (memOf U) ⟨false, false, true, al⟩ q) = some p) →
      TakenInv U { U with mem := m } →
      TakenInv U { U with mem := (xs.zipIdx k).foldl (fun m (p, i) => (applyUpdate c.ee m p.2).insert p.1 (values i)) m } := by
  intro xs
  induction xs with
  | nil => intro k m _ h; exact h
  | cons p xs ih =>
    intro k m hp h
    simp only [List.zipIdx_cons, List.foldl_cons]
    refine ih (k + 1) _ (fun r hr => hp r (List.mem_cons_of_mem _ hr)) ?_
    obtain ⟨q, al, hc, hr⟩ := hp p List.mem_cons_self
    obtain ⟨pa, up⟩ := p
    obtain ⟨alt, ha, hu, x, y, z, ho⟩ := okAlt hr
    have next : TakenInv U { U with mem := applyUpdate c.ee m up } := by
      cases up with
      | none => exact h
      | some u => exact takenUpdate h hc ha hu
    exact takenByte hB next hc rfl rfl ha ho _

end Taken

variable {st mid : State} {va : BitVec 64} {n : Nat}

/-- **One vector store is one `TakenInv` step**, whatever it does to the flags of its page. The tags are taken from the state
before: nothing is said about them. -/
theorem writeTaken {U : State} {acc : AccessDescriptor} (hB : DataMemoryBacked U)
    (wr : IsaWitness.Std.Leak.WriteReady st va acc n false false) (plain : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (hr : st.regs = U.regs) (hm : st.mem = U.mem) (v : BitVec (n * 8))
    (run : (Mem.Call.write va n acc v).run st = .ok () mid) : TakenInv U { mid with tags := U.tags } := by
  obtain ⟨C, plan, I, A, M, size, -, scope, planEq, planOk, little, -, -, -⟩ := wr
  have hmem := IsaWitness.Std.Mem.Store.storePlanMem I A M size (fun h => Bool.noConfusion h) scope
    planEq planOk little (fun h => by rw [plain] at h; cases h) (Or.inr (Or.inr ⟨rfl, rfl, run⟩))
  have cU : ∀ q, cfgAt U q = cfgAt st q := fun q =>
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only st U q hr.symm
  have mo : memOf st = memOf U := by unfold memOf; rw [hm]
  have len := IsaWitness.Std.Leak.PlanProof.write_length planEq
  have entries : ∀ p ∈ plan, ∃ (q : BitVec 64) (al : Bool), cfgAt U q = some C ∧
      okResult (translate C (memOf U) ⟨false, false, true, al⟩ q) = some p := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have hn : j < n := by omega
    have e := IsaWitness.Std.Leak.PlanProof.writeEntry planEq (fun i hi => (scope i hi).cfg) hn
    rw [mo, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at e
    exact ⟨_, _, (cU _).trans (scope j hn).cfg, e⟩
  have ti := takenFold hB (fun i => (v.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8) plan 0 U.mem entries
    (S3RebuildMem.takenInv_refl U)
  rw [hm] at hmem
  refine takenInv_congr' ?_ ?_ ti
  · exact hmem
  · rfl

/-- Address translation at stage 1 is on for a vector access exactly when it is on for an ordinary one. -/
theorem s1Same {r : Regime} (hv1 : Translate.isV1Regime r = true) (u : State) :
    Translate.runVal (AArch64_S1Enabled r .AccessType_ASIMD) u =
      Translate.runVal (AArch64_S1Enabled r .AccessType_GPR) u := by
  cases r <;> simp only [Translate.isV1Regime] at hv1
  all_goals try cases hv1
  all_goals rfl

/-- With the same translation and the same memory, the bytes stay apart from all descriptors. -/
theorem sameSeparation {b : BitVec 64} (sep : ReadDescDisjoint st) (na : WriteNoAlias st b n)
    (cfg : ∀ q, cfgAt mid q = cfgAt st q) (mo : memOf mid = memOf st) :
    ReadDescDisjoint mid ∧ WriteNoAlias mid b n := by
  have pa : ∀ q, el0ReadPA? mid q = el0ReadPA? st q := by
    intro q
    unfold el0ReadPA?
    rw [cfg q, mo]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q y c p hc hp d hd k hk
    rw [mo] at hd
    exact sep q y c p ((cfg y).symm.trans hc) ((pa q).symm.trans hp) d hd k hk
  · intro q lo j hj p hp hq
    exact na.1 q lo j hj p ((pa _).symm.trans hp) ((pa q).symm.trans hq)
  · intro j hj p hp y c ac hc d hd
    rw [mo] at hd
    exact na.2.1 j hj p ((pa _).symm.trans hp) y c ac ((cfg y).symm.trans hc) d hd
  · intro q p lo hp j hj c ac hc d hd
    rw [mo] at hd
    exact na.2.2 q p lo ((pa _).symm.trans hp) j hj c ac ((cfg _).symm.trans hc) d hd

end IsaWitness.Std.Simd
end
