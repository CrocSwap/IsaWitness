/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairRetrySupply
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DataAbort
public import IsaWitness.ModelIface.Arch.Interface.UserEntryFlags
public import IsaWitness.ModelIface.Arch.Interface.UserEntryVlow
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.Cycle.Interface.Kit

/-!
# D2713 E-IW Part 2: Unified Scalar/Pair-Quantity Dichotomies & Fault Projections (`ScalarLdpSupply`)

Provides:
1. `memRead2_scalar_dichotomy` and `memRead2_pairQuantity_dichotomy`, `memSet2_scalar_dichotomy`
   and `memSet2_pairQuantity_dichotomy`: 2-way dichotomies for single non-crossing (`inQuantity16`)
   `Mem_read__2` / `Mem_set__2`, carrying exact `ReadPost`/`StorePost` on `.ok` and concrete
   `DataAbortWitness` + `terminal` on `.error`.
2. `SavedUserSpsr`: saved `NZCV`, `IL`, and (under feature bits) `DIT`, `SSBS`, `BTYPE` in
   `SPSR_EL{el}` for `el = EL1 ∨ el = EL2` (no fixed handoff EL).
3. `AbortUserProjection` and `dataAbort_entry_projection`: discharges `DataAbortEntryMem` under
   `CycleExecReady s ∧ ExecFrame s.regs` with full user-register preservation (`ELR`, `SPSR`,
   all 31 GPRs, unchanged `SP_EL0`, `TPIDR_EL0`, `TPIDRRO_EL0`, `FPCR`, `FPSR`, low 128-bit `V`),
   exact physical memory/tag frame (`tE.mem = applyUpdate c.ee s.mem alt.update ∧ tE.tags = s.tags`),
   and `SyncEnd` epilogue readiness.
4. `abortUserProjection_through_userEnd`: lifts `AbortUserProjection` through `userEnd` (used when
   `execHandler` catches `Error_ExceptionTaken ()` inside `machineTop`), preserving all projected
   fields and physical memory/tags.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.SimdAccess
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.ModelIface.Model

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

/-! ## 1. Non-crossing scalar & pair-quantity dichotomies -/

section QuantityDichotomy
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- **2-way dichotomy for scalar non-crossing (`inQuantity16`) `Mem_read__2`** (`pair = false`,
`n ∈ {1,2,4,8,16}`): commits with exact `ReadPost`, or aborts with `DataAbortWitness` + `terminal`. -/
theorem memRead2_scalar_dichotomy {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (gpr : acc.acctype = .AccessType_GPR)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false) (memory : MemPremises s)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (entry : DataAbortEntryMem terminal s c acc (IsAligned__1 va n) va) :
    (∃ value final, Mem_read__2 va n acc false false s = .ok value final ∧
      ReadPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va)
        c.ee n value final) ∨
    (∃ final, Mem_read__2 va n acc false false s = .error (.User (.Error_ExceptionTaken ())) final ∧
      DataAbortWitness s c acc (IsAligned__1 va n) va final ∧ terminal final) := by
  have hAl : IsAligned__1 va n = isAligned va n := by
    cases ha : isAligned va n with
    | false => exact isAligned1_false va n width ha
    | true => exact isAligned1_of va n (by omega) (by unfold isAligned at ha; simpa using ha)
  have notFetch : (accessOf acc (IsAligned__1 va n)).fetch = false := by
    unfold accessOf; rw [gpr]; rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc (IsAligned__1 va n)) va notFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
      rw [gpr]; rfl
    have chunks : ∀ selected ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
            ∀ i < n, ((applyUpdate c.ee s.mem selected.update).get? (pa + i)).isSome := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      obtain ⟨ordinary, wrap, bytes⟩ := ram alt (by rw [singleton]; exact List.mem_singleton_self _)
        pa attrs ng gp outcome
      exact ⟨pa, attrs, ng, gp, outcome, ordinary, wrap,
        fun i hi => Option.isSome_iff_exists.mpr (bytes i hi)⟩
    obtain ⟨value, final, completed, post⟩ :=
      memRead2_quantity_run (pair := false) (hi := false) scope data memory
        width (fun h => by cases h) quantity (aligned := isAligned va n) rfl noHalves little
        (by rwa [← hAl]) (by rw [unordered]; intro impossible; cases impossible)
    exact Or.inl ⟨value, final, completed, by rwa [hAl]⟩
  · refine Or.inr
      (memRead2_data_quantity_fault_taken_with_terminal
        (terminal := fun final => DataAbortWitness s c acc (IsAligned__1 va n) va final ∧ terminal final)
        memory width (by rw [gpr]; rfl) false ?_ quantity ?_)
    · intro t frame
      simpa only [Bool.false_eq_true, ite_false, hAl] using
        (readAlignGate scope data memory frame.1 (n := n) (va := va)
          (aligned := isAligned va n) (by rw [unordered]; intro h; cases h))
    · simpa only [Bool.false_eq_true, ite_false] using
        (translateData_fault_taken_with_mem (n := n) scope (.inl gpr) (IsAligned__1 va n)
          faults entry)

/-- **2-way dichotomy for non-crossing pair (`inQuantity16`) `Mem_read__2`** (`pair = true`,
`n ∈ {8,16}`): commits with exact `ReadPost`, or aborts with `DataAbortWitness` + `terminal`. -/
theorem memRead2_pairQuantity_dichotomy {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (gpr : acc.acctype = .AccessType_GPR)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false) (memory : MemPremises s)
    (width : n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (entry : DataAbortEntryMem terminal s c acc (isAligned va (n / 2)) va) :
    (∃ value final, Mem_read__2 va n acc true false s = .ok value final ∧
      ReadPost s (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va)
        c.ee n value final) ∨
    (∃ final, Mem_read__2 va n acc true false s = .error (.User (.Error_ExceptionTaken ())) final ∧
      DataAbortWitness s c acc (isAligned va (n / 2)) va final ∧ terminal final) := by
  have size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  have notFetch : (accessOf acc (isAligned va (n / 2))).fetch = false := by
    unfold accessOf; rw [gpr]; rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc (isAligned va (n / 2))) va notFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
      rw [gpr]; rfl
    have chunks : ∀ selected ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
            ∀ i < n, ((applyUpdate c.ee s.mem selected.update).get? (pa + i)).isSome := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      obtain ⟨ordinary, wrap, bytes⟩ := ram alt (by rw [singleton]; exact List.mem_singleton_self _)
        pa attrs ng gp outcome
      exact ⟨pa, attrs, ng, gp, outcome, ordinary, wrap,
        fun i hi => Option.isSome_iff_exists.mpr (bytes i hi)⟩
    obtain ⟨value, final, completed, post⟩ :=
      memRead2_quantity_run (pair := true) (hi := false) scope data memory
        size (fun _ => width) quantity (aligned := isAligned va (n / 2)) rfl noHalves little chunks
        (by rw [unordered]; intro impossible; cases impossible)
    exact Or.inl ⟨value, final, completed, post⟩
  · refine Or.inr
      (memRead2_data_quantity_fault_taken_with_terminal
        (terminal := fun final => DataAbortWitness s c acc (isAligned va (n / 2)) va final ∧ terminal final)
        memory size (by rw [gpr]; rfl) true ?_ quantity ?_)
    · intro t frame
      simpa only [ite_true, pairAlign width] using
        (readAlignGate scope data memory frame.1 (n := n) (va := va)
          (aligned := isAligned va (n / 2)) (by rw [unordered]; intro h; cases h))
    · simpa only [ite_true, pairAlign width] using
        (translateData_fault_taken_with_mem (n := n) scope (.inl gpr) (isAligned va (n / 2))
          faults entry)

/-- **2-way dichotomy for scalar non-crossing (`inQuantity16`) `Mem_set__2`** (`pair = false`,
`n ∈ {1,2,4,8,16}`): commits with exact `StorePost`, or aborts with `DataAbortWitness` + `terminal`. -/
theorem memSet2_scalar_dichotomy {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (store : StoreAcc acc)
    (gpr : acc.acctype = .AccessType_GPR) (memory : MemPremises s) (value : BitVec (n * 8))
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (entry : DataAbortEntryMem terminal s c acc (IsAligned__1 va n) va) :
    (∃ final, Mem_set__2 va n acc false false value s = .ok () final ∧
      StorePost s (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va)
        c.ee n (Sail.BitVec.castWidth value) final) ∨
    (∃ final, Mem_set__2 va n acc false false value s = .error (.User (.Error_ExceptionTaken ())) final ∧
      DataAbortWitness s c acc (IsAligned__1 va n) va final ∧ terminal final) := by
  have notFetch : (accessOf acc (IsAligned__1 va n)).fetch = false := by
    unfold accessOf; rw [gpr]; rfl
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
    rw [gpr]; rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc (IsAligned__1 va n)) va notFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunks : ∀ selected ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        ram alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    cases aligned : isAligned va n
    · have modelAligned := isAligned1_false va n width aligned
      obtain ⟨u, final, completed, post⟩ :=
        memSet2_unalignedQ_run false value scope store memory width aligned quantity little
          (by simpa only [modelAligned] using chunks) noHalves
      cases u
      exact Or.inl ⟨final, completed, by
        simpa only [modelAligned, castWidth_eq_cast (Nat.mul_comm _ _)] using post⟩
    · have modelAligned : IsAligned__1 va n = true :=
        isAligned1_of va n (by omega) (by unfold isAligned at aligned; simpa using aligned)
      obtain ⟨u, final, completed, post⟩ :=
        memSet2_alignedTransfer_run false false value scope store.gpr store.plain.2.1 memory width
          aligned quantity (by simp) little (by simpa only [modelAligned] using chunks) noHalves
      cases u
      exact Or.inl ⟨final, completed, by
        simpa only [modelAligned, castWidth_eq_cast (Nat.mul_comm _ _)] using post⟩
  · exact Or.inr
      (memSet2_data_quantity_fault_taken_with_terminal
        (terminal := fun final => DataAbortWitness s c acc (IsAligned__1 va n) va final ∧ terminal final)
        scope store memory noHalves value false width quantity little
        (translateData_fault_taken_with_mem (n := n) scope (.inl gpr) (IsAligned__1 va n)
          faults entry))

/-- **2-way dichotomy for non-crossing pair (`inQuantity16`) `Mem_set__2`** (`pair = true`,
`n ∈ {8,16}`): commits with exact `StorePost`, or aborts with `DataAbortWitness` + `terminal`. -/
theorem memSet2_pairQuantity_dichotomy {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (store : StoreAcc acc)
    (gpr : acc.acctype = .AccessType_GPR) (memory : MemPremises s) (value : BitVec (n * 8))
    (width : n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (entry : DataAbortEntryMem terminal s c acc (isAligned va (n / 2)) va) :
    (∃ final, Mem_set__2 va n acc true false value s = .ok () final ∧
      PairPost s (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va)
        c.ee n (Sail.BitVec.castWidth value) final) ∨
    (∃ final, Mem_set__2 va n acc true false value s = .error (.User (.Error_ExceptionTaken ())) final ∧
      DataAbortWitness s c acc (isAligned va (n / 2)) va final ∧ terminal final) := by
  have size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  have notFetch : (accessOf acc (isAligned va (n / 2))).fetch = false := by
    unfold accessOf; rw [gpr]; rfl
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
    rw [gpr]; rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc (isAligned va (n / 2))) va notFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunks : ∀ selected ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        ram alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    cases aligned : isAligned va (n / 2)
    · obtain ⟨u, final, completed, post⟩ :=
        memSet2_unalignedPairQ_run false value scope store memory width aligned quantity little
          (by simpa only [aligned] using chunks) noHalves
      cases u
      obtain ⟨alt, halt, pa, a, g, p, hok, hr, hm, -, -, hc, hcy, ho, ht⟩ := post
      exact Or.inl ⟨final, completed, by
        rw [castWidth_eq_cast (Nat.mul_comm _ _)]
        exact ⟨alt, halt, pa, a, g, p, hok, hr, hm, hc, hcy, ho, ht⟩⟩
    · have natural : va.toNat % (n / 2) = 0 := by unfold isAligned at aligned; simpa using aligned
      obtain ⟨u, final, completed, post⟩ :=
        memSet2_pairQ_run false value scope store memory width natural quantity little
          (by simpa only [aligned] using chunks) noHalves
      cases u
      exact Or.inl ⟨final, completed, by
        simpa only [castWidth_eq_cast (Nat.mul_comm _ _)] using post⟩
  · exact Or.inr
      (memSet2_data_quantity_fault_taken_with_terminal
        (terminal := fun final => DataAbortWitness s c acc (isAligned va (n / 2)) va final ∧ terminal final)
        scope store memory noHalves value true size quantity little
        (by simpa only [ite_true, pairAlign width] using
          (translateData_fault_taken_with_mem (n := n) scope (.inl gpr) (isAligned va (n / 2))
            faults entry)))

end QuantityDichotomy

/-! ## 2. Full user-register + physical-memory fault projection (arbitrary target EL1/EL2) -/

/-- Saved user PSTATE bits in `spsr` (`NZCV`, `IL`, plus `DIT`, `SSBS`, `BTYPE` when enabled). -/
def SavedUserSpsr (r : Regs) (spsr : BitVec 64) : Prop :=
  spsr.extractLsb' 31 1 = r.PSTATE.N ∧
  spsr.extractLsb' 30 1 = r.PSTATE.Z ∧
  spsr.extractLsb' 29 1 = r.PSTATE.C ∧
  spsr.extractLsb' 28 1 = r.PSTATE.V ∧
  spsr.extractLsb' 20 1 = r.PSTATE.IL ∧
  (featureAt r .FEAT_DIT = true → spsr.extractLsb' 24 1 = r.PSTATE.DIT) ∧
  (featureAt r .FEAT_SSBS = true → spsr.extractLsb' 12 1 = r.PSTATE.SSBS) ∧
  (featureAt r .FEAT_BTI = true → spsr.extractLsb' 10 2 = r.PSTATE.BTYPE ∨ spsr.extractLsb' 10 2 = 0#2)

/-- Full user-state + physical-memory projection of a synchronous data abort from `s` into `t`
at target exception level `el ∈ {EL1, EL2}` (no fixed handoff EL). -/
def AbortUserProjection (s : State) (c : Cfg) (acc : AccessDescriptor) (aligned : Bool)
    (va : BitVec 64) (t : State) : Prop :=
  ∃ (el : BitVec 2) (alt : Alt),
    (el = 1#2 ∨ el = 2#2) ∧
    alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts ∧
    (∃ kind level, alt.outcome = .fault kind level) ∧
    t.regs.PSTATE.EL = el ∧
    t.regs.bank_BitVec_64 (elrOf el) = s.regs._PC ∧
    SavedUserSpsr s.regs (t.regs.bank_BitVec_64 (spsrOf el)) ∧
    (∀ i : Fin 31, t.regs.gpr[i] = s.regs.gpr[i]) ∧
    t.regs.SP_EL0 = s.regs.SP_EL0 ∧
    t.regs.bank_BitVec_64 .TPIDR_EL0 = s.regs.bank_BitVec_64 .TPIDR_EL0 ∧
    t.regs.bank_BitVec_64 .TPIDRRO_EL0 = s.regs.bank_BitVec_64 .TPIDRRO_EL0 ∧
    t.regs.FPCR = s.regs.FPCR ∧
    t.regs.FPSR = s.regs.FPSR ∧
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
    t.mem = applyUpdate c.ee s.mem alt.update ∧
    t.tags = s.tags ∧
    (∀ q : Nat, (∀ lu, alt.update = some lu → ¬ (lu.addr ≤ q ∧ q < lu.addr + 8)) →
      t.mem.get? q = s.mem.get? q)

/-- `AbortUserProjection` together with `userEnd` epilogue readiness (so `userEnd` can run
immediately after `execHandler` catches `Error_ExceptionTaken ()`). -/
def AbortUserProjectionReady (s : State) (c : Cfg) (acc : AccessDescriptor) (aligned : Bool)
    (va : BitVec 64) (tE : State) : Prop :=
  AbortUserProjection s c acc aligned va tE ∧
  Register.ShouldAdvanceIT.get tE.regs = Register.ShouldAdvanceIT.get s.regs ∧
  tE.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» ∧
  Register.SPESampleInFlight.get tE.regs = false ∧
  (tE.regs.ShouldAdvanceSS = true →
    featureAt tE.regs .FEAT_RME = false ∧ haveEL tE.regs EL3 = true ∧
    _get_SCR_EL3_Type_NS (Register.SCR_EL3.get tE.regs) = 1#1 ∧
    noAArch32Above tE.regs ∧ featureAt tE.regs .FEAT_AA64EL0 = true ∧
    (tE.regs.PSTATE.EL = EL2 → el2At tE.regs = true) ∧
    _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get tE.regs) = 0#1)

private theorem extract_update_disjoint (x : BitVec 64) (lo w i n : Nat) (y : BitVec n)
    (h : i + n ≤ lo ∨ lo + w ≤ i) (hbound : lo + w ≤ 64) :
    (Sail.BitVec.updateSubrange' x i n y).extractLsb' lo w = x.extractLsb' lo w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hlt : lo + j < 64 := by omega
  simp only [Sail.BitVec.updateSubrange', BitVec.getLsbD_extractLsb', hj, decide_true,
    Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hlt]
  by_cases he : lo + j < i
  · simp [he]
  · have ho : ¬ lo + j - i < n := by omega
    simp [he, ho, BitVec.getLsbD_of_ge y _ (by omega : n ≤ lo + j - i)]

private theorem extract_update_cond (x : BitVec 64) (lo w i n : Nat) (y : BitVec n)
    (p : Prop) [Decidable p] (h : i + n ≤ lo ∨ lo + w ≤ i) (hbound : lo + w ≤ 64) :
    (if p then Sail.BitVec.updateSubrange' x i n y else x).extractLsb' lo w = x.extractLsb' lo w := by
  split
  · exact extract_update_disjoint x lo w i n y h hbound
  · rfl

private theorem extract_update_hit (x : BitVec 64) (lo w : Nat) (y : BitVec w)
    (hbound : lo + w ≤ 64) :
    (Sail.BitVec.updateSubrange' x lo w y).extractLsb' lo w = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have he : ¬ lo + j < lo := by omega
  have small : lo + j < 64 := by omega
  simp only [Sail.BitVec.updateSubrange', BitVec.getLsbD_extractLsb', hj, decide_true,
    Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, small,
    Nat.add_sub_cancel_left, he]
  simp [hj, show j < 64 by omega]

private theorem factor_ok_ite' {ε σ α : Type} (c : Prop) [Decidable c] (a b : α) (s : σ) :
    (if c then (EStateM.Result.ok a s : EStateM.Result ε σ α) else .ok b s) =
      .ok (if c then a else b) s := by
  split <;> rfl

private theorem bit_id (b : BitVec 1) : Bit b = b := by revert b; decide

private theorem savedUserSpsr_of_reads [IsaWitness.ModelIface.Step.StepFacts]
    [hFlags : IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    {s : State} {el : BitVec 2} {rec : ExceptionRecord} {off : Int}
    {q : EntryQ} {d : EntryDraws}
    (hRW : s.regs.PSTATE.nRW = 0#1)
    (hreads : q.Reads el rec off s) :
    SavedUserSpsr s.regs (entrySpsr q rec d) := by
  have hp : Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s q.psr := hreads.1
  obtain ⟨hN, hZ, hC, hV⟩ := hFlags.entrySpsrNzcv s q.psr q rec d hRW hp rfl
  have hMode : UsingAArch32 () s = .ok false s := by
    rcases usingAArch32_nrw0 s hRW with hok | ⟨m, herr⟩
    · exact hok
    · simp only [Query, GetPSRFromPSTATE, bind, EStateM.bind, herr] at hp; cases hp
  simp [Query, GetPSRFromPSTATE, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply,
    hMode, hRW, HavePANExt, HaveMTEExt, HaveGCS, HaveDITExt, HaveUAOExt, HaveFeatNMI,
    HaveSSBSExt, HaveBTIExt, sail_ite_apply, factor_ok_ite', ArmFull.assert, PreSail.assert,
    feature_run] at hp
  refine ⟨hN, hZ, hC, hV, ?_, ?_, ?_, ?_⟩
  · unfold entrySpsr Sail.BitVec.updateSubrange
    rw [extract_update_cond _ _ _ _ _ _ _ (by decide) (by decide),
      extract_update_cond _ _ _ _ _ _ _ (by decide) (by decide), ← hp]
    simp only [Sail.BitVec.update, Sail.BitVec.updateSubrange]
    repeat' first
      | rw [extract_update_hit _ _ _ _ (by decide)]
      | rw [extract_update_cond _ _ _ _ _ _ _ (by decide) (by decide)]
      | rw [extract_update_disjoint _ _ _ _ _ _ (by decide) (by decide)]
    exact bit_id _
  · intro hdit
    unfold entrySpsr Sail.BitVec.updateSubrange
    rw [extract_update_cond _ _ _ _ _ _ _ (by decide) (by decide),
      extract_update_cond _ _ _ _ _ _ _ (by decide) (by decide), ← hp]
    simp only [Sail.BitVec.update, Sail.BitVec.updateSubrange, hdit, ↓reduceIte]
    repeat' first
      | rw [extract_update_hit _ _ _ _ (by decide)]
      | rw [extract_update_cond _ _ _ _ _ _ _ (by decide) (by decide)]
      | rw [extract_update_disjoint _ _ _ _ _ _ (by decide) (by decide)]
    exact bit_id _
  · intro hssbs
    unfold entrySpsr Sail.BitVec.updateSubrange
    rw [extract_update_cond _ _ _ _ _ _ _ (by decide) (by decide),
      extract_update_cond _ _ _ _ _ _ _ (by decide) (by decide), ← hp]
    simp only [Sail.BitVec.update, Sail.BitVec.updateSubrange, hssbs, ↓reduceIte]
    repeat' first
      | rw [extract_update_hit _ _ _ _ (by decide)]
      | rw [extract_update_cond _ _ _ _ _ _ _ (by decide) (by decide)]
      | rw [extract_update_disjoint _ _ _ _ _ _ (by decide) (by decide)]
    exact bit_id _
  · intro hbti
    unfold entrySpsr
    dsimp only
    split
    · right
      exact extract_update_hit _ 10 2 0b00#2 (by decide)
    · left
      unfold Sail.BitVec.updateSubrange
      rw [extract_update_cond _ _ _ _ _ _ _ (by decide) (by decide), ← hp]
      simp only [Sail.BitVec.update, Sail.BitVec.updateSubrange, hbti, ↓reduceIte]
      repeat' first
        | rw [extract_update_hit _ _ _ _ (by decide)]
        | rw [extract_update_cond _ _ _ _ _ _ _ (by decide) (by decide)]
        | rw [extract_update_disjoint _ _ _ _ _ _ (by decide) (by decide)]

private theorem loc_of_restore {fp : Footprint} {l : Loc}
    (hd : ∀ w ∈ fp, LocAlg.overlap l w = false) {a b : Regs}
    (h : Footprint.restore fp a b = a) : l.copy b a = a := by
  have e := LocAlg.copy_restore_comm hd b a b
  rw [h, LocAlg.copy_self, h] at e
  exact e

private theorem entryFp_disjoint_user (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2) :
    (∀ i : Fin 31, ∀ w ∈ entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe),
      LocAlg.overlap (.gpr i) w = false) ∧
    (∀ w ∈ entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe),
      LocAlg.overlap (.field .SP_EL0) w = false) ∧
    (∀ w ∈ entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe),
      LocAlg.overlap (.bBitVec_64 .TPIDR_EL0) w = false) ∧
    (∀ w ∈ entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe),
      LocAlg.overlap (.bBitVec_64 .TPIDRRO_EL0) w = false) ∧
    (∀ w ∈ entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe),
      LocAlg.overlap (.field .FPCR) w = false) ∧
    (∀ w ∈ entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe),
      LocAlg.overlap (.field .FPSR) w = false) := by
  rcases hel with rfl | rfl
  · refine ⟨fun i w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
    · have h : (List.finRange 31).all (fun i =>
        (entryFootprint 1#2 (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).all
          (fun w => !LocAlg.overlap (.gpr i) w)) = true := by decide +kernel
      have h1 := List.all_eq_true.mp h i (List.mem_finRange i)
      simpa using List.all_eq_true.mp h1 w hw
    · have h : (entryFootprint 1#2 (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).all
        (fun w => !LocAlg.overlap (.field .SP_EL0) w) = true := by decide +kernel
      simpa using List.all_eq_true.mp h w hw
    · have h : (entryFootprint 1#2 (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).all
        (fun w => !LocAlg.overlap (.bBitVec_64 .TPIDR_EL0) w) = true := by decide +kernel
      simpa using List.all_eq_true.mp h w hw
    · have h : (entryFootprint 1#2 (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).all
        (fun w => !LocAlg.overlap (.bBitVec_64 .TPIDRRO_EL0) w) = true := by decide +kernel
      simpa using List.all_eq_true.mp h w hw
    · have h : (entryFootprint 1#2 (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).all
        (fun w => !LocAlg.overlap (.field .FPCR) w) = true := by decide +kernel
      simpa using List.all_eq_true.mp h w hw
    · have h : (entryFootprint 1#2 (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).all
        (fun w => !LocAlg.overlap (.field .FPSR) w) = true := by decide +kernel
      simpa using List.all_eq_true.mp h w hw
  · refine ⟨fun i w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
    · have h : (List.finRange 31).all (fun i =>
        (entryFootprint 2#2 (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).all
          (fun w => !LocAlg.overlap (.gpr i) w)) = true := by decide +kernel
      have h1 := List.all_eq_true.mp h i (List.mem_finRange i)
      simpa using List.all_eq_true.mp h1 w hw
    · have h : (entryFootprint 2#2 (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).all
        (fun w => !LocAlg.overlap (.field .SP_EL0) w) = true := by decide +kernel
      simpa using List.all_eq_true.mp h w hw
    · have h : (entryFootprint 2#2 (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).all
        (fun w => !LocAlg.overlap (.bBitVec_64 .TPIDR_EL0) w) = true := by decide +kernel
      simpa using List.all_eq_true.mp h w hw
    · have h : (entryFootprint 2#2 (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).all
        (fun w => !LocAlg.overlap (.bBitVec_64 .TPIDRRO_EL0) w) = true := by decide +kernel
      simpa using List.all_eq_true.mp h w hw
    · have h : (entryFootprint 2#2 (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).all
        (fun w => !LocAlg.overlap (.field .FPCR) w) = true := by decide +kernel
      simpa using List.all_eq_true.mp h w hw
    · have h : (entryFootprint 2#2 (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).all
        (fun w => !LocAlg.overlap (.field .FPSR) w) = true := by decide +kernel
      simpa using List.all_eq_true.mp h w hw

private theorem applyUpdate_get?_outside' (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8))
    (u : Option LeafUpdate) (q : Nat)
    (h : ∀ lu, u = some lu → ¬ (lu.addr ≤ q ∧ q < lu.addr + 8)) :
    (applyUpdate ee m u).get? q = m.get? q := by
  cases u with
  | none => rfl
  | some lu =>
    have hq := h lu rfl
    unfold applyUpdate
    dsimp only
    have go : ∀ (k : Nat) (acc : Std.ExtHashMap Nat (BitVec 8)),
        k ≤ 8 → acc.get? q = m.get? q →
        (List.foldl
          (fun a i => a.insert (lu.addr + i)
            (BitVec.ofNat 8 (lu.new.toNat >>> (8 * if ee = true then 7 - i else i))))
          acc (List.range k)).get? q = m.get? q := by
      intro k
      induction k with
      | zero => intro acc _ hacc; exact hacc
      | succ k ih =>
        intro acc hk hacc
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hne : (lu.addr + k == q) = false := beq_false_of_ne (by omega)
        rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, hne]
        simp only [Bool.false_eq_true, ↓reduceIte, ← Std.ExtHashMap.get?_eq_getElem?]
        exact ih acc (by omega) hacc
    exact go 8 m (Nat.le_refl 8) rfl

/-- **Discharges `DataAbortEntryMem (AbortUserProjectionReady ...)`** under `CycleExecReady s` and
`ExecFrame s.regs` (no fixed handoff EL: supports both EL1 and EL2 targets, projecting `ELR`,
`SPSR` saved flags, all 31 GPRs, `SP_EL0`, TLS `TPIDR_EL0`/`TPIDRRO_EL0`, `FPCR`/`FPSR`, low
128-bit `V`, and exact physical memory/tag frame). -/
theorem dataAbort_entry_projection [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [hVlow : IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    {s : State} {c : Cfg} {acc : AccessDescriptor} {aligned : Bool} {va : BitVec 64}
    (ready : CycleExecReady s) (frame : ExecFrame s.regs)
    (a64 : s.regs.PSTATE.nRW = 0#1)
    (data : (acc.acctype == .AccessType_IFETCH) = false)
    (tagsEq : ∀ (before : State), before.regs = s.regs → before.tags = s.tags) :
    DataAbortEntryMem (AbortUserProjectionReady s c acc aligned va) s c acc aligned va := by
  intro fault before alt halt hfault hshape hacc hregs hmem
  have not16 : s.regs.«__ThisInstrEnc» ≠ .__T16 := by rw [frame.2]; intro e; cases e
  obtain ⟨el, rec, entry, tE, hel, hrec, hERegs, hEMem, hETags, _, hCtx, hQuiet, hTake, hAbort, hEL,
    hReceipt, hIT, hEnc, hSpe, hSS⟩ :=
    IsaWitness.ModelIface.Step.S3DataAbort.dataAbort_take_log s before va fault ready
      frame.1.1 frame.1.2.1 frame.1.2.2 not16 hregs hshape (by rw [hacc]; exact data)
  obtain ⟨q, d, hReads, hElr, hSpsr, _, _, _, hRestore, hTMem, hTTags⟩ := hReceipt
  have hSpsrSaved : SavedUserSpsr s.regs (tE.regs.bank_BitVec_64 (spsrOf el)) := by
    rw [hSpsr, ← hERegs]
    exact savedUserSpsr_of_reads (by rw [hERegs]; exact a64) hReads
  obtain ⟨hDGpr, hDSp, hDTls, hDTlsRo, hDFpcr, hDFpsr⟩ := entryFp_disjoint_user el hel
  have hGpr : ∀ i : Fin 31, tE.regs.gpr[i] = s.regs.gpr[i] := by
    intro i
    have e := congrArg (fun r : Regs => r.gpr[i]) (loc_of_restore (hDGpr i) hRestore)
    simpa [Loc.copy, hERegs] using e
  have hSp : tE.regs.SP_EL0 = s.regs.SP_EL0 := by
    have e := congrArg (fun r : Regs => r.SP_EL0) (loc_of_restore hDSp hRestore)
    simpa [Loc.copy, hERegs] using e
  have hTls : tE.regs.bank_BitVec_64 .TPIDR_EL0 = s.regs.bank_BitVec_64 .TPIDR_EL0 := by
    have e := congrArg (fun r : Regs => r.bank_BitVec_64 .TPIDR_EL0) (loc_of_restore hDTls hRestore)
    simpa [Loc.copy, hERegs] using e
  have hTlsRo : tE.regs.bank_BitVec_64 .TPIDRRO_EL0 = s.regs.bank_BitVec_64 .TPIDRRO_EL0 := by
    have e := congrArg (fun r : Regs => r.bank_BitVec_64 .TPIDRRO_EL0) (loc_of_restore hDTlsRo hRestore)
    simpa [Loc.copy, hERegs] using e
  have hFpcr : tE.regs.FPCR = s.regs.FPCR := by
    have e := congrArg (fun r : Regs => r.FPCR) (loc_of_restore hDFpcr hRestore)
    simpa [Loc.copy, hERegs] using e
  have hFpsr : tE.regs.FPSR = s.regs.FPSR := by
    have e := congrArg (fun r : Regs => r.FPSR) (loc_of_restore hDFpsr hRestore)
    simpa [Loc.copy, hERegs] using e
  have hV : ∀ i : Fin 32, (tE.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128 := by
    intro i
    have hv := hVlow.low el rec before.regs._PC 0 entry hCtx hQuiet (.Error_ExceptionTaken ()) tE hTake i
    rwa [hERegs] at hv
  have hMemFinal : tE.mem = applyUpdate c.ee s.mem alt.update := by
    rw [hTMem, hEMem, hmem]
  have hTagsFinal : tE.tags = s.tags := by
    rw [hTTags, hETags, tagsEq before hregs]
  refine ⟨tE, hAbort, ⟨el, alt, hel, halt, hfault, hEL, by rw [hElr, hregs], hSpsrSaved,
    hGpr, hSp, hTls, hTlsRo, hFpcr, hFpsr, hV, hMemFinal, hTagsFinal, fun q hq => by
      rw [hMemFinal]; exact applyUpdate_get?_outside' c.ee s.mem alt.update q hq⟩,
    hIT, hEnc, hSpe, hSS⟩

/-- Lifts `AbortUserProjectionReady` across `userEnd` (when `execHandler` catches
`Error_ExceptionTaken ()` inside `machineTop`), producing `userEnd tE = .ok () t` with ALL
projected user registers, `ELR`, `SPSR`, `EL`, and exact physical memory/tags preserved in `t`. -/
theorem abortUserProjection_through_userEnd
    [hSync : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hEnd : IsaWitness.ModelIface.Step.UserEndFrame.Facts]
    {s tE : State} {c : Cfg} {acc : AccessDescriptor} {aligned : Bool} {va : BitVec 64}
    (hproj : AbortUserProjectionReady s c acc aligned va tE)
    (hNoIT : Register.ShouldAdvanceIT.get s.regs = false)
    (hA64 : s.regs.«__ThisInstrEnc» = .__A64) :
    ∃ t : State, userEnd tE = .ok () t ∧ AbortUserProjection s c acc aligned va t := by
  obtain ⟨⟨el, alt, hel, halt, hfault, hEL, hElr, hSpsr, hGpr, hSp, hTls, hTlsRo, hFpcr, hFpsr,
    hV, hMem, hTags, hFrame⟩, hIT, hEnc, hSpe, hSS⟩ := hproj
  obtain ⟨t, ⟨hend, hEoi, _, _⟩, _⟩ :=
    hSync.syncEnd_of_epilogueReady tE hSpe hSS (by rw [hIT]; exact hNoIT)
      (Or.inl (by change tE.regs.«__ThisInstrEnc» = .__A64; rw [hEnc]; exact hA64))
  have agree : ∀ l : Loc, (∀ w ∈ IsaWitness.ModelIface.Step.UserEndFrame.userEndFp,
      w.overlaps l = false) → Agree [l] tE.regs t.regs :=
    hEnd.userEnd_agree tE t hSpe hSS hend
  have keepElr : t.regs.bank_BitVec_64 (elrOf el) = tE.regs.bank_BitVec_64 (elrOf el) := by
    have ha := agree (.bBitVec_64 (elrOf el)) (by rcases hel with rfl | rfl <;> decide)
    have e := congrArg (fun r : Regs => r.bank_BitVec_64 (elrOf el)) (ha _ (List.Mem.head _))
    simpa [Loc.copy] using e.symm
  have keepSpsr : t.regs.bank_BitVec_64 (spsrOf el) = tE.regs.bank_BitVec_64 (spsrOf el) := by
    have ha := agree (.bBitVec_64 (spsrOf el)) (by rcases hel with rfl | rfl <;> decide)
    have e := congrArg (fun r : Regs => r.bank_BitVec_64 (spsrOf el)) (ha _ (List.Mem.head _))
    simpa [Loc.copy] using e.symm
  have keepGpr : ∀ i : Fin 31, t.regs.gpr[i] = tE.regs.gpr[i] := by
    intro i
    have ha := agree (.gpr i) (by
      have h : (List.finRange 31).all (fun j =>
        IsaWitness.ModelIface.Step.UserEndFrame.userEndFp.all
          (fun w => !w.overlaps (.gpr j))) = true := by decide +kernel
      have h1 := List.all_eq_true.mp h i (List.mem_finRange i)
      intro w hw; simpa using List.all_eq_true.mp h1 w hw)
    have e := congrArg (fun r : Regs => r.gpr[i]) (ha _ (List.Mem.head _))
    simpa [Loc.copy] using e.symm
  have keepSp : t.regs.SP_EL0 = tE.regs.SP_EL0 := by
    have ha := agree (.field .SP_EL0) (by decide)
    have e := congrArg (fun r : Regs => r.SP_EL0) (ha _ (List.Mem.head _))
    simpa [Loc.copy] using e.symm
  have keepTls : t.regs.bank_BitVec_64 .TPIDR_EL0 = tE.regs.bank_BitVec_64 .TPIDR_EL0 := by
    have ha := agree (.bBitVec_64 .TPIDR_EL0) (by decide)
    have e := congrArg (fun r : Regs => r.bank_BitVec_64 .TPIDR_EL0) (ha _ (List.Mem.head _))
    simpa [Loc.copy] using e.symm
  have keepTlsRo : t.regs.bank_BitVec_64 .TPIDRRO_EL0 = tE.regs.bank_BitVec_64 .TPIDRRO_EL0 := by
    have ha := agree (.bBitVec_64 .TPIDRRO_EL0) (by decide)
    have e := congrArg (fun r : Regs => r.bank_BitVec_64 .TPIDRRO_EL0) (ha _ (List.Mem.head _))
    simpa [Loc.copy] using e.symm
  have keepFpcr : t.regs.FPCR = tE.regs.FPCR := by
    have ha := agree (.field .FPCR) (by decide)
    have e := congrArg (fun r : Regs => r.FPCR) (ha _ (List.Mem.head _))
    simpa [Loc.copy] using e.symm
  have keepFpsr : t.regs.FPSR = tE.regs.FPSR := by
    have ha := agree (.field .FPSR) (by decide)
    have e := congrArg (fun r : Regs => r.FPSR) (ha _ (List.Mem.head _))
    simpa [Loc.copy] using e.symm
  have keepV : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (tE.regs._Z[i]).extractLsb' 0 128 := by
    intro i
    have ha := agree (.z i) (by
      have h : (List.finRange 32).all (fun j =>
        IsaWitness.ModelIface.Step.UserEndFrame.userEndFp.all
          (fun w => !w.overlaps (.z j))) = true := by decide +kernel
      have h1 := List.all_eq_true.mp h i (List.mem_finRange i)
      intro w hw; simpa using List.all_eq_true.mp h1 w hw)
    have e := congrArg (fun r : Regs => (r._Z[i]).extractLsb' 0 128) (ha _ (List.Mem.head _))
    simpa [Loc.copy] using e.symm
  refine ⟨t, hend, el, alt, hel, halt, hfault,
    hEoi.elPreserved.trans hEL, keepElr.trans hElr, by rw [keepSpsr]; exact hSpsr,
    fun i => (keepGpr i).trans (hGpr i), keepSp.trans hSp,
    keepTls.trans hTls, keepTlsRo.trans hTlsRo, keepFpcr.trans hFpcr, keepFpsr.trans hFpsr,
    fun i => (keepV i).trans (hV i),
    hEoi.memPreserved.trans hMem, hEoi.tagsPreserved.trans hTags,
    fun q hq => by rw [hEoi.memPreserved]; exact hFrame q hq⟩

end IsaWitness.Std.Translate.Proof
