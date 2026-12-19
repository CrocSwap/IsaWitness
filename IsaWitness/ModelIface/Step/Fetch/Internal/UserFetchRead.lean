/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.UserFetchWalk
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Leak.FetchND.V3
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Mem IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [hStore : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]

private theorem payloadReadLog {s : State} {d : AddressDescriptor} {acc : AccessDescriptor}
    (access : accessOf acc true = fetchAccess)
    (ram : isMMIO d.paddress.address.toNat = false)
    {b0 b1 b2 b3 : BitVec 8}
    (h0 : s.mem.get? d.paddress.address.toNat = some b0)
    (h1 : s.mem.get? (d.paddress.address.toNat + 1) = some b1)
    (h2 : s.mem.get? (d.paddress.address.toNat + 2) = some b2)
    (h3 : s.mem.get? (d.paddress.address.toNat + 3) = some b3) :
    Runs (PhysMemRead d 4 acc none) s (fun r t =>
      r.1 = CreatePhysMemRetStatus Fault.Fault_None ∧
      t.regs.PSTATE.IL = s.regs.PSTATE.IL ∧ WordLog s t) := by
  simp only [isMMIO,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at ram
  refine ⟨_,_,physMemRead4_ok d acc none ram.1 ram.2 h0 h1 h2 h3,rfl, rfl, ?_⟩
  refine ⟨[.memRead d.paddress.address.toNat 4 (some d.vaddress.toNat)
    (.AK_ifetch ()) false],?_,?_,_,_,List.mem_singleton_self _⟩
  · simp only [Array.toList_push,Option.map_some]
    unfold AccessDescriptor_to_Access_kind
    rw [StepInt.ifetchKind access]
  intro e he
  obtain rfl := List.mem_singleton.mp he
  have b := d.paddress.address.isLt
  exact ⟨by omega,.inl rfl⟩

theorem fetchAtCut {s u : State} {acc : AccessDescriptor} {c : Cfg} {w : BitVec 32}
    (scope : InScope s s.regs._PC acc c) (access : accessOf acc true = fetchAccess)
    (hreg : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (bound : ∀ a ∈ (translate c (memOf s) fetchAccess s.regs._PC).reads, a + 8 ≤ 2^64)
    (nu : ∀ a ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts, a.update = none)
    (aligned : s.regs._PC.toNat % 4 = 0) (legal : s.regs.PSTATE.IL = 0#1)
    (view : fetchWord? s s.regs._PC = some w)
    (regs : u.regs = Register.__InstructionStep.set false
        (Register.BTypeCompatible.set false s.regs)) (mem : u.mem = s.mem) :
    ∃ d t, AArch64_TranslateAddress s.regs._PC acc true 4 u = .ok d t ∧
      d.fault.statuscode = Fault.Fault_None ∧ Register.SPESampleInFlight.get t.regs = false ∧
      ReadLog u t ∧ ∀ v, Frame t v → Runs (PhysMemRead d 4 acc none) v (fun r z =>
        r.1 = CreatePhysMemRetStatus Fault.Fault_None ∧ z.regs.PSTATE.IL = 0#1 ∧ WordLog v z) := by
  obtain ⟨pa,upd,b0,b1,b2,b3,ok,ram,h0,h1,h2,h3,_⟩ :=
    fetchWord_physBytes s _ c scope.cfg aligned w view
  have sc := StepInt.scope_cut scope regs mem
  have raw : memOf u = memOf s := by unfold memOf; rw [mem]
  have eq := translateEquiv u s.regs._PC acc true 4 c sc
  cases run : AArch64_TranslateAddress s.regs._PC acc true 4 u with
  | error e t => rw [run] at eq; exact eq.elim
  | ok d t =>
    simp only [run,access,raw] at eq
    obtain ⟨a,ha,agree,fr,mt,_⟩ := eq
    have noUpd := nu a ha
    obtain ⟨_,_,_,one⟩ := okResult_singleton _ _ _ ok
    rw [one,List.mem_singleton] at ha
    subst a
    change upd = none at noUpd
    subst upd
    obtain ⟨_,fs⟩ := cfgAt_facts scope.cfg
    obtain ⟨_,ft⟩ := cfgAt_facts sc.cfg
    have regime : runVal (TranslationRegime EL0) u = some .Regime_EL20 := by
      rw [ft.regime,← fs.regime]; exact hreg
    obtain ⟨log,addr⟩ := translateReadLog sc access regime (by rw [regs]; exact hmde)
      (by rw [regs]; exact hhde) (by rw [raw]; exact bound) (pa := pa)
      (by rw [raw]; exact ok) run
    have keep : Register.SPESampleInFlight.get t.regs = false ∧ t.regs.PSTATE.IL = 0#1 := by
      unfold RegsAfter at fr
      rw [access] at fr
      simp only [fetchAccess,ite_true] at fr
      split at fr <;> rw [fr,regs] <;> exact ⟨scope.noSPE,legal⟩
    refine ⟨d,t,rfl,agree.2.1,keep.1,log,?_⟩
    intro v hv
    have vm : v.mem = s.mem := hv.2.1.trans (Eq.trans mt mem)
    rw [← addr] at ram h0 h1 h2 h3
    obtain ⟨r,z,read,st,il,events⟩ := payloadReadLog (s := v) access ram
      (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3)
      (by rw [vm]; exact h0) (by rw [vm]; exact h1) (by rw [vm]; exact h2) (by rw [vm]; exact h3)
    exact ⟨r,z,read,st,by rw [il,hv.1]; exact keep.2,events⟩
end IsaWitness.Std.Leak.FetchND.V3
