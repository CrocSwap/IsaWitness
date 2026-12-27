/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.S3RebuildDefs
public import IsaWitness.Release.Export.KitLoadUGpr
public import IsaWitness.Release.Export.ReadReadyView
public import IsaWitness.Release.Export.SvebSiteFrame
public import IsaWitness.Release.Export.Walk.Straight
public import IsaWitness.Release.Interface.NormalLeaf
import IsaWitness.Release.Export.SveV1Closed
import IsaWitness.Release.Export.SvebLeafFlags
import IsaWitness.Release.Export.SvebSiteMem
import IsaWitness.Release.Export.UserSveReached

/-! One element of a vector load: it is read, it has the value the bytes at the start of the cycle had, and what every later
read of a user address (bit 55 clear) sees is unchanged. The access descriptor is the one the model chooses. The load may set
the access flag of its page.
The premise about the first state is `S3Rebuild.Start` alone. -/
open IsaWitness.Release.Export.ReadReadyView (AccScope MachineScope UnalignedReadOk readReady_congr readReady_of_view unalignedReadOk_of_normal)
open IsaWitness.Release.Export.SvebM1b (PlannedReadPost eq_of_bytes plannedRead_view reachFetchHyp site_mem site_view)
open IsaWitness.Release.Export.Walk (AtExec)
@[expose] public noncomputable section
namespace IsaWitness.Std.Simd
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Release.Export IsaWitness.Release.Export.SvebM1b
open IsaWitness.Release.Export.ReadReadyView
open IsaWitness.Std.Mem.Store
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
open IsaWitness.Release.Export.FormInventory (fullInventory)
open Sail ArmFull
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr

structure ReadElement (s : State) (va : BitVec 64) (n : Nat) (v : BitVec (n * 8)) : Prop where
  size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16
  bytes : ∀ i < n, el0ReadByte? (seeReset s) (va + BitVec.ofNat 64 i) =
    some (v.extractLsb' (8 * i) 8)
  normal : ∀ i < n, NormalLeaf (seeReset s) (va + BitVec.ofNat 64 i)
  low : va.toNat + n ≤ 2 ^ 55

variable {real : Type} [SailReal real] {s a st : State} {va : BitVec 64} {w : BitVec 32} {see : Int}
  {n : Nat} {v : BitVec (n * 8)}

/-- Transport the byte view and Normal leaf facts to the actual read site.
The plain SIMD descriptor has no acquire or release ordering requirement. -/
theorem ReadElement.siteFacts (g : ReadElement s va n v)
    (r : ∃ c acc f, S3Rebuild.Start real fullInventory s c acc w f) (sep : ReadDescDisjoint (seeReset s)) (atA : AtExec s w a)
    (hr : st.regs = Register.SEE.set see a.regs) (hm : st.mem = a.mem) :
    (∀ i < n, (el0ReadByte? st (va + BitVec.ofNat 64 i)).isSome) ∧
    ∀ i < n, UnalignedReadOk st (va + BitVec.ofNat 64 i) := by
  obtain ⟨_, _, _, B⟩ := r
  obtain ⟨_, _, reach⟩ := atA
  have cl := IsaWitness.Export.C2.cfgAtControlLocal
  have s4 := IsaWitness.Export.S4.s4_fetchInstr
  have rd := (site_view cl s4 B.H reach sep hr hm).1
  have hb : ∀ i < n, (el0ReadByte? st (va + BitVec.ofNat 64 i)).isSome :=
    fun i hi => by rw [rd, g.bytes i hi]; rfl
  exact ⟨hb, fun i hi => unalignedReadOk_of_normal (hb i hi)
    (IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site cl s4 B.H reach hr hm (g.normal i hi))⟩

/-- The element read is ready at the actual read site. -/
theorem readyElement (r : ∃ c acc f, S3Rebuild.Start real fullInventory s c acc w f) (sep : ReadDescDisjoint (seeReset s))
    (atA : AtExec s w a) (g : ReadElement s va n v)
    (hr : st.regs = Register.SEE.set see a.regs) (hm : st.mem = a.mem)
    (tc : Bool) (D : AccessDescriptor) :
    IsaWitness.Std.Leak.ReadReady st va
      (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_LOAD false tc D st.regs) n false := by
  let U : State := { a with regs := Register.SEE.set see a.regs }
  obtain ⟨hb, hu⟩ := g.siteFacts r sep atA (st := U) (see := see) rfl rfl
  obtain ⟨_, _, _, B⟩ := r
  obtain ⟨_, _, reach⟩ := atA
  have cl := IsaWitness.Export.C2.cfgAtControlLocal
  have s4 := IsaWitness.Export.S4.s4_fetchInstr
  obtain ⟨bu, mu, eu, -, -⟩ := site_mem see B.H reach
  have dis := (site_view cl s4 B.H reach sep (st := U) (see := see) rfl rfl).2.1
  have sec : NonSecureCycle U.regs := eu.1.1.1.2
  have tme : featureAt U.regs .FEAT_TME = false := eu.1.1.2.1.1.2.1
  have ss : IsaWitness.Std.Mem.security0 U.regs = SecurityState.SS_NonSecure := by
    unfold IsaWitness.Std.Mem.security0
    rw [sec.1, sec.2.1, sec.2.2]
    rfl
  have tm : IsaWitness.Std.Mem.tmeFlag U.regs = false := by simp [IsaWitness.Std.Mem.tmeFlag, tme]
  let acc := IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_LOAD false tc D U.regs
  have load : DataLoadAcc acc := ⟨Or.inr rfl, rfl, rfl, rfl, rfl, rfl⟩
  have scope : AccScope acc := ⟨eu.1.1.1.1.user.el0, ss, Or.inr rfl, tm, rfl, rfl, rfl, rfl, rfl⟩
  have machine : MachineScope U acc := by
    obtain ⟨_, sc⟩ := S3V2Surge.inScope_of_execInvW' bu eu va acc
      scope.el0 scope.nonsecure scope.kind scope.plain
    refine ⟨?_, sc.execEL0, sc.aarch64, sc.aa64el0, sc.noA32, sc.curSS, sc.noSPE, sc.debugQuiet⟩
    intro x c hc
    obtain ⟨_, other⟩ := S3V2Surge.inScope_of_execInvW' bu eu x acc
      scope.el0 scope.nonsecure scope.kind scope.plain
    rw [other.cfg] at hc
    cases hc
    exact other.s1on
  have ready := readReady_of_view U va acc n false bu mu dis load scope machine hb
    (fun _ => hu) g.size (fun h => absurd h (by decide)) (fun h => Bool.noConfusion h) g.low
  rw [hr]
  exact readReady_congr (s := U) hr hm ready

theorem readElement (r : ∃ c acc f, S3Rebuild.Start real fullInventory s c acc w f) (sep : ReadDescDisjoint (seeReset s))
    (atA : AtExec s w a) (g : ReadElement s va n v)
    (hr : st.regs = Register.SEE.set see a.regs) (hm : st.mem = a.mem)
    (tc : Bool) (D : AccessDescriptor) :
    ∃ t, (Call.mem (Mem.Call.read va n
      (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_LOAD false tc D st.regs))).run st =
        .ok v t ∧ PlannedReadPost st va n v t ∧
        (∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q) ∧
        ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
  obtain ⟨d, t, run, post⟩ := IsaWitness.Release.Export.KitLoad.plannedReadU_run (readyElement r sep atA g hr hm tc D)
  obtain ⟨hb, hu⟩ := g.siteFacts r sep atA hr hm
  obtain ⟨_, _, _, B⟩ := r
  obtain ⟨_, _, reach⟩ := atA
  have cl := IsaWitness.Export.C2.cfgAtControlLocal
  have s4 := IsaWitness.Export.S4.s4_fetchInstr
  obtain ⟨rd, dis, -⟩ := site_view cl s4 B.H reach sep hr hm
  have hv := plannedRead_view post dis hb (fun _ => hu)
  have hd : d = v := eq_of_bytes fun i hi => Option.some.inj
    ((hv i hi).symm.trans ((rd _).trans (g.bytes i hi)))
  subst d
  refine ⟨t, run, post, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, frame⟩ := post.2
    exact fun q hq => (frame dis q hq).trans (rd q)
  · obtain ⟨-, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken cl s4 (reachFetchHyp B.H) reach
    intro q
    exact (IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
      { a with regs := Register.SEE.set see a.regs } t q (post.1.trans hr)).trans
      ((IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt a see q).trans (cfg q))

end IsaWitness.Std.Simd
end
