/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunKitLdpExact
public import IsaWitness.Base.Interface.TwoRun
public import IsaWitness.Forms.Export.InstructionData.PairAccess
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Export.TwoRunHaltedOff
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.Release.Export.InstructionData.TwoRun.LoadInputs
public import IsaWitness.Release.Export.ReadReadyViewFacts
public import IsaWitness.Release.Export.S3RebuildCfg
public import IsaWitness.Release.Export.S3RebuildStart
public import IsaWitness.Release.Export.SvebCycleTaken
public import IsaWitness.Release.Export.SvebLeafFlags
public import IsaWitness.Release.Export.TwoRunCycleFetchPairHDE
public import IsaWitness.Release.Export.TwoRunCycleLdpXH
public import IsaWitness.Release.Export.TwoRunLdpDecodeOk
public import IsaWitness.Release.Export.TwoRunSeeReset
public import IsaWitness.Release.Export.SvebLdpRead

/-! Observation frame across the paired read and the big-endian suffix. -/
open IsaWitness.Release.Export.SvebM1b (PlannedReadPost run_setRegs run_test)
@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.LdpExact
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Std.Leak
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore
open IsaWitness.Release.Export
open KitLdpExact KitTwoRunStep SvebM1b
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 40000

open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit

structure Op where
  form : Form
  data : FormData form
  fields : data.Fields
  post : Bool
  tag : Bool
  rn : BitVec 5
  rt : BitVec 5
  rt2 : BitVec 5
  off : BitVec 64
  width : Nat
  size : pbytes2 width = 8 ∨ pbytes2 width = 16
  shape : ∀ c ∈ data.cases, ∃ b : Bool,
    c.prog Rat fields = IsaWitness.Forms.Impl.BtiStep.decodePrefix form.seeIndex []
      (IsaWitness.Forms.Impl.EodCases.eodW b
        (pairLoadProg width false rn rt rt2 off post post false false tag))

def offset (x : LdpOffset.Fields) (sf : x.sf = 1#1) (ov : LdpOffset.ovLDP x = false) : Op :=
  ⟨LdpOffset.form,LdpOffset.data,x,false,LdpOffset.tc x,x.Rn,x.Rt,x.Rt2,LdpOffset.offset x,
    64,Or.inr rfl,ldp_shape x sf ov Rat⟩

def postIndex (x : LdpPost.Fields) (sf : x.sf = 1#1)
    (wb : LdpPost.ovWB x = false) (ov : LdpPost.ovLDP x = false) : Op :=
  ⟨LdpPost.form,LdpPost.data,x,true,LdpPost.tc x,x.Rn,x.Rt,x.Rt2,LdpPost.offset x,
    64,Or.inr rfl,IsaWitness.Release.Export.KitLdpPost.ldpPost_shape x sf wb ov Rat⟩

def narrow (x : LdpOffset.Fields) (sf : x.sf = 0#1) (ov : LdpOffset.ovLDP x = false) : Op :=
  ⟨LdpOffset.form,LdpOffset.data,x,false,LdpOffset.tc x,x.Rn,x.Rt,x.Rt2,LdpOffset.offset x,
    32,Or.inl rfl,by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨false,by simp [IsaWitness.Forms.Impl.EodCases.caseB, LdpOffset.D, pairOverlapLD,ldpOverlap,
          LdpOffset.ovWB,ov,LdpOffset.dsz,sf]⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨true,by simp [IsaWitness.Forms.Impl.EodCases.caseB, LdpOffset.D, pairOverlapLD,ldpOverlap,
          LdpOffset.ovWB,ov,LdpOffset.dsz,sf]⟩
      cases hc⟩

def len (x : Op) := pbytes2 x.width

theorem offset_len (x : LdpOffset.Fields) (sf : x.sf = 1#1) (ov : LdpOffset.ovLDP x = false) :
    len (offset x sf ov) = 16 := by
  unfold len
  rw [show (offset x sf ov).width = 64 from rfl]
  exact (rfl : pbytes2 64 = 16)

def word (x : Op) := x.data.encode x.fields
def seen (x : Op) (s : State) : State := {s with regs := Register.SEE.set x.form.seeIndex s.regs}
def start (x : Op) (s : State) := enter x.rn (seen x s)
def addr (x : Op) (s : State) := address x.post x.rn x.off (seen x s)
def desc (x : Op) (s : State) (D : AccessDescriptor) :=
  IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false x.tag D (seen x s).regs
def finish (x : Op) (s : State) (v : BitVec (len x * 8)) (u : State) :=
  {after u with regs := result x.width x.post x.rn x.rt x.rt2 x.off (seen x s) v u.regs}

structure Ready (x : Op) (s : State) : Prop where
  user : UserReady x.form s
  off : Debug.Off s
  bti : btiFault (seen x s) = false
  sp : x.rn.toNat = 31 → spBad (seen x s).regs = false
  lse : featureAt (seen x s).regs .FEAT_LSE2 = true
  ok : ∀ D, ReadReady (start x s) (addr x s) (desc x s D) (len x) true

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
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
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord

theorem execute {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    {x : Op} (hv : FormValid x.data Q V) {s : State} (h : Ready x s) {D : AccessDescriptor}
    (draw : IsaWitness.Release.Export.KitStpExact.drawn (seen x s) D) :
    ∃ a u, (Call.mem (Mem.Call.readP (addr x s) (len x) (desc x s D) true)).run (start x s) =
      .ok a u ∧ PlannedReadPost (start x s) (addr x s) (len x) a u ∧
      (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit) s = .ok () (finish x s a u) := by
  obtain ⟨a,u,left,post⟩ := plannedRead_run (h.ok D)
  refine ⟨a,u,left,post,?_⟩
  obtain ⟨c,hc,ctx⟩ := hv.covers s h.user
  have st := hv.step
  unfold FormData.Step at st
  have dec : (__DecodeA64 (real := Rat) s.regs._PC.toNat (word x) : SailM Unit) s =
      (c.prog Rat x.fields).run s := by
    split at st <;> exact st c hc Rat x.fields _ s h.user ctx
  have body := IsaWitness.Release.Export.KitLdpExact.run x.width x.rn x.rt x.rt2 x.off x.post x.tag (seen x s) h.sp h.lse D draw a u left
  have out : (c.prog Rat x.fields).run s = .ok () (finish x s a u) := by
    obtain ⟨b,eq⟩ := x.shape c hc
    rw [eq]
    unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix IsaWitness.Forms.Impl.EodCases.eodW
    rw [run_setRegs]
    cases b
    · exact body
    · change (Prog.test btiFault _ _).run (seen x s) = _
      rw [run_test,h.bti]
      exact body
  rw [Decode.decodeExecute_eq_of_noSee _ s h.off (by rw [dec,out]; trivial)]
  exact dec.trans out

end IsaWitness.Release.TwoRun.LdpExact
end
