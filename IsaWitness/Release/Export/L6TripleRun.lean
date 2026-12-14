/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6TripleTop
public import IsaWitness.Cycle.Export.L6LaneSplitReach
public import IsaWitness.Cycle.Export.L6ReadMap
public import IsaWitness.Cycle.Export.L6Mid
import IsaWitness.ModelIface.Step.Export.L6SvcObserver
import IsaWitness.ModelIface.Arch.Export.S4
public import IsaWitness.Release.Export.L6LaneTripleStartScope
public import IsaWitness.Release.Export.L6SimdStructL5AP5
import IsaWitness.ModelIface.Step.Export.L6ZScope
import IsaWitness.ModelIface.Arch.Export.L6EntryVlow
import IsaWitness.ModelIface.Step.Export.L6Svc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.L6EntryFlags
import IsaWitness.ModelIface.Step.Export.L6Bti
import IsaWitness.ModelIface.Step.Export.L6SyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Release.Export.L6Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.L6
open IsaWitness.Release.L6.L5A IsaWitness.Cycle.Proof.L6.L5D
open IsaWitness.Std.LdstKit IsaWitness.Std.SimdReg
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Release.L6.Triple
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.L6.L5A IsaWitness.Std.Cycle.Proof.S3V2
open IsaWitness.Forms.Impl.Forms.SimdStructure
open IsaWitness.Std.Exception.SvcDecode
variable {s f x t : State} {c : Cfg} {acc : AccessDescriptor}
    {dr : __InstrEnc × BitVec 32} {w : BitVec 32}

theorem Layout.same (h : Layout s) (regs : ∀ v, cfgAt x v = cfgAt s v) (mem : x.mem = s.mem) :
    Layout x := by
  unfold Layout LowPage memOf at *
  simp only [regs,mem]
  exact h

structure Image (s : State) (c : Cfg) : Prop where
  base : (projRegs s).gpr 1 = 0xff0#64
  data : Layout s
  fetch : ∃ pa, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,none)
  bt : featureAt s.regs .FEAT_BTI = true
  clear : s.regs.PSTATE.BTYPE = 0#2
  simd : Enabled s.regs

theorem run (real : Type) [SailReal real]
    (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (img : Image s c) (obs : cycleA64Word s = some tripleWord)
    {hi0 hi1 lo0 lo1 : BitVec 64}
    (old0 : (projRegs s).vlow 0 = hi0 +++ lo0) (old1 : (projRegs s).vlow 1 = hi1 +++ lo1) :
    ∃ t, (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧
      t.regs.PSTATE.EL ≠ 0#2 ∧ ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧
      (projRegs t).vlow 0 = hi0 +++ 0#64 ∧ (projRegs t).vlow 1 = hi1 +++ 0#64 := by
  obtain ⟨f,x,dr,hr⟩ := arrival start obs
  have H := l1CycleStart357S_toS3HypFullG start
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  obtain ⟨inv,back,_,feat⟩ := facts.reachExec_execInv H hr
  have m := facts.memPremises_reachExec H hr H.memCfg
  have ctl := IsaWitness.Export.C2.cfgAtControlLocal
  have fetch := IsaWitness.Export.S4.s4_fetchInstr
  have proj := projRegs_of_reachExec ctl fetch H hr
  have cfg := (IsaWitness.Cycle.Proof.L6.L3A.reachExec_update ctl fetch H hr).2.1
  obtain ⟨_,noneAt⟩ := img.fetch
  have mem := laneSplitEntryMem ctl fetch H hr noneAt
  obtain ⟨host,el,uses,dis,trap,stream⟩ := laneSplitEntrySimd ctl fetch H hr 0
  have en : Enabled x.regs :=
    ⟨host.trans img.simd.host, el.trans img.simd.el, uses.trans img.simd.uses,
      dis.trans img.simd.disabled, trap.trans img.simd.trap, stream.trans img.simd.stream⟩
  have bt : featureAt x.regs .FEAT_BTI = true := by
    unfold featureAt
    rw [feat]; exact img.bt
  have no : btiFault x = false := by
    unfold btiFault
    rw [btype H hr,img.clear]
    simp only [bne_self_eq_false,Bool.and_false,Bool.false_and]
  have hit := body (hi0 := hi0) (hi1 := hi1) inv back m (img.data.same cfg mem)
    (by rw [proj]; exact img.base) lo0 lo1 (by rw [proj,old0]) (by rw [proj,old1]) en
  obtain ⟨user,halt⟩ := ready H hr
  obtain ⟨u,t,err,sync,post⟩ := decoded real user halt bt no hit
  exact ⟨t,complete real H.ready.cfg.debugOff hr err sync,post⟩

end IsaWitness.Release.L6.Triple
