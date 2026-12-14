/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreRegKit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.LdstKit IsaWitness.Std.Forms.AddSubShift
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreSingleKit
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreRegKit
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLitPrefKit

variable
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

open IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1

def litVal (n : Nat) (signed : Bool) (d : BitVec (n * 8)) : BitVec 64 :=
  if signed then sign_extend d 64 else Sail.BitVec.zeroExtend d 64

def litProg (n : Nat) (signed : Bool) (Rt : BitVec 5) (offset : BitVec 64) : Prog :=
  .peek (fun r => r._PC) fun pc =>
  .bump 4462 <|
  Mem.accGPRProg .MemOp_LOAD false false false fun acc =>
  .call (fun _ => .mem (.read (pc + offset) n acc)) fun d =>
    setX Rt (litVal n signed d) speTail

def pbaseProg (Rn : BitVec 5) (k : BitVec 64 → Prog) : Prog :=
  if Rn.toNat = 31 then .peek (fun r => r.SP_EL0) k else .peek (rd64 Rn) k

def prefetchProg (l1 l2 : Nat) (Rn : BitVec 5) (tc : Bool) : Prog :=
  .bump l1 <| .bump l2 <|
  Mem.accGPRProg .MemOp_PREFETCH false false tc fun _ =>
  pbaseProg Rn fun _ => .bump 2460 speTail

def litPrefetchProg : Prog :=
  .peek (fun r => r._PC) fun _ =>
  .bump 4462 <|
  Mem.accGPRProg .MemOp_PREFETCH false false false fun _ =>
  .bump 2460 speTail

def regPrefetchProg (Rn Rm : BitVec 5) (tc : Bool) : Prog :=
  .peek (rd64 Rm) fun _ => bumps extendSites (prefetchProg 4546 4547 Rn tc)

def rangePrefetchProg (Rn Rm : BitVec 5) : Prog :=
  pbaseProg Rn fun _ => .peek (rd64 Rm) fun _ => .bump 4739 .done

private def normMsgS : String := "sail-inputs/15-instrs64.sail:37529.72-37529.73"
private def normMsgZ : String := "sail-inputs/15-instrs64.sail:37532.73-37532.74"
private def unsMsgS : String := "sail-inputs/15-instrs64.sail:39819.72-39819.73"
private def unsMsgZ : String := "sail-inputs/15-instrs64.sail:39822.73-39822.74"
private def regMsgS : String := "sail-inputs/15-instrs64.sail:35245.72-35245.73"
private def regMsgZ : String := "sail-inputs/15-instrs64.sail:35248.73-35248.74"

private theorem toNatChecked_mul8 (n : Nat) : Sail.Int.toNatChecked ((n : Int) * 8) = n * 8 := by
  unfold Sail.Int.toNatChecked
  rw [ite_eq_left (by omega)]
  omega

private theorem xset32_w (w : Nat) (hw : w = 32) (n : Nat) (v : BitVec w) (s : State)
    (hn : n < 32) :
    X_set (n : Int) w v s = .ok () (if n = 31 then s else
      let g := s.regs.gpr.setIfInBounds n (Sail.BitVec.zeroExtend v 64)
      {s with regs := {s.regs with gpr := g}}) := by
  subst hw
  exact x_write32_total_spec n v s hn

private theorem xset64_w (w : Nat) (hw : w = 64) (n : Nat) (v : BitVec w) (s : State)
    (hn : n < 32) :
    X_set (n : Int) w v s = .ok () (if n = 31 then s else
      let g := s.regs.gpr.setIfInBounds n (Sail.BitVec.castWidth v)
      {s with regs := {s.regs with gpr := g}}) := by
  subst hw
  exact x_write64_total_spec n v s hn

theorem litLoad_run (n : Nat) (signed : Bool)
    (hn : (n = 4 ∧ signed = true) ∨ (n = 4 ∧ signed = false) ∨ (n = 8 ∧ signed = false))
    (Rt : BitVec 5) (offset : BitVec 64) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_literal_general .MemOp_LOAD false offset signed n Rt.toNat
      false s = (litProg n signed Rt offset).run s := by
  unfold execute_aarch64_instrs_memory_literal_general
  simp only [litProg, run_peek, run_bump, accGPRProg_run]
  refine (bind_okS (x := PC_read ()) (a := s.regs._PC) (s' := s) rfl).trans ?_
  refine (bind_dead _ _ s (bumpState 4462 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE)
    (s' := bumpState 4462 s) rfl).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_LOAD false (s.regs.PSTATE.EL != EL0) false
    (bumpState 4462 s) hm.el0 hm.noAArch32Above hm.aa64el0 hm.securityEncoding hm.nRW)).trans ?_
  have hp : (s.regs.PSTATE.EL != EL0) = false := by simp [hm.el0, EL0]
  rw [hp]
  generalize Mem.accGPR0 MemOp.MemOp_LOAD false false false
    (Mem.adDraw (bumpState 4462 s)) (bumpState 4462 s).regs = acc
  generalize skipState (Mem.accSites (bumpState 4462 s).regs)
    (bumpState 769 (bumpState 4462 s)) = t
  have hRt := Rt.isLt
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, bind_map_left, run_call,
      Std.Call.run, Mem.Call.run]
    show EStateM.bind _ _ _ = _
    simp only [EStateM.bind]
    split
    · rename_i v s' hres
      simp (config := { decide := true }) only [hres, setX, run_setRegs, litVal, ↓reduceIte,
        Bool.false_eq_true]
      show EStateM.bind _ _ _ = _
      simp only [EStateM.bind]
      first
        | rw [x_write64_total_spec _ _ _ hRt]
        | rw [xset32_w _ ((toNatChecked_mul8 _).trans rfl) _ _ _ hRt]
        | rw [xset64_w _ ((toNatChecked_mul8 _).trans rfl) _ _ _ hRt]
      simp only []
      rw [speTail_run]
      congr 1
      split <;> rename_i hz <;>
        simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte] <;> rfl
    · rename_i e s' hres
      simp only [hres]

private theorem lift_ok_m {α : Type} (m : SailM α) (s t : State) (a : α) (h : m s = .ok a t) :
    ((liftM m : SailME Unit α) : SailM (Except (Sail.Error exception ⊕ Unit) α)) s =
      .ok (.ok a) t := by
  show EStateM.map Except.ok m s = .ok (.ok a) t
  simp [EStateM.map, h]

theorem prefetch_run (a : BitVec 64) (p : BitVec 5) (s : State) :
    Prefetch a p s = .ok () (bumpState 2460 s) := by
  obtain ⟨v, hv⟩ : ∃ v, undefined_PrefetchHint (nextLabel 2460 s) () (bumpState 2460 s) =
      .ok v (bumpState 2460 s) := ⟨_, rfl⟩
  have label := lift_ok_m (PreSail.occLabel 2460) s (bumpState 2460 s) (nextLabel 2460 s)
    (occLabel_run _ _)
  have draw := lift_ok_m (undefined_PrefetchHint (nextLabel 2460 s) ())
    (bumpState 2460 s) (bumpState 2460 s) v hv
  unfold Prefetch SailME.run PreSail.PreSailME.run
  rcases bit2_cases (BitVec.setWidth 2 (Sail.BitVec.extractLsb p 4 3)) with h | h | h | h <;>
  simp (config := {decide := true}) only [bind, EStateM.bind, ExceptT.bind, ExceptT.run,
    ExceptT.mk, ExceptT.bindCont, label, draw, h, pure, ExceptT.pure, EStateM.pure,
    SailME.throw, PreSail.PreSailME.throw] <;> rfl

theorem prefetchB_run (l1 l2 : Nat) (msgS msgZ : String) (dsz regsize : Nat) (Rn : BitVec 5)
    (offset : BitVec 64) (post rtU signed : Bool) (t : Nat) (tc : Bool)
    (s : State) (hm : MemReady s) :
    ldstBody l1 l2 msgS msgZ dsz .MemOp_PREFETCH Rn.toNat false offset post regsize rtU signed
      t tc false false s = (prefetchProg l1 l2 Rn tc).run s := by
  unfold ldstBody
  simp only [prefetchProg, run_bump, accGPRProg_run]
  refine (bind_dead _ _ s (bumpState l1 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState l2 (bumpState l1 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE)
    (s' := bumpState l2 (bumpState l1 s)) rfl).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_PREFETCH false (s.regs.PSTATE.EL != EL0) tc
    (bumpState l2 (bumpState l1 s))
    hm.el0 hm.noAArch32Above hm.aa64el0 hm.securityEncoding hm.nRW)).trans ?_
  generalize ht : skipState (Mem.accSites (bumpState l2 (bumpState l1 s)).regs)
    (bumpState 769 (bumpState l2 (bumpState l1 s))) = u
  have hru : u.regs = s.regs := by rw [← ht, skipState_regs]; rfl
  have hpf : (MemOp.MemOp_PREFETCH != MemOp.MemOp_PREFETCH) = false := by decide
  by_cases hn : Rn.toNat = 31
  · simp only [hn, hpf, beq_self_eq_true, ↓reduceIte, pbaseProg, bind_assoc, pure_bind,
      Bool.false_eq_true]
    rw [run_peek]
    refine (bind_okS (sp_read_el0 _ (by rw [hru]; exact hm.el0))).trans ?_
    try simp only [run_bump]
    refine (bind_okS (prefetch_run _ _ _)).trans ?_
    try simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact speTail_run _
  · have hb : (Rn.toNat == 31) = false := by simp [hn]
    simp only [hb, hn, ↓reduceIte, pbaseProg, bind_assoc, Bool.false_eq_true]
    rw [run_peek]
    refine (bind_okS (x_read64_total_spec Rn.toNat u Rn.isLt)).trans ?_
    try simp only [run_bump]
    refine (bind_okS (prefetch_run _ _ _)).trans ?_
    try simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact speTail_run _

theorem prefetchN_run (dsz regsize : Nat) (Rn : BitVec 5) (offset : BitVec 64) (signed : Bool)
    (t : Nat) (tc : Bool) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal dsz .MemOp_PREFETCH
      Rn.toNat false offset false regsize false signed t tc false false s =
      (prefetchProg 4614 4615 Rn tc).run s :=
  prefetchB_run 4614 4615 normMsgS normMsgZ dsz regsize Rn offset false false signed t tc s hm

theorem prefetchU_run (dsz regsize : Nat) (Rn : BitVec 5) (offset : BitVec 64) (signed : Bool)
    (t : Nat) (tc : Bool) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_unsigned dsz .MemOp_PREFETCH
      Rn.toNat false offset false regsize false signed t tc false false s =
      (prefetchProg 4678 4679 Rn tc).run s :=
  prefetchB_run 4678 4679 unsMsgS unsMsgZ dsz regsize Rn offset false false signed t tc s hm

theorem litPrefetch_run (n : Nat) (signed : Bool) (offset : BitVec 64) (t : Nat)
    (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_literal_general .MemOp_PREFETCH false offset signed n t
      false s = litPrefetchProg.run s := by
  unfold execute_aarch64_instrs_memory_literal_general
  simp only [litPrefetchProg, run_peek, run_bump, accGPRProg_run]
  refine (bind_okS (x := PC_read ()) (a := s.regs._PC) (s' := s) rfl).trans ?_
  refine (bind_dead _ _ s (bumpState 4462 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE)
    (s' := bumpState 4462 s) rfl).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_PREFETCH false (s.regs.PSTATE.EL != EL0) false
    (bumpState 4462 s) hm.el0 hm.noAArch32Above hm.aa64el0 hm.securityEncoding hm.nRW)).trans ?_
  refine (bind_okS (prefetch_run _ _ _)).trans ?_
  exact speTail_run _

private theorem xm_read' (Rm : BitVec 5) (s : State) :
    X_read (Rm.toNat : Int) 64 s = .ok (rd64 Rm s.regs) s := by
  rw [x_read64_total_spec _ _ Rm.isLt]
  rfl

theorem prefetchR_run (dsz regsize : Nat) (Rn Rm : BitVec 5) (ext : ExtendType) (sh : Nat)
    (hsh : sh ≤ 4) (signed : Bool) (t : Nat) (tc : Bool) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_register dsz ext Rm.toNat .MemOp_PREFETCH
      Rn.toNat false false regsize false sh signed t tc false false s =
      (regPrefetchProg Rn Rm tc).run s := by
  have reg_eq : execute_aarch64_instrs_memory_single_general_register dsz ext Rm.toNat
      .MemOp_PREFETCH Rn.toNat false false regsize false sh signed t tc false false =
      (ExtendReg Rm.toNat ext sh 64 >>= fun offset =>
        ldstBody 4546 4547 regMsgS regMsgZ dsz .MemOp_PREFETCH Rn.toNat false offset false
          regsize false signed t tc false false) := rfl
  rw [reg_eq, regPrefetchProg, run_peek, run_bumps]
  refine (bind_okS (extendReg_run 64 ext sh Rm (rd64 Rm s.regs) s (by omega) hsh
    (xm_read' Rm s))).trans ?_
  exact prefetchB_run _ _ _ _ dsz regsize Rn _ false false signed t tc _
    (memReady_regs (bumpsState_regs _ _) hm)

theorem rangePrefetch_run (Rn Rm : BitVec 5) (op : BitVec 6) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_range Rm.toNat Rn.toNat op s =
      (rangePrefetchProg Rn Rm).run s := by
  unfold execute_aarch64_instrs_memory_single_general_range rangePrefetchProg pbaseProg
  by_cases h : Rn.toNat = 31
  · simp only [h, ↓reduceIte, beq_self_eq_true, run_peek, run_bump]
    refine (bind_okS (sp_read_el0 _ hm.el0)).trans ?_
    refine (bind_okS (xm_read' Rm s)).trans ?_
    refine (bind_dead _ _ s (bumpState 4739 s) default ?_ ?_).trans ?_
    · exact ⟨_, rfl⟩
    · intro _ _; rfl
    rfl
  · have hb : (Rn.toNat == 31) = false := by simpa using h
    simp only [h, hb, ↓reduceIte, Bool.false_eq_true, run_peek, run_bump]
    refine (bind_okS (xm_read' Rn s)).trans ?_
    refine (bind_okS (xm_read' Rm s)).trans ?_
    refine (bind_dead _ _ s (bumpState 4739 s) default ?_ ?_).trans ?_
    · exact ⟨_, rfl⟩
    · intro _ _; rfl
    rfl

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLitPrefKit
