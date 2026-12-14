/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.LdstSegments
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.WbDecode.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Writeback.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.BigEndian
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.LdstKit IsaWitness.Std.Forms.AddSubShift
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.LdstSegments
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreSingleKit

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

abbrev EodDecodeEq {F : Type} (form : Form) (encode : F → BitVec 32)
    (D : Bool → F → Prog) (occs : List Nat) : Prop :=
  ∀ (b : Bool) (real : Type) [Sail.SailReal real] (x : F) (pc : Int) (s : State),
    UserReady form s → featureAt s.regs .FEAT_BTI = b →
    (__DecodeA64 (real := real) pc (encode x)) s =
      (BtiStep.decodePrefix form.seeIndex occs (D b x)).run s

abbrev btiProg (b : Bool) (p : Prog) : Prog := EodCases.eodW b p

abbrev BtiDecodeEq {F : Type} (encode : F → BitVec 32) (execBody : F → SailM Unit)
    (seeIndex : Int) (occs : List Nat) : Prop :=
  ∀ (real : Type) [Sail.SailReal real] (x : F) (pc : Int) (s : State),
    (Register.SEE.get s.regs <b seeIndex) = true →
    (__DecodeA64 (real := real) pc (encode x)) s =
      (EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x))
        (BtiStep.bumpsState occs { s with regs := Register.SEE.set seeIndex s.regs })

abbrev ExecEqM {F : Type} (execBody : F → SailM Unit) (execSpec : F → Prog) : Prop :=
  ∀ (x : F) (s : State), MemReady s → execBody x s = (execSpec x).run s

theorem natCast_bne31 (n : BitVec 5) : (((n.toNat : Int) != 31) = (n.toNat != 31)) := by
  have h : ((n.toNat : Int) == (31 : Int)) = (n.toNat == 31) := by
    by_cases he : n.toNat = 31
    · rw [he]; rfl
    · have hi : (n.toNat : Int) ≠ 31 := by omega
      simp [beq_eq_false_iff_ne.mpr he, beq_eq_false_iff_ne.mpr hi]
  simp only [bne, h]

theorem natCast_beq (a b : Nat) : (((a : Int) == (b : Int)) = (a == b)) := by
  by_cases he : a = b
  · rw [he]; simp
  · have hi : (a : Int) ≠ (b : Int) := by omega
    simp [beq_eq_false_iff_ne.mpr he, beq_eq_false_iff_ne.mpr hi]

theorem shiftl8 (x : BitVec 9) :
    Sail.BitVec.signExtend (w' := 64) x = sign_extend x 64 := rfl

theorem bti_eod_run {F : Type} {form : Form} {encode : F → BitVec 32}
    {execBody : F → SailM Unit} {execSpec : F → Prog} {occs : List Nat}
    (hdec : BtiDecodeEq encode execBody form.seeIndex occs)
    (hexec : ExecEqM execBody execSpec) :
    EodDecodeEq form encode (fun b x => btiProg b (execSpec x)) occs := by
  intro b real _ x pc s ready hb
  rw [hdec real x pc s (ready_see form s ready)]
  have hm := memReady_decode form.seeIndex occs (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, btiProg]
  have hb' : featureAt (BtiStep.bumpsState occs
      { s with regs := Register.SEE.set form.seeIndex s.regs }).regs .FEAT_BTI = b := by
    simpa [bumpsState_regs, featureAt] using hb
  exact eod_bind b (execBody x) (execSpec x) _ hb' hm.nRW hm.aa64el0 (hexec x _ hm)

def ldstBody (l1 l2 : Nat) (msgS msgZ : String) (datasize : Nat) (memop : MemOp) (n : Nat)
    (nontemporal : Bool) (offset : BitVec 64) (postindex : Bool) (regsize : Nat)
    (rt_unknown : Bool) (is_signed : Bool) (t : Nat) (tagchecked : Bool) (wb_unknown : Bool)
    (wback : Bool) : SailM Unit := do
  let address ← (( do (undefined_bitvector_at (← occLabel l1) 64) ) : SailM (BitVec 64) )
  let data ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel l2)
      (Sail.Int.toNatChecked (datasize)))) ) : SailM (BitVec datasize) )
  let w__0 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  let privileged : Bool := (w__0.EL != EL0)
  let accdesc ← (( do (CreateAccDescGPR memop nontemporal privileged tagchecked) ) : SailM
    AccessDescriptor )
  let address ← (( do
    if ((n == 31) : Bool)
    then
      (do
        if ((bne memop MemOp.MemOp_PREFETCH) : Bool)
        then
          (do
            (CheckSPAlignment ()))
        else (pure (()))
        (SP_read ()))
    else
      (do
        (X_read n 64)) ) : SailM (BitVec 64) )
  let address : (BitVec 64) :=
    if ((! postindex) : Bool)
    then (address + offset)
    else address
  match memop with
  | .MemOp_STORE =>
    (do
      let data ← (( do
        if (rt_unknown : Bool)
        then
          (do
            ((Sail.BitVec.castWidth ) <$> (__UNKNOWN_bits datasize)))
        else
          (do
            ((Sail.BitVec.castWidth ) <$> (X_read t datasize))) ) : SailM (BitVec datasize) )
      let _ : Unit :=
        if ((! wback) : Bool)
        then (AArch64_SetLSInstructionSyndrome (Int.ediv datasize 8) false t (regsize == 64) false)
        else ()
      (Mem_set address (Sail.Int.toNatChecked ((Int.ediv datasize 8))) accdesc
        (Sail.BitVec.castWidth data)))
  | .MemOp_LOAD =>
    (do
      let _ : Unit :=
        if ((! wback) : Bool)
        then
          (AArch64_SetLSInstructionSyndrome (Int.ediv datasize 8) is_signed t (regsize == 64) false)
        else ()
      let data ← (( do
        ((Sail.BitVec.castWidth ) <$> ((Mem_read address
          (Sail.Int.toNatChecked ((Int.ediv datasize 8))) accdesc))) ) : SailM (BitVec datasize) )
      if (is_signed : Bool)
      then
        (do
          ArmFull.assert ((datasize >b 0) && (regsize ≥b datasize)) msgS
          (X_set t regsize (Sail.BitVec.castWidth (sign_extend data regsize))))
      else
        (do
          ArmFull.assert ((datasize ≥b 0) && (regsize ≥b datasize)) msgZ
          (X_set t regsize (Sail.BitVec.castWidth (Sail.BitVec.zeroExtend data regsize)))))
  | .MemOp_PREFETCH =>
    (do
      (Prefetch address (integer_subrange t 4 0)))
  if (wback : Bool)
  then
    (do
      let address ← (( do
        if (wb_unknown : Bool)
        then
          (do
            (__UNKNOWN_bits 64))
        else
          (let address : (BitVec 64) :=
            if (postindex : Bool)
            then (address + offset)
            else address
          (pure (address))) ) : SailM (BitVec 64) )
      if ((n == 31) : Bool)
      then
        (do
          (SP_set address))
      else
        (do
          (X_set n 64 address)))
  else (pure (()))
  let w__6 ← (( do readReg Register.SPESampleInFlight ) : SailM Bool )
  if (w__6 : Bool)
  then
    (do
      (SPESampleGeneralPurposeLoadStore ()))
  else (pure (()))

def loadUProg (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5)
    (offset : BitVec 64) : Prog :=
  .bump 4463 <| .bump 4464 <|
  Mem.accGPRProg .MemOp_LOAD false false (Rn.toNat != 31) fun acc =>
  baseProg Rn fun base =>
  .call (fun _ => .mem (.read (base + offset) (dbytes dsz) acc)) fun d =>
    setX Rt (loadVal dsz regsize signed (Sail.BitVec.castWidth d)) speTail

def storeUProg (dsz : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64) : Prog :=
  .bump 4463 <| .bump 4464 <|
  Mem.accGPRProg .MemOp_STORE false false (Rn.toNat != 31) fun acc =>
  baseProg Rn fun base =>
  .peek (storeData dsz Rt) fun d =>
  .call (fun _ => .mem (.write (base + offset) (dbytes dsz) acc
    (Sail.BitVec.castWidth d))) fun _ => speTail

private def normMsgS : String := "sail-inputs/15-instrs64.sail:37529.72-37529.73"
private def normMsgZ : String := "sail-inputs/15-instrs64.sail:37532.73-37532.74"

private def immMsgS : String := "sail-inputs/15-instrs64.sail:32855.72-32855.73"
private def immMsgZ : String := "sail-inputs/15-instrs64.sail:32858.73-32858.74"

local macro "ldst_wb_close" hn:term "," hel:term : tactic => `(tactic| (
  first
    | exact wbTailSP_run _ $hn _ _ _ _ $hel
    | exact wbTailX_run _ $hn _ _ _ _))

set_option hygiene false in
local macro "ldst_loadw_tail" h:term "," hn:term "," hel:term : tactic => `(tactic| (
  simp (config := { decide := true }) only [Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true, bind_assoc, bind_map_left, run_call, Std.Call.run, Mem.Call.run,
    dbytes, loadVal, Sail.BitVec.castWidth_eq, rd64, reduceCtorEq]
  show EStateM.bind _ _ _ = _
  simp only [EStateM.bind]
  split
  · rename_i v s' hres
    have hel1 := read_ok_el0 hres $hel
    simp (config := { decide := true }) only [hres, setX, run_setRegs, loadVal, ↓reduceIte,
      Bool.false_eq_true, reduceCtorEq]
    refine (bind_okS (s' := s') (a := ()) ?_).trans ?_
    · simp (config := { decide := true }) [ArmFull.assert, PreSail.assert, pure, EStateM.pure]
    show EStateM.bind _ _ _ = _
    simp only [EStateM.bind]
    first
      | rw [x_write64_total_spec _ _ _ $h]
      | rw [x_write32_total_spec _ _ _ $h]
    simp only [EStateM.bind]
    by_cases hz : Rt.toNat = 31 <;>
      simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte]
    · ldst_wb_close $hn, hel1
    · ldst_wb_close $hn, hel1
  · rename_i e s' hres
    simp only [hres]))

local macro "ldst_storew_after" hn:term "," hel:term : tactic => `(tactic| (
  simp (config := { decide := true }) only [storeData, ↓reduceIte, Sail.BitVec.castWidth_eq,
    dbytes, run_call, Call.run, Mem.Call.run, bind_assoc]
  show EStateM.bind _ _ _ = _
  simp only [EStateM.bind]
  split
  · rename_i v s' hres
    have hel2 := store_ok_el0 _ _ _ _ _ _ hres $hel
    simp only [hres]
    ldst_wb_close $hn, hel2
  · rename_i e s' hres
    simp only [hres]))

local macro "ldst_storew_tail" h:term "," hn:term "," hel:term : tactic => `(tactic| (
  simp (config := { decide := true }) only [Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true, bind_assoc, bind_map_left, run_peek, rd64, reduceCtorEq, storeDataProg]
  first
    | (refine (bind_okS (x_read8_total_spec _ _ $h)).trans ?_; ldst_storew_after $hn, $hel)
    | (refine (bind_okS (x_read16_total_spec _ _ $h)).trans ?_; ldst_storew_after $hn, $hel)
    | (refine (bind_okS (x_read32_total_spec _ _ $h)).trans ?_; ldst_storew_after $hn, $hel)
    | (refine (bind_okS (x_read64_total_spec _ _ $h)).trans ?_; ldst_storew_after $hn, $hel)
    | (refine unknown_run _ _ _ _ (fun v => ?_); ldst_storew_after $hn, $hel)))

theorem loadB_run (l1 l2 : Nat) (msgS msgZ : String) (dsz regsize : Nat) (signed : Bool)
    (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (hr : regsize = 32 ∨ regsize = 64)
    (hfit : dsz ≤ regsize) (Rn Rt : BitVec 5) (offset : BitVec 64)
    (post wb wbU tc : Bool) (s : State) (hm : MemReady s) :
    ldstBody l1 l2 msgS msgZ dsz .MemOp_LOAD Rn.toNat false offset post
      regsize false signed Rt.toNat tc wbU wb s =
      (loadProg l1 l2 dsz regsize signed Rn Rt offset post wb wbU tc).run s := by
  unfold ldstBody
  simp only [loadProg, run_bump, accGPRProg_run]
  refine (bind_dead _ _ s (bumpState l1 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState l2 (bumpState l1 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE)
    (s' := bumpState l2 (bumpState l1 s)) rfl).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_LOAD false (s.regs.PSTATE.EL != EL0) tc
    (bumpState l2 (bumpState l1 s))
    hm.el0 hm.noAArch32Above hm.aa64el0 hm.securityEncoding hm.nRW)).trans ?_
  have hp : (s.regs.PSTATE.EL != EL0) = false := by simp [hm.el0, EL0]
  rw [hp]
  generalize Mem.accGPR0 MemOp.MemOp_LOAD false false tc
    (Mem.adDraw (bumpState l2 (bumpState l1 s)))
    (bumpState l2 (bumpState l1 s)).regs = acc
  generalize ht : skipState (Mem.accSites (bumpState l2 (bumpState l1 s)).regs)
    (bumpState 769 (bumpState l2 (bumpState l1 s))) = t
  have hrt : t.regs = s.regs := by rw [← ht, skipState_regs]; rfl
  have hRt := Rt.isLt
  rcases hd with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> (try omega) <;>
    cases signed <;> cases post <;>
  · by_cases hn : Rn.toNat = 31
    · have hpf : (MemOp.MemOp_LOAD != MemOp.MemOp_PREFETCH) = true := by decide
      simp only [hn, hpf, beq_self_eq_true, ↓reduceIte, baseProg, bind_assoc]
      refine spCheckProg_run _ _ t (by rw [hrt]; exact hm.el0)
        (by rw [hrt]; exact hm.noAArch32Above) (by rw [hrt]; exact hm.aa64el0) ?_
      have hr : (spCheckState t).regs = s.regs := by
        simp [spCheckState, skipState_regs, bump_regs, hrt]
      rw [run_peek]
      refine (bind_okS (sp_read_el0 _ (by rw [hr]; exact hm.el0))).trans ?_
      ldst_loadw_tail hRt, hn, (by rw [hr]; exact hm.el0)
    · have hb : (Rn.toNat == 31) = false := by simp [hn]
      simp only [hb, ↓reduceIte, baseProg, hn, Bool.false_eq_true]
      rw [run_peek]
      refine (bind_okS (x_read64_total_spec Rn.toNat t Rn.isLt)).trans ?_
      ldst_loadw_tail hRt, hn, (by rw [hrt]; exact hm.el0)

theorem storeB_run (l1 l2 : Nat) (msgS msgZ : String) (dsz : Nat)
    (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (regsize : Nat) (Rn Rt : BitVec 5)
    (offset : BitVec 64) (post wb wbU rtU tc : Bool) (s : State) (hm : MemReady s) :
    ldstBody l1 l2 msgS msgZ dsz .MemOp_STORE Rn.toNat false offset post
      regsize rtU false Rt.toNat tc wbU wb s =
      (storeProg l1 l2 dsz Rn Rt offset post wb wbU rtU tc).run s := by
  unfold ldstBody
  simp only [storeProg, run_bump, accGPRProg_run]
  refine (bind_dead _ _ s (bumpState l1 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState l2 (bumpState l1 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE)
    (s' := bumpState l2 (bumpState l1 s)) rfl).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_STORE false (s.regs.PSTATE.EL != EL0) tc
    (bumpState l2 (bumpState l1 s))
    hm.el0 hm.noAArch32Above hm.aa64el0 hm.securityEncoding hm.nRW)).trans ?_
  have hp : (s.regs.PSTATE.EL != EL0) = false := by simp [hm.el0, EL0]
  rw [hp]
  generalize Mem.accGPR0 MemOp.MemOp_STORE false false tc
    (Mem.adDraw (bumpState l2 (bumpState l1 s)))
    (bumpState l2 (bumpState l1 s)).regs = acc
  generalize ht : skipState (Mem.accSites (bumpState l2 (bumpState l1 s)).regs)
    (bumpState 769 (bumpState l2 (bumpState l1 s))) = t
  have hrt : t.regs = s.regs := by rw [← ht, skipState_regs]; rfl
  have hRt := Rt.isLt
  rcases hd with rfl | rfl | rfl | rfl <;> cases post <;> cases rtU <;>
  · by_cases hn : Rn.toNat = 31
    · have hpf : (MemOp.MemOp_STORE != MemOp.MemOp_PREFETCH) = true := by decide
      simp only [hn, hpf, beq_self_eq_true, ↓reduceIte, baseProg, bind_assoc]
      refine spCheckProg_run _ _ t (by rw [hrt]; exact hm.el0)
        (by rw [hrt]; exact hm.noAArch32Above) (by rw [hrt]; exact hm.aa64el0) ?_
      have hr : (spCheckState t).regs = s.regs := by
        simp [spCheckState, skipState_regs, bump_regs, hrt]
      rw [run_peek]
      refine (bind_okS (sp_read_el0 _ (by rw [hr]; exact hm.el0))).trans ?_
      have hel : (spCheckState t).regs.PSTATE.EL = 0#2 := by rw [hr]; exact hm.el0
      ldst_storew_tail hRt, hn, hel
    · have hb : (Rn.toNat == 31) = false := by simp [hn]
      simp only [hb, ↓reduceIte, baseProg, hn, Bool.false_eq_true]
      rw [run_peek]
      refine (bind_okS (x_read64_total_spec Rn.toNat t Rn.isLt)).trans ?_
      have hel : t.regs.PSTATE.EL = 0#2 := by rw [hrt]; exact hm.el0
      ldst_storew_tail hRt, hn, hel

theorem loadN_run (dsz regsize : Nat) (signed : Bool)
    (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (hr : regsize = 32 ∨ regsize = 64)
    (hfit : dsz ≤ regsize) (Rn Rt : BitVec 5) (offset : BitVec 64)
    (post wb wbU tc : Bool) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
      dsz .MemOp_LOAD Rn.toNat false offset post regsize false signed Rt.toNat tc wbU wb s =
      (loadProg 4614 4615 dsz regsize signed Rn Rt offset post wb wbU tc).run s :=
  loadB_run 4614 4615 normMsgS normMsgZ dsz regsize signed hd hr hfit Rn Rt offset
    post wb wbU tc s hm

theorem storeN_run (dsz : Nat) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (regsize : Nat)
    (Rn Rt : BitVec 5) (offset : BitVec 64) (post wb wbU rtU tc : Bool)
    (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
      dsz .MemOp_STORE Rn.toNat false offset post regsize rtU false Rt.toNat tc wbU wb s =
      (storeProg 4614 4615 dsz Rn Rt offset post wb wbU rtU tc).run s :=
  storeB_run 4614 4615 normMsgS normMsgZ dsz hd regsize Rn Rt offset post wb wbU rtU tc s hm

theorem loadW_run (dsz regsize : Nat) (signed : Bool)
    (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (hr : regsize = 32 ∨ regsize = 64)
    (hfit : dsz ≤ regsize) (Rn Rt : BitVec 5) (offset : BitVec 64)
    (post wb wbU tc : Bool) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      dsz .MemOp_LOAD Rn.toNat false offset post regsize false signed Rt.toNat tc wbU wb s =
      (loadProg 4463 4464 dsz regsize signed Rn Rt offset post wb wbU tc).run s :=
  loadB_run 4463 4464 immMsgS immMsgZ dsz regsize signed hd hr hfit Rn Rt offset
    post wb wbU tc s hm

theorem storeW_run (dsz : Nat) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (regsize : Nat)
    (Rn Rt : BitVec 5) (offset : BitVec 64) (post wb wbU rtU tc : Bool)
    (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      dsz .MemOp_STORE Rn.toNat false offset post regsize rtU false Rt.toNat tc wbU wb s =
      (storeProg 4463 4464 dsz Rn Rt offset post wb wbU rtU tc).run s :=
  storeB_run 4463 4464 immMsgS immMsgZ dsz hd regsize Rn Rt offset post wb wbU rtU tc s hm

theorem loadU_run (dsz regsize : Nat) (signed : Bool)
    (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (hr : regsize = 32 ∨ regsize = 64)
    (hfit : dsz ≤ regsize) (Rn Rt : BitVec 5) (offset : BitVec 64)
    (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      dsz .MemOp_LOAD Rn.toNat false offset false regsize false signed Rt.toNat
      (Rn.toNat != 31) false false s =
      (loadUProg dsz regsize signed Rn Rt offset).run s := by
  have h := loadW_run dsz regsize signed hd hr hfit Rn Rt offset false false false
    (Rn.toNat != 31) s hm
  simpa [loadUProg, loadProg, wbTail] using h

theorem storeU_run (dsz : Nat) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (regsize : Nat)
    (Rn Rt : BitVec 5) (offset : BitVec 64) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      dsz .MemOp_STORE Rn.toNat false offset false regsize false false Rt.toNat
      (Rn.toNat != 31) false false s =
      (storeUProg dsz Rn Rt offset).run s := by
  have h := storeW_run dsz hd regsize Rn Rt offset false false false false
    (Rn.toNat != 31) s hm
  simpa [storeUProg, storeProg, storeDataProg, wbTail] using h

def wbOverlapLD (b overlap : Bool) (k : Bool → Bool → Prog) : Prog :=
  if overlap then
    .choose 1208 (.range 0 3) fun v =>
      match Sail.Int.toNatChecked v with
      | 0 => EodCases.eodW b nopProg
      | 1 => EodCases.eodW b undefProg
      | 2 => EodCases.eodW b (k true true)
      | _ => EodCases.eodW b (k false false)
  else EodCases.eodW b (k true false)

def rankST (r : Nat) : Constraint :=
  if r == 0 then .Constraint_NONE else if r == 1 then .Constraint_NOP
  else if r == 2 then .Constraint_UNDEF else .Constraint_UNKNOWN

def wbDecodeLD (c0 : Constraint) (overlap : Bool) (msg : String)
    (m : Bool → Bool → SailM Unit) : SailM Unit := do
  let wb_unknown : Bool := false
  let wback : Bool := true
  let (_c, wb_unknown, wback) ← (( do
    if overlap then
      (do
        let w__0 ← (( do (ConstrainUnpredictable .Unpredictable_WBOVERLAPLD) ) : SailM Constraint )
        let c := (w__0 : Constraint)
        ArmFull.assert ((BEq.beq c Constraint.Constraint_WBSUPPRESS) ||
          ((BEq.beq c Constraint.Constraint_UNKNOWN) ||
          ((BEq.beq c Constraint.Constraint_UNDEF) || (BEq.beq c Constraint.Constraint_NOP)))) msg
        let (wb_unknown, wback) ← (( do
          match c with
          | .Constraint_WBSUPPRESS =>
            (let wback : Bool := false
            (pure ((wb_unknown, wback))))
          | .Constraint_UNKNOWN =>
            (let wb_unknown : Bool := true
            (pure ((wb_unknown, wback))))
          | .Constraint_UNDEF =>
            (do
              (__ArmCertEndOfDecode ())
              sailThrow ((.Error_Undefined ())))
          | .Constraint_NOP =>
            (do
              (__ArmCertEndOfDecode ())
              (EndOfInstruction ())
              (pure ((wb_unknown, wback))))
          | _ => (pure ((wb_unknown, wback))) ) : SailM (Bool × Bool) )
        (pure ((c, wb_unknown, wback))))
    else (pure ((c0, wb_unknown, wback))) ) : SailM (Constraint × Bool × Bool) )
  (__ArmCertEndOfDecode ())
  m wback wb_unknown

def wbDecodeST (overlap : Bool) (msg : String) (m : Bool → SailM Unit) : SailM Unit := do
  let rt_unknown ← (( do
    if overlap then
      (do
        let c ← ConstrainUnpredictable .Unpredictable_WBOVERLAPST
        ArmFull.assert ((BEq.beq c Constraint.Constraint_NONE) ||
          ((BEq.beq c Constraint.Constraint_UNKNOWN) ||
          ((BEq.beq c Constraint.Constraint_UNDEF) || (BEq.beq c Constraint.Constraint_NOP)))) msg
        match c with
        | .Constraint_NONE => pure false
        | .Constraint_UNKNOWN => pure true
        | .Constraint_UNDEF =>
          (do
            (__ArmCertEndOfDecode ())
            sailThrow ((.Error_Undefined ())))
        | .Constraint_NOP =>
          (do
            (__ArmCertEndOfDecode ())
            (EndOfInstruction ())
            (pure false))
        | _ => pure false)
    else pure false ) : SailM Bool )
  (__ArmCertEndOfDecode ())
  m rt_unknown

theorem wbst_pair (t : State) : ∃ v : Int,
    ConstrainUnpredictable .Unpredictable_WBOVERLAPST t =
      .ok (rankST (Sail.Int.toNatChecked v)) (bumpState 1209 t) ∧
    ∀ g : Int → Prog, (Prog.choose 1209 (.range 0 3) g).run t = (g v).run (bumpState 1209 t) := by
  obtain ⟨v, hv⟩ : ∃ v, undefined_range_at (nextLabel 1209 t) 0 3 (bumpState 1209 t) =
      .ok v (bumpState 1209 t) := ⟨_, rfl⟩
  refine ⟨v, ?_, fun g => ?_⟩
  · simp only [ConstrainUnpredictable, C47PickWBOVERLAPST, bind_assoc, bind_map_left]
    rw [bind_okS (occLabel_run 1209 t), bind_okS hv]
    rfl
  · simp only [run_choose, Undef.run]
    simp only [hv]

theorem wbDecodeLD_run (c0 : Constraint) (b overlap : Bool) (msg : String)
    (m : Bool → Bool → SailM Unit) (k : Bool → Bool → Prog)
    (t : State) (hb : featureAt t.regs .FEAT_BTI = b) (nrw : t.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt t.regs .FEAT_AA64EL0 = true)
    (hmk : ∀ wb wbU (u : State), u.regs = t.regs → m wb wbU u = (k wb wbU).run u) :
    wbDecodeLD c0 overlap msg m t = (wbOverlapLD b overlap k).run t := by
  unfold wbDecodeLD wbOverlapLD
  cases overlap
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact eod_bind b _ _ t hb nrw aa64 (hmk _ _ t rfl)
  obtain ⟨v, hcu, hch⟩ := wbld_pair t
  simp only [↓reduceIte, bind_assoc]
  rw [bind_okS hcu, hch]
  have hr : (bumpState 1208 t).regs = t.regs := rfl
  rcases rank_cases (Sail.Int.toNatChecked v) with h | h | h | h
  · simp (config := { decide := true }) only [h, rankLD, beq_self_eq_true, ↓reduceIte,
      ArmFull.assert, PreSail.assert, pure_bind, bind_assoc, reduceCtorEq, Bool.or_true,
      Bool.true_or]
    exact nop_run b (bumpState 1208 t) hb nrw aa64 _
  · simp (config := { decide := true }) only [h, rankLD, ↓reduceIte, ArmFull.assert, PreSail.assert,
      pure_bind, bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact eod_bind b _ undefProg _ hb nrw aa64 rfl
  · simp (config := { decide := true }) only [h, rankLD, ↓reduceIte, ArmFull.assert, PreSail.assert,
      pure_bind, bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact eod_bind b _ _ _ hb nrw aa64 (hmk _ _ _ hr)
  · have h0 : (Sail.Int.toNatChecked v == 0) = false := by simp; omega
    have h1 : (Sail.Int.toNatChecked v == 1) = false := by simp; omega
    have h2 : (Sail.Int.toNatChecked v == 2) = false := by simp; omega
    match hR : Sail.Int.toNatChecked v, h with
    | n + 3, _ =>
      simp (config := { decide := true }) only [hR, rankLD, ↓reduceIte, ArmFull.assert,
        PreSail.assert, pure_bind, bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or,
        Bool.false_eq_true] at h0 h1 h2 ⊢
      exact eod_bind b _ _ _ hb nrw aa64 (hmk _ _ _ hr)

theorem wbDecodeST_run (b overlap : Bool) (msg : String) (m : Bool → SailM Unit)
    (k : Bool → Prog) (t : State) (hb : featureAt t.regs .FEAT_BTI = b)
    (nrw : t.regs.PSTATE.nRW = 0#1) (aa64 : featureAt t.regs .FEAT_AA64EL0 = true)
    (hmk : ∀ rtU (u : State), u.regs = t.regs → m rtU u = (k rtU).run u) :
    wbDecodeST overlap msg m t = (wbOverlapST b overlap k).run t := by
  unfold wbDecodeST wbOverlapST
  cases overlap
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact eod_bind b _ _ t hb nrw aa64 (hmk _ t rfl)
  obtain ⟨v, hcu, hch⟩ := wbst_pair t
  simp only [↓reduceIte, bind_assoc]
  rw [bind_okS hcu, hch]
  have hr : (bumpState 1209 t).regs = t.regs := rfl
  rcases rank_cases (Sail.Int.toNatChecked v) with h | h | h | h
  · simp (config := { decide := true }) only [h, rankST, beq_self_eq_true, ↓reduceIte,
      ArmFull.assert, PreSail.assert, pure_bind, bind_assoc, reduceCtorEq, Bool.or_true,
      Bool.true_or]
    exact eod_bind b _ _ _ hb nrw aa64 (hmk _ _ hr)
  · simp (config := { decide := true }) only [h, rankST, ↓reduceIte, ArmFull.assert, PreSail.assert,
      pure_bind, bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact nop_run b (bumpState 1209 t) hb nrw aa64 _
  · simp (config := { decide := true }) only [h, rankST, ↓reduceIte, ArmFull.assert, PreSail.assert,
      pure_bind, bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact eod_bind b _ undefProg _ hb nrw aa64 rfl
  · have h0 : (Sail.Int.toNatChecked v == 0) = false := by simp; omega
    have h1 : (Sail.Int.toNatChecked v == 1) = false := by simp; omega
    have h2 : (Sail.Int.toNatChecked v == 2) = false := by simp; omega
    match hR : Sail.Int.toNatChecked v, h with
    | n + 3, _ =>
      simp (config := { decide := true }) only [hR, rankST, ↓reduceIte, ArmFull.assert,
        PreSail.assert, pure_bind, bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or,
        Bool.false_eq_true] at h0 h1 h2 ⊢
      exact eod_bind b _ _ _ hb nrw aa64 (hmk _ _ hr)

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreSingleKit
