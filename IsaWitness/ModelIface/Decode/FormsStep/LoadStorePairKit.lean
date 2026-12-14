/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedWBKit
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.BigEndian
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.UserView.ReadOk
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.LdstKit IsaWitness.Std.Forms.AddSubShift
open IsaWitness.Std.Mem (accGPRProg accSites accGPR0 adDraw)
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedWBKit
open IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts
open IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.PairFrames.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1
open IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairKit

variable
  [IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.PairFrames.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

/-! ## Pair program definitions -/

def bigEnd (r : Regs) : Bool := _get_SCTLRType_E0E (sctlr0 r) != 0#1

def bigEndState (s : State) : State :=
  bumpState 667 (skipState (regime0Sites s.regs) (bumpState 739 s))

def bigEndProg (k : Bool → Prog) : Prog :=
  .bump 739 <| .skip (fun r => regime0Sites r) <| .bump 667 <| .peek bigEnd k

def halves (dsz : Nat) (be : Bool) (full : BitVec (2 * dsz)) : BitVec dsz × BitVec dsz :=
  if be then
    (Sail.BitVec.castWidth
      (Sail.BitVec.extractLsb full (Sail.Int.toNatChecked (((2 : Int) * dsz) - 1)) dsz),
     Sail.BitVec.castWidth
      (Sail.BitVec.extractLsb full (Sail.Int.toNatChecked ((dsz : Int) - 1)) 0))
  else
    (Sail.BitVec.castWidth
      (Sail.BitVec.extractLsb full (Sail.Int.toNatChecked ((dsz : Int) - 1)) 0),
     Sail.BitVec.castWidth
      (Sail.BitVec.extractLsb full (Sail.Int.toNatChecked (((2 : Int) * dsz) - 1)) dsz))

def pval {dsz : Nat} (signed : Bool) (v : BitVec dsz) : BitVec 64 :=
  if signed then sign_extend v 64 else Sail.BitVec.zeroExtend v 64

def setPair (dsz : Nat) (signed rtU : Bool) (Rt Rt2 : BitVec 5) (d1 d2 : BitVec dsz)
    (k : Prog) : Prog :=
  if rtU then
    .choose 6 (.bits (Sail.Int.toNatChecked (dsz : Int))) fun u1 =>
    .choose 6 (.bits (Sail.Int.toNatChecked (dsz : Int))) fun u2 =>
      setX Rt (pval signed (Sail.BitVec.castWidth u1 : BitVec dsz))
        (setX Rt2 (pval signed (Sail.BitVec.castWidth u2 : BitVec dsz)) k)
  else setX Rt (pval signed d1) (setX Rt2 (pval signed d2) k)

def pbytes (dsz : Nat) : Nat := Sail.Int.toNatChecked ((dsz : Int).ediv 8)

def pbytes2 (dsz : Nat) : Nat := Sail.Int.toNatChecked (2 * (pbytes dsz : Int))

def pairLoadProg (dsz : Nat) (signed : Bool) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64)
    (post wb wbU rtU tc : Bool) : Prog :=
  .bump 4456 <| .bump 4457 <| .bump 4458 <|
  accGPRProg .MemOp_LOAD false false tc fun acc =>
  baseProg Rn fun base =>
  .test (fun s => featureAt s.regs .FEAT_LSE2 && !signed)
    (.call (fun _ => .mem (.readP (if !post then base + offset else base) (pbytes2 dsz) acc true))
      fun full =>
      bigEndProg fun be =>
        setPair dsz signed rtU Rt Rt2 (halves dsz be (Sail.BitVec.castWidth full)).1
          (halves dsz be (Sail.BitVec.castWidth full)).2 (wbTail Rn wb wbU (base + offset)))
    (.call (fun _ => .mem (.read (BitVec.addInt (if !post then base + offset else base) 0)
        (pbytes dsz) acc)) fun d1 =>
     .call (fun _ => .mem (.read
        (BitVec.addInt (if !post then base + offset else base) (pbytes dsz))
        (pbytes dsz) acc)) fun d2 =>
      setPair dsz signed rtU Rt Rt2
        (Sail.BitVec.castWidth (Sail.BitVec.castWidth d1 : BitVec (dsz / 8 * 8)))
        (Sail.BitVec.castWidth (Sail.BitVec.castWidth d2 : BitVec (dsz / 8 * 8)))
        (wbTail Rn wb wbU (base + offset)))

def pairFull (dsz : Nat) (be : Bool) (d1 d2 : BitVec dsz) : BitVec (2 * dsz) :=
  if be then Sail.BitVec.castWidth (d1 +++ d2) else Sail.BitVec.castWidth (d2 +++ d1)

def pairStoreProg (dsz : Nat) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64)
    (post wb wbU rtU tc : Bool) : Prog :=
  .bump 4456 <| .bump 4457 <| .bump 4458 <|
  accGPRProg .MemOp_STORE false false tc fun acc =>
  baseProg Rn fun base =>
  storeDataProg dsz Rt (rtU && Rt.toNat == Rn.toNat) fun d1 =>
  storeDataProg dsz Rt2 (rtU && Rt2.toNat == Rn.toNat) fun d2 =>
  .test (fun s => featureAt s.regs .FEAT_LSE2)
    (.bump 4459 <| bigEndProg fun be =>
      .call (fun _ => .mem (.writeP (if !post then base + offset else base) (pbytes2 dsz) acc true
          (Sail.BitVec.castWidth (pairFull dsz be d1 d2)))) fun _ =>
        wbTail Rn wb wbU (base + offset))
    (.call (fun _ => .mem (.write (BitVec.addInt (if !post then base + offset else base) 0)
        (pbytes dsz) acc (Sail.BitVec.castWidth d1))) fun _ =>
     .call (fun _ => .mem (.write
        (BitVec.addInt (if !post then base + offset else base) (pbytes dsz)) (pbytes dsz) acc
        (Sail.BitVec.castWidth d2))) fun _ =>
      wbTail Rn wb wbU (base + offset))

/-! ## Pair overlap decode definitions -/

def ldpOverlap (b overlap : Bool) (k : Bool → Prog) : Prog :=
  if overlap then
    .choose 1197 (.range 0 2) fun v =>
      match Sail.Int.toNatChecked v with
      | 0 => EodCases.eodW b nopProg
      | 1 => EodCases.eodW b undefProg
      | _ => EodCases.eodW b (k true)
  else EodCases.eodW b (k false)

def pairOverlapLD (b ovWB ovLDP wb0 : Bool) (k : Bool → Bool → Bool → Prog) : Prog :=
  if ovWB then
    .choose 1208 (.range 0 3) fun v =>
      match Sail.Int.toNatChecked v with
      | 0 => EodCases.eodW b nopProg
      | 1 => EodCases.eodW b undefProg
      | 2 => ldpOverlap b ovLDP fun rtU => k rtU true wb0
      | _ => ldpOverlap b ovLDP fun rtU => k rtU false false
  else ldpOverlap b ovLDP fun rtU => k rtU false wb0

def rankLDP (r : Nat) : Constraint :=
  if r == 0 then .Constraint_NOP else if r == 1 then .Constraint_UNDEF else .Constraint_UNKNOWN

def wbldBlock (ovWB wb0 : Bool) (msg : String) : SailM (Bool × Bool) := do
  let wb_unknown : Bool := false
  let wback : Bool := wb0
  if ovWB then
    (do
      let c ← (( do (ConstrainUnpredictable .Unpredictable_WBOVERLAPLD) ) : SailM Constraint)
      ArmFull.assert ((BEq.beq c Constraint.Constraint_WBSUPPRESS) ||
        ((BEq.beq c Constraint.Constraint_UNKNOWN) ||
        ((BEq.beq c Constraint.Constraint_UNDEF) || (BEq.beq c Constraint.Constraint_NOP)))) msg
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
      | _ => (pure ((wb_unknown, wback))))
  else (pure ((wb_unknown, wback)))

def ldpBlock (ovLDP : Bool) (msg : String) : SailM Bool := do
  let rt_unknown : Bool := false
  if ovLDP then
    (do
      let c ← (( do (ConstrainUnpredictable .Unpredictable_LDPOVERLAP) ) : SailM Constraint )
      ArmFull.assert ((BEq.beq c Constraint.Constraint_UNKNOWN) ||
        ((BEq.beq c Constraint.Constraint_UNDEF) || (BEq.beq c Constraint.Constraint_NOP))) msg
      match c with
      | .Constraint_UNKNOWN => (pure (true))
      | .Constraint_UNDEF =>
        (do
          (__ArmCertEndOfDecode ())
          sailThrow ((.Error_Undefined ())))
      | .Constraint_NOP =>
        (do
          (__ArmCertEndOfDecode ())
          (EndOfInstruction ())
          (pure (rt_unknown)))
      | _ => (pure (rt_unknown)))
  else (pure (rt_unknown))

def pairDecodeLD (ovWB ovLDP wb0 : Bool) (msg1 msg3 msg4 : String) (dsOk : Bool)
    (m : Bool → Bool → Bool → SailM Unit) : SailM Unit := do
  let (wb_unknown, wback) ← wbldBlock ovWB wb0 msg1
  let rt_unknown ← ldpBlock ovLDP msg3
  ArmFull.assert dsOk msg4
  (__ArmCertEndOfDecode ())
  m rt_unknown wb_unknown wback

/-! ## Execution run theorems -/

private theorem bigEndian_gpr_run (s : State) (el0 : s.regs.PSTATE.EL = 0#2)
    (nrw : s.regs.PSTATE.nRW = 0#1) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    BigEndian .AccessType_GPR s = .ok (bigEnd s.regs) (bigEndState s) :=
  bigEndian_run' .AccessType_GPR rfl s ⟨el0, nrw, h32, h64⟩

private theorem lse2_run (s : State) : HaveLSE2Ext () s = .ok (featureAt s.regs .FEAT_LSE2) s :=
  feature_run .FEAT_LSE2 s

private theorem bind_match {α β : Type} (x : SailM α) (f : α → SailM β) (s : State) :
    (x >>= f) s = match x s with
      | .ok v t => f v t
      | .error e t => .error e t := by
  show EStateM.bind x f s = _
  rcases h : x s with ⟨v, t⟩ | ⟨e, t⟩ <;> simp only [EStateM.bind, h]

private theorem writeX64_pstate (d : BitVec 5) (v : BitVec 64) (r : Regs) :
    (writeX64 d v r).PSTATE = r.PSTATE := by
  unfold writeX64; split <;> rfl

private theorem xw64_run (Rt : BitVec 5) (v : BitVec 64) (k : Prog) (m : SailM Unit) (s : State)
    (hk : m { s with regs := writeX64 Rt v s.regs } =
      k.run { s with regs := writeX64 Rt v s.regs }) :
    (X_set (Rt.toNat : Int) 64 v >>= fun _ => m) s = (setX Rt v k).run s := by
  simp only [setX, run_setRegs]
  rw [bind_okS (x_write64_total_spec Rt.toNat v s Rt.isLt)]
  by_cases h : Rt.toNat = 31
  · simp only [h, ↓reduceIte]; simpa [writeX64, h] using hk
  · simp only [h, ↓reduceIte]; simpa [writeX64, h] using hk

private theorem xw32_run (Rt : BitVec 5) (v : BitVec 32) (k : Prog) (m : SailM Unit) (s : State)
    (hk : m { s with regs := writeX64 Rt (Sail.BitVec.zeroExtend v 64) s.regs } =
      k.run { s with regs := writeX64 Rt (Sail.BitVec.zeroExtend v 64) s.regs }) :
    (X_set (Rt.toNat : Int) 32 v >>= fun _ => m) s =
      (setX Rt (Sail.BitVec.zeroExtend v 64) k).run s := by
  simp only [setX, run_setRegs]
  rw [bind_okS (x_write32_total_spec Rt.toNat v s Rt.isLt)]
  by_cases h : Rt.toNat = 31
  · simp only [h, ↓reduceIte]; simpa [writeX64, h] using hk
  · simp only [h, ↓reduceIte]; simpa [writeX64, h] using hk

private theorem zx64 (v : BitVec 64) : Sail.BitVec.zeroExtend v 64 = v := by
  simp [Sail.BitVec.zeroExtend]

private theorem pairTail_run (dsz : Nat) (signed : Bool)
    (hd : (dsz = 32 ∧ signed = false) ∨ (dsz = 64 ∧ signed = false) ∨
      (dsz = 32 ∧ signed = true))
    (Rt Rt2 : BitVec 5) (rtU : Bool) (wbM : SailM Unit) (K : Prog)
    (d1 d2 : BitVec dsz) (st : State)
    (hwb : ∀ t : State, t.regs.PSTATE.EL = 0#2 → wbM t = K.run t)
    (hel : st.regs.PSTATE.EL = 0#2) :
    (((if rtU = true then
          (__UNKNOWN_bits dsz >>= fun a => __UNKNOWN_bits dsz >>= fun a_1 =>
            pure ((Sail.BitVec.castWidth a : BitVec dsz),
              (Sail.BitVec.castWidth a_1 : BitVec dsz)))
        else pure (d1, d2)) >>= fun x =>
      (if signed = true then
          (X_set (Rt.toNat : Int) 64 (sign_extend x.fst 64) >>= fun _ =>
            X_set (Rt2.toNat : Int) 64 (sign_extend x.snd 64))
        else
          (X_set (Rt.toNat : Int) dsz (Sail.BitVec.castWidth x.fst) >>= fun _ =>
            X_set (Rt2.toNat : Int) dsz (Sail.BitVec.castWidth x.snd))) >>= fun _ => wbM)
        : SailM Unit) st =
      (setPair dsz signed rtU Rt Rt2 d1 d2 K).run st := by
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases rtU <;>
    simp only [setPair, pval, ↓reduceIte, Bool.false_eq_true, pure_bind, bind_assoc,
      Sail.BitVec.castWidth_eq, zx64]
  · refine xw32_run _ _ _ _ _ ?_; refine xw32_run _ _ _ _ _ ?_
    exact hwb _ (by simp only [writeX64_pstate]; exact hel)
  · refine unknown_run _ _ _ _ fun w1 => ?_
    refine unknown_run _ _ _ _ fun w2 => ?_
    try simp only [pure_bind, bind_assoc, Sail.BitVec.castWidth_eq]
    refine xw32_run _ _ _ _ _ ?_; refine xw32_run _ _ _ _ _ ?_
    exact hwb _ (by simp only [writeX64_pstate, bump_regs]; exact hel)
  · refine xw64_run _ _ _ _ _ ?_; refine xw64_run _ _ _ _ _ ?_
    exact hwb _ (by simp only [writeX64_pstate]; exact hel)
  · refine unknown_run _ _ _ _ fun w1 => ?_
    refine unknown_run _ _ _ _ fun w2 => ?_
    try simp only [pure_bind, bind_assoc, Sail.BitVec.castWidth_eq, zx64]
    refine xw64_run _ _ _ _ _ ?_; refine xw64_run _ _ _ _ _ ?_
    exact hwb _ (by simp only [writeX64_pstate, bump_regs]; exact hel)
  · refine xw64_run _ _ _ _ _ ?_; refine xw64_run _ _ _ _ _ ?_
    exact hwb _ (by simp only [writeX64_pstate]; exact hel)
  · refine unknown_run _ _ _ _ fun w1 => ?_
    refine unknown_run _ _ _ _ fun w2 => ?_
    try simp only [pure_bind, bind_assoc, Sail.BitVec.castWidth_eq]
    refine xw64_run _ _ _ _ _ ?_; refine xw64_run _ _ _ _ _ ?_
    exact hwb _ (by simp only [writeX64_pstate, bump_regs]; exact hel)

set_option hygiene false in
local macro "pair_load_tail" hc:term "," hacc:ident "," hn:term "," sg:term "," st:term ","
    hd:ident "," rtU:ident "," post:ident : tactic => `(tactic| (
  simp only [Bool.not_false, Bool.not_true, run_call, run_test, Call.run, Mem.Call.run, pbytes,
    pbytes2, bind_assoc]
  refine (bind_okS (lse2_run _)).trans ?_
  rw [pure_bind]
  by_cases hl : (featureAt ($st).regs .FEAT_LSE2 && !$sg) = true
  · simp only [hl, ↓reduceIte, bind_assoc, bind_map_left]
    rw [bind_match]
    split
    · rename_i v s1 hres
      have hc1 := execConfig_of_readCfg (memReadP_readCfg _ _ _ _ $st v s1 hres) $hc
      rw [$hacc:ident,
        bind_okS (bigEndian_gpr_run s1 hc1.el0 hc1.aarch64 hc1.noAArch32Above hc1.aa64el0),
        pure_bind]
      simp only [hres, bigEndProg, run_bump, run_skip, run_peek, bigEndState, bump_regs,
        skipState_regs]
      exact pairTail_run _ _ $hd _ _ _ _ _ _ _ _
        (fun t ht => by
          cases $post:ident <;>
            simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;>
          first | exact wbTailSP_run _ $hn _ _ _ t ht | exact wbTailX_run _ $hn _ _ _ t)
        (by simp only [bump_regs, skipState_regs]; exact hc1.el0)
    · rename_i e s1 hres
      try simp only [hres]
  · simp only [hl, ↓reduceIte, bind_assoc, Bool.false_eq_true, bind_map_left]
    rw [bind_match]
    split
    · rename_i v s1 hres
      have hc1 := execConfig_of_readCfg (memRead_readCfg _ _ _ $st v s1 hres) $hc
      simp only [hres]
      rw [bind_match]
      split
      · rename_i v2 s2 hres2
        have hc2 := execConfig_of_readCfg (memRead_readCfg _ _ _ s1 v2 s2 hres2) hc1
        try simp only [hres2, pure_bind]
        exact pairTail_run _ _ $hd _ _ _ _ _ _ _ _
          (fun t ht => by
            cases $post:ident <;>
              simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;>
            first | exact wbTailSP_run _ $hn _ _ _ t ht | exact wbTailX_run _ $hn _ _ _ t)
          hc2.el0
      · rename_i e s2 hres2
        try simp only [hres2]
    · rename_i e s1 hres
      try simp only [hres]))

theorem pairLoad_run (dsz : Nat) (signed : Bool)
    (hd : (dsz = 32 ∧ signed = false) ∨ (dsz = 64 ∧ signed = false) ∨
      (dsz = 32 ∧ signed = true))
    (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64) (post wb wbU rtU tc : Bool)
    (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_pair_general_post_idx dsz .MemOp_LOAD Rn.toNat false offset post
      rtU signed Rt.toNat Rt2.toNat tc wbU wb s =
      (pairLoadProg dsz signed Rn Rt Rt2 offset post wb wbU rtU tc).run s := by
  unfold execute_aarch64_instrs_memory_pair_general_post_idx
  simp only [pairLoadProg, run_bump, accGPRProg_run]
  refine (bind_dead _ _ s (bumpState 4456 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4457 (bumpState 4456 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4458 (bumpState 4457 (bumpState 4456 s)))
    default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have hp : (s.regs.PSTATE.EL != EL0) = false := by simp [hm.el0, EL0]
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE)
    (s' := bumpState 4458 (bumpState 4457 (bumpState 4456 s))) rfl).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_LOAD false (s.regs.PSTATE.EL != EL0) tc
    (bumpState 4458 (bumpState 4457 (bumpState 4456 s))) hm.el0 hm.noAArch32Above hm.aa64el0
    hm.securityEncoding hm.nRW)).trans ?_
  rw [hp]
  generalize hacc0 : accGPR0 MemOp.MemOp_LOAD false false tc
    (adDraw (bumpState 4458 (bumpState 4457 (bumpState 4456 s))))
    (bumpState 4458 (bumpState 4457 (bumpState 4456 s))).regs = acc
  have hacc : acc.acctype = .AccessType_GPR := by rw [← hacc0]; rfl
  generalize ht : skipState (accSites (bumpState 4458 (bumpState 4457 (bumpState 4456 s))).regs)
    (bumpState 769 (bumpState 4458 (bumpState 4457 (bumpState 4456 s)))) = t
  have hrt : t.regs = s.regs := by rw [← ht, skipState_regs]; rfl
  by_cases hn : Rn.toNat = 31
  · simp only [hn, beq_self_eq_true, ↓reduceIte, baseProg, bind_assoc]
    refine spCheckProg_run _ _ t (by rw [hrt]; exact hm.el0)
      (by rw [hrt]; exact hm.noAArch32Above) (by rw [hrt]; exact hm.aa64el0) ?_
    have hr : (spCheckState t).regs = s.regs := by
      simp [spCheckState, skipState_regs, bump_regs, hrt]
    rw [run_peek]
    refine (bind_okS (sp_read_el0 _ (by rw [hr]; exact hm.el0))).trans ?_
    have hc : ReadyBtiStep.ExecutionConfig (spCheckState t).regs := by
      rw [hr]
      exact ⟨hm.el0, hm.nRW, hm.aa64el0, hm.noAArch32Above, hm.implementationParameters⟩
    generalize spCheckState t = u at hc ⊢
    pair_load_tail hc, hacc, hn, signed, u, hd, rtU, post
  · have hb : (Rn.toNat == 31) = false := by simp [hn]
    simp only [hb, ↓reduceIte, baseProg, hn, Bool.false_eq_true, bind_assoc]
    rw [run_peek]
    refine (bind_okS (x_read64_total_spec Rn.toNat t Rn.isLt)).trans ?_
    have hc : ReadyBtiStep.ExecutionConfig t.regs := by
      rw [hrt]
      exact ⟨hm.el0, hm.nRW, hm.aa64el0, hm.noAArch32Above, hm.implementationParameters⟩
    try simp only [rd64, hn, ↓reduceIte]
    pair_load_tail hc, hacc, hn, signed, t, hd, rtU, post

private theorem pairData_run (dsz : Nat) (hd : dsz = 32 ∨ dsz = 64) (Rt Rt2 : BitVec 5)
    (u1 u2 : Bool) (R : BitVec dsz → BitVec dsz → SailM Unit)
    (K : BitVec dsz → BitVec dsz → Prog) (st : State)
    (hK : ∀ d1 d2 (t : State), t.regs = st.regs → R d1 d2 t = (K d1 d2).run t) :
    (((if u1 = true then (Sail.BitVec.castWidth <$> __UNKNOWN_bits dsz : SailM (BitVec dsz))
        else Sail.BitVec.castWidth <$> X_read (Rt.toNat : Int) dsz) >>= fun x =>
      (if u2 = true then (Sail.BitVec.castWidth <$> __UNKNOWN_bits dsz : SailM (BitVec dsz))
        else Sail.BitVec.castWidth <$> X_read (Rt2.toNat : Int) dsz) >>= fun x_1 => R x x_1)
        : SailM Unit) st =
      (storeDataProg dsz Rt u1 fun d1 => storeDataProg dsz Rt2 u2 fun d2 => K d1 d2).run st := by
  rcases hd with rfl | rfl <;> cases u1 <;> cases u2 <;>
    simp (config := { decide := true }) only [storeDataProg, ↓reduceIte, Bool.false_eq_true,
      bind_map_left, run_peek, storeData, reduceCtorEq]
  all_goals first
    | (refine (bind_okS (x_read32_total_spec _ _ Rt.isLt)).trans ?_)
    | (refine (bind_okS (x_read64_total_spec _ _ Rt.isLt)).trans ?_)
    | (refine unknown_run _ _ _ _ (fun w1 => ?_))
  all_goals first
    | (refine (bind_okS (x_read32_total_spec _ _ Rt2.isLt)).trans ?_)
    | (refine (bind_okS (x_read64_total_spec _ _ Rt2.isLt)).trans ?_)
    | (refine unknown_run _ _ _ _ (fun w2 => ?_))
  all_goals (try simp only [run_peek])
  all_goals (try simp (config := { decide := true }) only [storeData, Sail.BitVec.castWidth_eq,
    ↓reduceIte, reduceCtorEq])
  all_goals exact hK _ _ _ (by first | rfl | simp only [bump_regs])

private theorem call_bind {α : Type} (c : State → Call α) (k : α → Prog) (x : SailM α)
    (f : α → SailM Unit) (s : State) (hx : (c s).run = x)
    (hk : ∀ v t, x s = .ok v t → f v t = (k v).run t) :
    (x >>= f) s = (Prog.call c k).run s := by
  rw [run_call, hx, bind_match]
  rcases h : x s with ⟨v, t⟩ | ⟨e, t⟩
  · exact hk v t h
  · rfl

set_option hygiene false in
local macro "pair_store_mem" hc:term "," hacc:ident "," hn:term "," st:term "," post:ident :
    tactic => `(tactic| (
  simp only [run_test, pbytes, pbytes2, bind_assoc]
  refine (bind_okS (lse2_run _)).trans ?_
  by_cases hl : featureAt ($st).regs .FEAT_LSE2 = true
  · simp only [hl, ↓reduceIte, bind_assoc, bind_map_left, run_bump]
    obtain ⟨v0, hv0⟩ : ∃ v0, undefined_bitvector_at (nextLabel 4459 $st)
        (Sail.Int.toNatChecked (2 * (_ : Int))) (bumpState 4459 $st) =
        .ok v0 (bumpState 4459 $st) := ⟨_, rfl⟩
    rw [bind_okS (occLabel_run 4459 $st), bind_okS hv0]
    rw [$hacc:ident,
      bind_okS (bigEndian_gpr_run (bumpState 4459 $st) ($hc).el0 ($hc).aarch64
        ($hc).noAArch32Above ($hc).aa64el0)]
    simp only [bigEndProg, run_bump, run_skip, run_peek, bigEndState, bump_regs, skipState_regs,
      pairFull]
    have hel : (bumpState 667 (skipState (regime0Sites ($st).regs)
        (bumpState 739 (bumpState 4459 $st)))).regs.PSTATE.EL = 0#2 := by
      simp only [bump_regs, skipState_regs]; exact ($hc).el0
    refine call_bind _ _ _ _ _ rfl (fun v1 s1 hres => ?_)
    have hel1 := memSet1_ok_el0 _ _ _ _ _ _ _ hres hel
    cases $post:ident <;>
      simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;>
      first | exact wbTailSP_run _ $hn _ _ _ _ hel1 | exact wbTailX_run _ $hn _ _ _ _
  · simp only [hl, ↓reduceIte, bind_assoc, Bool.false_eq_true]
    refine call_bind _ _ _ _ _ rfl (fun v1 s1 hres => ?_)
    have hel1 := memSet_ok_el0 _ _ _ _ _ _ hres ($hc).el0
    refine call_bind _ _ _ _ _ rfl (fun v2 s2 hres2 => ?_)
    have hel2 := memSet_ok_el0 _ _ _ _ _ _ hres2 hel1
    cases $post:ident <;>
      simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;>
      first | exact wbTailSP_run _ $hn _ _ _ _ hel2 | exact wbTailX_run _ $hn _ _ _ _))

theorem pairStore_run (dsz : Nat) (hd : dsz = 32 ∨ dsz = 64) (Rn Rt Rt2 : BitVec 5)
    (offset : BitVec 64) (post wb wbU rtU tc : Bool) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_pair_general_post_idx dsz .MemOp_STORE Rn.toNat false offset post
      rtU false Rt.toNat Rt2.toNat tc wbU wb s =
      (pairStoreProg dsz Rn Rt Rt2 offset post wb wbU rtU tc).run s := by
  unfold execute_aarch64_instrs_memory_pair_general_post_idx
  simp only [pairStoreProg, run_bump, accGPRProg_run]
  refine (bind_dead _ _ s (bumpState 4456 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4457 (bumpState 4456 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4458 (bumpState 4457 (bumpState 4456 s)))
    default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have hp : (s.regs.PSTATE.EL != EL0) = false := by simp [hm.el0, EL0]
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE)
    (s' := bumpState 4458 (bumpState 4457 (bumpState 4456 s))) rfl).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_STORE false (s.regs.PSTATE.EL != EL0) tc
    (bumpState 4458 (bumpState 4457 (bumpState 4456 s))) hm.el0 hm.noAArch32Above hm.aa64el0
    hm.securityEncoding hm.nRW)).trans ?_
  rw [hp]
  generalize hacc0 : accGPR0 MemOp.MemOp_STORE false false tc
    (adDraw (bumpState 4458 (bumpState 4457 (bumpState 4456 s))))
    (bumpState 4458 (bumpState 4457 (bumpState 4456 s))).regs = acc
  have hacc : acc.acctype = .AccessType_GPR := by rw [← hacc0]; rfl
  generalize ht : skipState (accSites (bumpState 4458 (bumpState 4457 (bumpState 4456 s))).regs)
    (bumpState 769 (bumpState 4458 (bumpState 4457 (bumpState 4456 s)))) = t
  have hrt : t.regs = s.regs := by rw [← ht, skipState_regs]; rfl
  by_cases hn : Rn.toNat = 31
  · simp only [hn, beq_self_eq_true, ↓reduceIte, baseProg, bind_assoc]
    refine spCheckProg_run _ _ t (by rw [hrt]; exact hm.el0)
      (by rw [hrt]; exact hm.noAArch32Above) (by rw [hrt]; exact hm.aa64el0) ?_
    have hr : (spCheckState t).regs = s.regs := by
      simp [spCheckState, skipState_regs, bump_regs, hrt]
    rw [run_peek]
    refine (bind_okS (sp_read_el0 _ (by rw [hr]; exact hm.el0))).trans ?_
    have hc : ReadyBtiStep.ExecutionConfig (spCheckState t).regs := by
      rw [hr]
      exact ⟨hm.el0, hm.nRW, hm.aa64el0, hm.noAArch32Above, hm.implementationParameters⟩
    refine pairData_run _ hd _ _ _ _ _ _ _ (fun d1 d2 u hu => ?_)
    have hcu : ReadyBtiStep.ExecutionConfig u.regs := by rw [hu]; exact hc
    pair_store_mem hcu, hacc, hn, u, post
  · have hb : (Rn.toNat == 31) = false := by simp [hn]
    simp only [hb, ↓reduceIte, baseProg, hn, Bool.false_eq_true, bind_assoc]
    rw [run_peek]
    refine (bind_okS (x_read64_total_spec Rn.toNat t Rn.isLt)).trans ?_
    have hc : ReadyBtiStep.ExecutionConfig t.regs := by
      rw [hrt]
      exact ⟨hm.el0, hm.nRW, hm.aa64el0, hm.noAArch32Above, hm.implementationParameters⟩
    try simp only [rd64, hn, ↓reduceIte]
    refine pairData_run _ hd _ _ _ _ _ _ _ (fun d1 d2 u hu => ?_)
    have hcu : ReadyBtiStep.ExecutionConfig u.regs := by rw [hu]; exact hc
    pair_store_mem hcu, hacc, hn, u, post

/-! ## Pair decode overlap run theorems -/

private theorem ldp_pair (t : State) : ∃ v : Int,
    ConstrainUnpredictable .Unpredictable_LDPOVERLAP t =
      .ok (rankLDP (Sail.Int.toNatChecked v)) (bumpState 1197 t) ∧
    ∀ g : Int → Prog, (Prog.choose 1197 (.range 0 2) g).run t = (g v).run (bumpState 1197 t) := by
  obtain ⟨v, hv⟩ : ∃ v, undefined_range_at (nextLabel 1197 t) 0 2 (bumpState 1197 t) =
      .ok v (bumpState 1197 t) := ⟨_, rfl⟩
  refine ⟨v, ?_, fun g => ?_⟩
  · simp only [ConstrainUnpredictable, C47PickLDPOVERLAP, bind_assoc, bind_map_left]
    rw [bind_okS (occLabel_run 1197 t), bind_okS hv]
    rfl
  · simp only [run_choose, Undef.run]
    simp only [hv]

theorem ldpBlock_run (b ovLDP : Bool) (msg3 msg4 : String) (dsOk : Bool) (hds : dsOk = true)
    (m : Bool → SailM Unit) (k : Bool → Prog) (t : State) (hb : featureAt t.regs .FEAT_BTI = b)
    (nrw : t.regs.PSTATE.nRW = 0#1) (aa64 : featureAt t.regs .FEAT_AA64EL0 = true)
    (hmk : ∀ rtU (u : State), u.regs = t.regs → m rtU u = (k rtU).run u) :
    (ldpBlock ovLDP msg3 >>= fun rt => ArmFull.assert dsOk msg4 >>= fun _ =>
      __ArmCertEndOfDecode () >>= fun _ => m rt) t = (ldpOverlap b ovLDP k).run t := by
  subst hds
  unfold ldpBlock ldpOverlap
  cases ovLDP
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, ArmFull.assert, PreSail.assert]
    exact eod_bind b _ _ t hb nrw aa64 (hmk _ t rfl)
  obtain ⟨v, hcu, hch⟩ := ldp_pair t
  simp only [↓reduceIte, bind_assoc, pure_bind]
  rw [bind_okS hcu, hch]
  have hr : (bumpState 1197 t).regs = t.regs := rfl
  rcases rank_cases (Sail.Int.toNatChecked v) with h | h | h | h
  · simp (config := { decide := true }) only [h, rankLDP, beq_self_eq_true, ↓reduceIte,
      ArmFull.assert, PreSail.assert, pure_bind, bind_assoc, reduceCtorEq, Bool.or_true,
      Bool.true_or]
    exact nop_run b (bumpState 1197 t) hb nrw aa64 _
  · simp (config := { decide := true }) only [h, rankLDP, ↓reduceIte, ArmFull.assert,
      PreSail.assert, pure_bind, bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact eod_bind b _ undefProg _ hb nrw aa64 rfl
  · simp (config := { decide := true }) only [h, rankLDP, ↓reduceIte, ArmFull.assert,
      PreSail.assert, pure_bind, bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact eod_bind b _ _ _ hb nrw aa64 (hmk _ _ hr)
  · have h0 : (Sail.Int.toNatChecked v == 0) = false := by simp; omega
    have h1 : (Sail.Int.toNatChecked v == 1) = false := by simp; omega
    match hR : Sail.Int.toNatChecked v, h with
    | n + 3, _ =>
      simp (config := { decide := true }) only [hR, rankLDP, ↓reduceIte, ArmFull.assert,
        PreSail.assert, pure_bind, bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or,
        Bool.false_eq_true] at h0 h1 ⊢
      exact eod_bind b _ _ _ hb nrw aa64 (hmk _ _ hr)

theorem pairDecodeLD_run (b ovWB ovLDP wb0 : Bool) (msg1 msg3 msg4 : String) (dsOk : Bool)
    (hds : dsOk = true) (m : Bool → Bool → Bool → SailM Unit) (k : Bool → Bool → Bool → Prog)
    (t : State) (hb : featureAt t.regs .FEAT_BTI = b) (nrw : t.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt t.regs .FEAT_AA64EL0 = true)
    (hmk : ∀ rtU wbU wb (u : State), u.regs = t.regs → m rtU wbU wb u = (k rtU wbU wb).run u) :
    pairDecodeLD ovWB ovLDP wb0 msg1 msg3 msg4 dsOk m t =
      (pairOverlapLD b ovWB ovLDP wb0 k).run t := by
  unfold pairDecodeLD pairOverlapLD wbldBlock
  cases ovWB
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact ldpBlock_run b ovLDP msg3 msg4 dsOk hds _ _ t hb nrw aa64 fun rtU u hu => hmk _ _ _ u hu
  obtain ⟨v, hcu, hch⟩ := wbld_pair t
  simp only [↓reduceIte, bind_assoc]
  rw [bind_okS hcu, hch]
  have hr : (bumpState 1208 t).regs = t.regs := rfl
  rcases rank_cases (Sail.Int.toNatChecked v) with h | h | h | h
  · simp (config := { decide := true }) only [h, rankLD, beq_self_eq_true, ↓reduceIte,
      ArmFull.assert, PreSail.assert, pure_bind, bind_assoc, reduceCtorEq, Bool.or_true,
      Bool.true_or]
    exact nop_run b (bumpState 1208 t) hb nrw aa64 _
  · simp (config := { decide := true }) only [h, rankLD, ↓reduceIte, ArmFull.assert,
      PreSail.assert, pure_bind, bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact eod_bind b _ undefProg _ hb nrw aa64 rfl
  · simp (config := { decide := true }) only [h, rankLD, ↓reduceIte, ArmFull.assert,
      PreSail.assert, pure_bind, bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact ldpBlock_run b ovLDP msg3 msg4 dsOk hds _ _ _ hb nrw aa64 fun rtU u hu =>
      hmk _ _ _ u (hu.trans hr)
  · have h0 : (Sail.Int.toNatChecked v == 0) = false := by simp; omega
    have h1 : (Sail.Int.toNatChecked v == 1) = false := by simp; omega
    have h2 : (Sail.Int.toNatChecked v == 2) = false := by simp; omega
    match hR : Sail.Int.toNatChecked v, h with
    | n + 3, _ =>
      simp (config := { decide := true }) only [hR, rankLD, ↓reduceIte, ArmFull.assert,
        PreSail.assert, pure_bind, bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or,
        Bool.false_eq_true] at h0 h1 h2 ⊢
      exact ldpBlock_run b ovLDP msg3 msg4 dsOk hds _ _ _ hb nrw aa64 fun rtU u hu =>
        hmk _ _ _ u (hu.trans hr)

/-! ## Non-temporal pairs (`LDNP`, `STNP`) -/

def pairLoadNAProg (dsz : Nat) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64)
    (rtU tc : Bool) : Prog :=
  .bump 4447 <| .bump 4448 <| .bump 4449 <|
  accGPRProg .MemOp_LOAD true false tc fun acc =>
  baseProg Rn fun base =>
  .test (fun s => featureAt s.regs .FEAT_LSE2)
    (.call (fun _ => .mem (.readP (base + offset) (pbytes2 dsz) acc true)) fun full =>
      bigEndProg fun be =>
        setPair dsz false rtU Rt Rt2 (halves dsz be (Sail.BitVec.castWidth full)).1
          (halves dsz be (Sail.BitVec.castWidth full)).2 speTail)
    (.call (fun _ => .mem (.read (BitVec.addInt (base + offset) 0) (pbytes dsz) acc)) fun d1 =>
     .call (fun _ => .mem (.read (BitVec.addInt (base + offset) (pbytes dsz)) (pbytes dsz) acc))
       fun d2 =>
      setPair dsz false rtU Rt Rt2
        (Sail.BitVec.castWidth (Sail.BitVec.castWidth d1 : BitVec (dsz / 8 * 8)))
        (Sail.BitVec.castWidth (Sail.BitVec.castWidth d2 : BitVec (dsz / 8 * 8))) speTail)

def pairStoreNAProg (dsz : Nat) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64)
    (rtU tc : Bool) : Prog :=
  .bump 4447 <| .bump 4448 <| .bump 4449 <|
  accGPRProg .MemOp_STORE true false tc fun acc =>
  baseProg Rn fun base =>
  storeDataProg dsz Rt (rtU && Rt.toNat == Rn.toNat) fun d1 =>
  storeDataProg dsz Rt2 (rtU && Rt2.toNat == Rn.toNat) fun d2 =>
  .call (fun _ => .mem (.write (BitVec.addInt (base + offset) 0) (pbytes dsz) acc
      (Sail.BitVec.castWidth d1))) fun _ =>
  .call (fun _ => .mem (.write (BitVec.addInt (base + offset) (pbytes dsz)) (pbytes dsz) acc
      (Sail.BitVec.castWidth d2))) fun _ =>
    speTail

def pairDecodeNA (ovLDP : Bool) (msg3 msg4 : String) (dsOk : Bool)
    (m : Bool → SailM Unit) : SailM Unit := do
  let rt_unknown ← ldpBlock ovLDP msg3
  ArmFull.assert dsOk msg4
  (__ArmCertEndOfDecode ())
  m rt_unknown

private theorem na_hd {dsz : Nat} (hd : dsz = 32 ∨ dsz = 64) :
    (dsz = 32 ∧ false = false) ∨ (dsz = 64 ∧ false = false) ∨ (dsz = 32 ∧ false = true) := by
  rcases hd with h | h
  · exact .inl ⟨h, rfl⟩
  · exact .inr (.inl ⟨h, rfl⟩)

private theorem pairTailNA_run (dsz : Nat) (hd : dsz = 32 ∨ dsz = 64) (Rt Rt2 : BitVec 5)
    (rtU : Bool) (d1 d2 : BitVec dsz) (st : State) (hel : st.regs.PSTATE.EL = 0#2) :
    (((if rtU = true then
          (__UNKNOWN_bits dsz >>= fun a => __UNKNOWN_bits dsz >>= fun a_1 =>
            pure ((Sail.BitVec.castWidth a : BitVec dsz),
              (Sail.BitVec.castWidth a_1 : BitVec dsz)))
        else pure (d1, d2)) >>= fun x =>
      X_set (Rt.toNat : Int) dsz (Sail.BitVec.castWidth x.fst) >>= fun _ =>
        X_set (Rt2.toNat : Int) dsz (Sail.BitVec.castWidth x.snd) >>= fun _ =>
          readReg Register.SPESampleInFlight >>= fun w =>
            if w = true then SPESampleGeneralPurposeLoadStore () else pure ()) : SailM Unit) st =
      (setPair dsz false rtU Rt Rt2 d1 d2 speTail).run st := by
  rw [← pairTail_run dsz false (na_hd hd) Rt Rt2 rtU _ speTail d1 d2 st
    (fun t _ => speTail_run t) hel]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]

set_option hygiene false in
local macro "pairna_load_tail" hc:term "," hacc:ident "," st:term "," hd:ident :
    tactic => `(tactic| (
  simp only [Bool.not_false, Bool.not_true, run_call, run_test, Call.run, Mem.Call.run, pbytes,
    pbytes2, bind_assoc, Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine (bind_okS (lse2_run _)).trans ?_
  by_cases hl : featureAt ($st).regs .FEAT_LSE2 = true
  · simp only [hl, ↓reduceIte, bind_assoc, bind_map_left]
    rw [bind_match]
    split
    · rename_i v s1 hres
      have hc1 := execConfig_of_readCfg (memReadP_readCfg _ _ _ _ $st v s1 hres) $hc
      rw [$hacc:ident,
        bind_okS (bigEndian_gpr_run s1 hc1.el0 hc1.aarch64 hc1.noAArch32Above hc1.aa64el0),
        pure_bind]
      simp only [hres, bigEndProg, run_bump, run_skip, run_peek, bigEndState, bump_regs,
        skipState_regs]
      exact pairTailNA_run _ $hd _ _ _ _ _ _
        (by simp only [bump_regs, skipState_regs]; exact hc1.el0)
    · rename_i e s1 hres
      try simp only [hres]
  · simp only [hl, ↓reduceIte, bind_assoc, Bool.false_eq_true, bind_map_left]
    rw [bind_match]
    split
    · rename_i v s1 hres
      have hc1 := execConfig_of_readCfg (memRead_readCfg _ _ _ $st v s1 hres) $hc
      simp only [hres]
      rw [bind_match]
      split
      · rename_i v2 s2 hres2
        have hc2 := execConfig_of_readCfg (memRead_readCfg _ _ _ s1 v2 s2 hres2) hc1
        try simp only [hres2, pure_bind]
        exact pairTailNA_run _ $hd _ _ _ _ _ _ hc2.el0
      · rename_i e s2 hres2
        try simp only [hres2]
    · rename_i e s1 hres
      try simp only [hres]))

theorem pairLoadNA_run (dsz : Nat) (hd : dsz = 32 ∨ dsz = 64) (Rn Rt Rt2 : BitVec 5)
    (offset : BitVec 64) (rtU tc : Bool) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_pair_general_no_alloc dsz .MemOp_LOAD Rn.toNat true offset false
      rtU Rt.toNat Rt2.toNat tc false s =
      (pairLoadNAProg dsz Rn Rt Rt2 offset rtU tc).run s := by
  unfold execute_aarch64_instrs_memory_pair_general_no_alloc
  simp only [pairLoadNAProg, run_bump, accGPRProg_run]
  refine (bind_dead _ _ s (bumpState 4447 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4448 (bumpState 4447 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4449 (bumpState 4448 (bumpState 4447 s)))
    default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have hp : (s.regs.PSTATE.EL != EL0) = false := by simp [hm.el0, EL0]
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE)
    (s' := bumpState 4449 (bumpState 4448 (bumpState 4447 s))) rfl).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_LOAD true (s.regs.PSTATE.EL != EL0) tc
    (bumpState 4449 (bumpState 4448 (bumpState 4447 s))) hm.el0 hm.noAArch32Above hm.aa64el0
    hm.securityEncoding hm.nRW)).trans ?_
  rw [hp]
  generalize hacc0 : accGPR0 MemOp.MemOp_LOAD true false tc
    (adDraw (bumpState 4449 (bumpState 4448 (bumpState 4447 s))))
    (bumpState 4449 (bumpState 4448 (bumpState 4447 s))).regs = acc
  have hacc : acc.acctype = .AccessType_GPR := by rw [← hacc0]; rfl
  generalize ht : skipState (accSites (bumpState 4449 (bumpState 4448 (bumpState 4447 s))).regs)
    (bumpState 769 (bumpState 4449 (bumpState 4448 (bumpState 4447 s)))) = t
  have hrt : t.regs = s.regs := by rw [← ht, skipState_regs]; rfl
  by_cases hn : Rn.toNat = 31
  · simp only [hn, beq_self_eq_true, ↓reduceIte, baseProg, bind_assoc]
    refine spCheckProg_run _ _ t (by rw [hrt]; exact hm.el0)
      (by rw [hrt]; exact hm.noAArch32Above) (by rw [hrt]; exact hm.aa64el0) ?_
    have hr : (spCheckState t).regs = s.regs := by
      simp [spCheckState, skipState_regs, bump_regs, hrt]
    rw [run_peek]
    refine (bind_okS (sp_read_el0 _ (by rw [hr]; exact hm.el0))).trans ?_
    have hc : ReadyBtiStep.ExecutionConfig (spCheckState t).regs := by
      rw [hr]
      exact ⟨hm.el0, hm.nRW, hm.aa64el0, hm.noAArch32Above, hm.implementationParameters⟩
    generalize spCheckState t = u at hc ⊢
    pairna_load_tail hc, hacc, u, hd
  · have hb : (Rn.toNat == 31) = false := by simp [hn]
    simp only [hb, ↓reduceIte, baseProg, hn, Bool.false_eq_true, bind_assoc]
    rw [run_peek]
    refine (bind_okS (x_read64_total_spec Rn.toNat t Rn.isLt)).trans ?_
    have hc : ReadyBtiStep.ExecutionConfig t.regs := by
      rw [hrt]
      exact ⟨hm.el0, hm.nRW, hm.aa64el0, hm.noAArch32Above, hm.implementationParameters⟩
    try simp only [rd64, hn, ↓reduceIte]
    pairna_load_tail hc, hacc, t, hd

set_option hygiene false in
local macro "pairna_store_mem" : tactic => `(tactic| (
  simp only [pbytes, bind_assoc, Bool.not_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine call_bind _ _ _ _ _ rfl (fun v1 s1 hres => ?_)
  refine call_bind _ _ _ _ _ rfl (fun v2 s2 hres2 => ?_)
  exact speTail_run _))

theorem pairStoreNA_run (dsz : Nat) (hd : dsz = 32 ∨ dsz = 64) (Rn Rt Rt2 : BitVec 5)
    (offset : BitVec 64) (rtU tc : Bool) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_pair_general_no_alloc dsz .MemOp_STORE Rn.toNat true offset false
      rtU Rt.toNat Rt2.toNat tc false s =
      (pairStoreNAProg dsz Rn Rt Rt2 offset rtU tc).run s := by
  unfold execute_aarch64_instrs_memory_pair_general_no_alloc
  simp only [pairStoreNAProg, run_bump, accGPRProg_run]
  refine (bind_dead _ _ s (bumpState 4447 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4448 (bumpState 4447 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4449 (bumpState 4448 (bumpState 4447 s)))
    default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have hp : (s.regs.PSTATE.EL != EL0) = false := by simp [hm.el0, EL0]
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE)
    (s' := bumpState 4449 (bumpState 4448 (bumpState 4447 s))) rfl).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_STORE true (s.regs.PSTATE.EL != EL0) tc
    (bumpState 4449 (bumpState 4448 (bumpState 4447 s))) hm.el0 hm.noAArch32Above hm.aa64el0
    hm.securityEncoding hm.nRW)).trans ?_
  rw [hp]
  generalize hacc0 : accGPR0 MemOp.MemOp_STORE true false tc
    (adDraw (bumpState 4449 (bumpState 4448 (bumpState 4447 s))))
    (bumpState 4449 (bumpState 4448 (bumpState 4447 s))).regs = acc
  generalize ht : skipState (accSites (bumpState 4449 (bumpState 4448 (bumpState 4447 s))).regs)
    (bumpState 769 (bumpState 4449 (bumpState 4448 (bumpState 4447 s)))) = t
  have hrt : t.regs = s.regs := by rw [← ht, skipState_regs]; rfl
  by_cases hn : Rn.toNat = 31
  · simp only [hn, beq_self_eq_true, ↓reduceIte, baseProg, bind_assoc]
    refine spCheckProg_run _ _ t (by rw [hrt]; exact hm.el0)
      (by rw [hrt]; exact hm.noAArch32Above) (by rw [hrt]; exact hm.aa64el0) ?_
    have hr : (spCheckState t).regs = s.regs := by
      simp [spCheckState, skipState_regs, bump_regs, hrt]
    rw [run_peek]
    refine (bind_okS (sp_read_el0 _ (by rw [hr]; exact hm.el0))).trans ?_
    refine pairData_run _ hd _ _ _ _ _ _ _ (fun d1 d2 u hu => ?_)
    pairna_store_mem
  · have hb : (Rn.toNat == 31) = false := by simp [hn]
    simp only [hb, ↓reduceIte, baseProg, hn, Bool.false_eq_true, bind_assoc]
    rw [run_peek]
    refine (bind_okS (x_read64_total_spec Rn.toNat t Rn.isLt)).trans ?_
    try simp only [rd64, hn, ↓reduceIte]
    refine pairData_run _ hd _ _ _ _ _ _ _ (fun d1 d2 u hu => ?_)
    pairna_store_mem

theorem pairDecodeNA_run (b ovLDP : Bool) (msg3 msg4 : String) (dsOk : Bool) (hds : dsOk = true)
    (m : Bool → SailM Unit) (k : Bool → Prog) (t : State) (hb : featureAt t.regs .FEAT_BTI = b)
    (nrw : t.regs.PSTATE.nRW = 0#1) (aa64 : featureAt t.regs .FEAT_AA64EL0 = true)
    (hmk : ∀ rtU (u : State), u.regs = t.regs → m rtU u = (k rtU).run u) :
    pairDecodeNA ovLDP msg3 msg4 dsOk m t = (ldpOverlap b ovLDP k).run t :=
  ldpBlock_run b ovLDP msg3 msg4 dsOk hds m k t hb nrw aa64 hmk

theorem natCast_bne31 (n : Nat) : ((n : Int) != 31) = (n != 31) := by
  rw [Bool.eq_iff_iff]; simp only [bne_iff_ne]; omega

theorem natCast_beq (a b : Nat) : ((a : Int) == (b : Int)) = (a == b) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega

end IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairKit
