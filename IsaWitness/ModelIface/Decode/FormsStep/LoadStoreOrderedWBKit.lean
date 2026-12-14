/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.LoadStoreFrames
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.WbDecode.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Ordered
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.PairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.LdstKit IsaWitness.Std.Forms.AddSubShift
open IsaWitness.Std.Mem (accLDAcqPCProg accAcqRelProg accGPRProg accSites accGPR0 adDraw
  accAcqRel0 accLDAcqPC0)
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
open IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts
open IsaWitness.ModelIface.ModelFacts.Add.LoadStoreFrames.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Ordered.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.PairFrames.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedWBKit

variable
  [IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.LoadStoreFrames.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Ordered.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.PairFrames.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

/-! ## Ordered / RCpc Writeback (`LDAPR_WB`, `STLR_WB`) -/

private theorem setSP_run (v : BitVec 64) (m : SailM Unit) (k : Prog) (s : State)
    (hel : s.regs.PSTATE.EL = 0#2) (hk : ∀ t, m t = k.run t) :
    ((SP_set v >>= fun _ => m) : SailM Unit) s = (setSP v k).run s := by
  refine (bind_okS (sp_set_el0 v s hel)).trans ?_
  unfold setSP; rw [run_setRegs]; exact hk _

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

private theorem wbst_pair (t : State) : ∃ v : Int,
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

theorem wbDecodeST_run (b overlap : Bool) (msg : String) (m : Bool → SailM Unit) (k : Bool → Prog)
    (t : State) (hb : featureAt t.regs .FEAT_BTI = b) (nrw : t.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt t.regs .FEAT_AA64EL0 = true)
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
  · simp only [h, rankST, beq_self_eq_true, ↓reduceIte, ArmFull.assert, PreSail.assert, pure_bind,
      bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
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

private theorem setX_run (Rn : BitVec 5) (hn : Rn.toNat ≠ 31) (v : BitVec 64) (m : SailM Unit)
    (k : Prog) (s : State) (hk : ∀ t, m t = k.run t) :
    ((X_set (Rn.toNat : Int) 64 v >>= fun _ => m) : SailM Unit) s =
      (setX Rn v k).run s := by
  refine (bind_okS (x_write64_total_spec Rn.toNat v s Rn.isLt)).trans ?_
  simp only [setX, run_setRegs, writeX64, hn, ↓reduceIte, Sail.BitVec.castWidth_eq]
  exact hk _

def dbytes (dsz : Nat) : Nat := Sail.Int.toNatChecked (Int.ediv dsz 8)

def rcpcWbTail (Rn : BitVec 5) (wb wbU : Bool) (newAddr : BitVec 64) : Prog :=
  let spe := speExtendedTail 1#1 0#1 0#1 true
  if wb then
    if wbU then .choose 6 (.bits (Sail.Int.toNatChecked ((64 : Nat) : Int))) fun v =>
      setBase Rn (Sail.BitVec.castWidth v) spe
    else setBase Rn newAddr spe
  else spe

def rcpcLoadWBProg (dsz regsize offset : Nat) (Rn Rt : BitVec 5) (wb wbU : Bool) : Prog :=
  .bump 4397 <|
  accLDAcqPCProg true fun acc =>
  baseProg Rn fun addr =>
  .call (fun _ => .mem (.read addr (dbytes dsz) acc)) fun d =>
    setX Rt (loadVal dsz regsize false (Sail.BitVec.castWidth d))
      (rcpcWbTail Rn wb wbU (BitVec.addInt addr offset))

def orderedStoreWBProg (dsz : Nat) (offset : Int) (Rn Rt : BitVec 5) (rtU : Bool) : Prog :=
  .bump 4430 <| .bump 4431 <| .bump 4432 <|
  accAcqRelProg .MemOp_STORE true fun acc =>
  baseProg Rn fun base =>
  let addr := BitVec.addInt base offset
  (if rtU then .choose 6 (.bits (Sail.Int.toNatChecked (dsz : Int))) fun v =>
      .call (fun _ => .mem (.write addr (dbytes dsz) acc
        (Sail.BitVec.castWidth (Sail.BitVec.castWidth v : BitVec dsz)))) fun _ =>
        setBase Rn addr (speExtendedTail 1#1 0#1 0#1 false)
   else .peek (storeData dsz Rt) fun d =>
      .call (fun _ => .mem (.write addr (dbytes dsz) acc (Sail.BitVec.castWidth d))) fun _ =>
        setBase Rn addr (speExtendedTail 1#1 0#1 0#1 false))

private theorem rcpcWbTail_run (Rn : BitVec 5) (wb wbU : Bool) (newAddr : BitVec 64) (s : State)
    (hel : s.regs.PSTATE.EL = 0#2) :
    ((if wb = true then
        (if wbU = true then __UNKNOWN_bits 64 else pure newAddr) >>= fun addr =>
          (if (Rn.toNat == 31) = true then SP_set addr else X_set (Rn.toNat : Int) 64 addr) >>=
            fun _ =>
              readReg Register.SPESampleInFlight >>= fun w =>
                if w = true then SPESampleExtendedLoadStore 1#1 0#1 0#1 true else pure ()
      else
        (readReg Register.SPESampleInFlight >>= fun w =>
          if w = true then SPESampleExtendedLoadStore 1#1 0#1 0#1 true else pure ()))
        : SailM Unit) s =
      (rcpcWbTail Rn wb wbU newAddr).run s := by
  unfold rcpcWbTail
  cases wb
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact speExtendedTail_run 1#1 0#1 0#1 true s
  · simp only [↓reduceIte]
    cases wbU
    · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      unfold setBase
      by_cases hn : Rn.toNat = 31
      · simp only [hn, beq_self_eq_true, ↓reduceIte]
        exact setSP_run newAddr _ _ s hel fun u => speExtendedTail_run 1#1 0#1 0#1 true u
      · have hnb : (Rn.toNat == 31) = false := beq_false_of_ne hn
        simp only [hn, hnb, Bool.false_eq_true, ↓reduceIte]
        exact setX_run Rn hn newAddr _ _ s fun u => speExtendedTail_run 1#1 0#1 0#1 true u
    · simp only [↓reduceIte, bind_assoc]
      refine unknown_run _ _ _ s fun v => ?_
      unfold setBase
      by_cases hn : Rn.toNat = 31
      · simp only [hn, beq_self_eq_true, ↓reduceIte]
        exact setSP_run (Sail.BitVec.castWidth v) _ _ (bumpState 6 s) hel fun u =>
          speExtendedTail_run 1#1 0#1 0#1 true u
      · have hnb : (Rn.toNat == 31) = false := beq_false_of_ne hn
        simp only [hn, hnb, Bool.false_eq_true, ↓reduceIte]
        exact setX_run Rn hn (Sail.BitVec.castWidth v) _ _ (bumpState 6 s) fun u =>
          speExtendedTail_run 1#1 0#1 0#1 true u

theorem rcpcLoadWB_run (dsz regsize offset : Nat)
    (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64)
    (hr : regsize = 32 ∨ regsize = 64) (hfit : dsz ≤ regsize)
    (Rn Rt : BitVec 5) (wb wbU : Bool) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_ordered_rcpc dsz Rn.toNat offset regsize Rt.toNat
      true wbU wb s = (rcpcLoadWBProg dsz regsize offset Rn Rt wb wbU).run s := by
  unfold execute_aarch64_instrs_memory_ordered_rcpc rcpcLoadWBProg
  simp only [run_bump, accLDAcqPCProg, accDescProg_run]
  refine (bind_dead _ _ s (bumpState 4397 s) default ⟨_, rfl⟩ (fun _ _ => rfl)).trans ?_
  have hm1 : MemReady (bumpState 4397 s) := memReady_regs (s := s) rfl hm
  refine (bind_okS (createAccDescLDAcqPC_run true (bumpState 4397 s)
    hm1.el0 hm1.noAArch32Above hm1.aa64el0 hm1.securityEncoding hm1.nRW)).trans ?_
  have hmt : MemReady (skipState (accSites (bumpState 4397 s).regs)
      (bumpState 769 (bumpState 4397 s))) :=
    memReady_regs (by simp [skipState_regs, bump_regs]) hm1
  refine baseProg_run Rn _ _ _ hmt fun addr t' hreg => ?_
  have hel0 : t'.regs.PSTATE.EL = 0#2 := by rw [hreg]; exact hmt.el0
  have hRt := Rt.isLt
  rcases hd with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> (try omega) <;> (
    simp only [bind_assoc, bind_map_left, run_call, Call.run, Mem.Call.run]
    show EStateM.bind _ _ _ = _
    simp only [EStateM.bind, dbytes]
    split
    · rename_i v s' hres
      have hel0' : s'.regs.PSTATE.EL = 0#2 := read_ok_el0 hres hel0
      simp (config := { decide := true }) only [hres, setX, run_setRegs, loadVal, ↓reduceIte,
        Bool.false_eq_true, reduceCtorEq]
      refine (bind_okS (s' := s') (a := ()) ?_).trans ?_
      · simp (config := { decide := true }) [ArmFull.assert, PreSail.assert, pure, EStateM.pure]
      show EStateM.bind _ _ _ = _
      simp only [EStateM.bind]
      first
        | rw [x_write64_total_spec _ _ _ hRt]
        | rw [x_write32_total_spec _ _ _ hRt]
      simp only []
      rw [rcpcWbTail_run Rn wb wbU (BitVec.addInt addr offset) _ (by split <;> exact hel0')]
      congr 1
      split <;> rename_i hz <;>
        simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte] <;> rfl
    · rename_i e s' hres
      simp only [hres])

theorem wbDecodeLD2_run (b overlap : Bool) (msg : String)
    (m : Bool → Bool → SailM Unit) (k : Bool → Bool → Prog)
    (t : State) (hb : featureAt t.regs .FEAT_BTI = b) (nrw : t.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt t.regs .FEAT_AA64EL0 = true)
    (hmk : ∀ wb wbU (u : State), u.regs = t.regs → m wb wbU u = (k wb wbU).run u) :
    (((if overlap = true then do
          let c ← ConstrainUnpredictable .Unpredictable_WBOVERLAPLD
          ArmFull.assert ((BEq.beq c Constraint.Constraint_WBSUPPRESS) ||
            ((BEq.beq c Constraint.Constraint_UNKNOWN) ||
            ((BEq.beq c Constraint.Constraint_UNDEF) ||
              (BEq.beq c Constraint.Constraint_NOP)))) msg
          match c with
          | .Constraint_WBSUPPRESS => pure (false, false)
          | .Constraint_UNKNOWN => pure (true, true)
          | .Constraint_UNDEF => do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
          | .Constraint_NOP => do __ArmCertEndOfDecode (); EndOfInstruction (); pure (false, true)
          | _ => pure (false, true)
        else pure (false, true)) >>= fun __x => do
      __ArmCertEndOfDecode ()
      m __x.snd __x.fst) : SailM Unit) t = (wbOverlapLD b overlap k).run t := by
  unfold wbOverlapLD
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
  · simp (config := { decide := true }) only [h, rankLD, ↓reduceIte, ArmFull.assert,
      PreSail.assert, pure_bind, bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact eod_bind b _ undefProg _ hb nrw aa64 rfl
  · simp (config := { decide := true }) only [h, rankLD, ↓reduceIte, ArmFull.assert,
      PreSail.assert, pure_bind, bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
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

theorem orderedStoreWB_run (dsz regsize : Nat) (offset : Int)
    (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64)
    (Rn Rt : BitVec 5) (rtU : Bool) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_ordered dsz false .MemOp_STORE Rn.toNat offset regsize rtU
      Rt.toNat true true s = (orderedStoreWBProg dsz offset Rn Rt rtU).run s := by
  unfold execute_aarch64_instrs_memory_ordered orderedStoreWBProg
  simp only [run_bump, accAcqRelProg, accDescProg_run]
  refine (bind_dead _ _ s (bumpState 4430 s) default ⟨_, rfl⟩ (fun _ _ => rfl)).trans ?_
  refine (bind_dead _ _ (bumpState 4430 s) (bumpState 4431 (bumpState 4430 s)) default
    (by exact ⟨_, rfl⟩) (fun _ _ => rfl)).trans ?_
  refine (bind_dead _ _ (bumpState 4431 (bumpState 4430 s))
    (bumpState 4432 (bumpState 4431 (bumpState 4430 s))) default ⟨_, rfl⟩ (fun _ _ => rfl)).trans ?_
  have hm1 : MemReady (bumpState 4432 (bumpState 4431 (bumpState 4430 s))) :=
    memReady_regs (by simp [bump_regs]) hm
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine (bind_okS (createAccDescAcqRel_run .MemOp_STORE true _
    hm1.el0 hm1.noAArch32Above hm1.aa64el0 hm1.securityEncoding hm1.nRW)).trans ?_
  have hmt : MemReady
    (skipState (accSites (bumpState 4432 (bumpState 4431 (bumpState 4430 s))).regs)
      (bumpState 769 (bumpState 4432 (bumpState 4431 (bumpState 4430 s))))) :=
    memReady_regs (by simp [skipState_regs, bump_regs]) hm1
  refine baseProg_run Rn _ _ _ hmt fun base t' hreg => ?_
  have hel0 : t'.regs.PSTATE.EL = 0#2 := by rw [hreg]; exact hmt.el0
  let addr := BitVec.addInt base offset
  have hst_ld : (MemOp.MemOp_STORE == MemOp.MemOp_LOAD) = false := by decide
  have htail : ∀ (d : BitVec dsz) (t'' : State), t''.regs.PSTATE.EL = 0#2 →
      ((Mem_set addr (dbytes dsz)
          (accAcqRel0 .MemOp_STORE true
            (adDraw (bumpState 4432 (bumpState 4431 (bumpState 4430 s))))
            (bumpState 4432 (bumpState 4431 (bumpState 4430 s))).regs)
          (Sail.BitVec.castWidth d) >>= fun _ =>
        (if (Rn.toNat == 31) = true then SP_set addr else X_set (Rn.toNat : Int) 64 addr) >>=
          fun _ =>
            readReg Register.SPESampleInFlight >>= fun w__6 =>
              if w__6 = true then SPESampleExtendedLoadStore 1#1 0#1 0#1 false else pure ())
          : SailM Unit) t'' =
      (Prog.call (fun _ => .mem (.write addr (dbytes dsz)
        (accAcqRel0 .MemOp_STORE true
          (adDraw (bumpState 4432 (bumpState 4431 (bumpState 4430 s))))
          (bumpState 4432 (bumpState 4431 (bumpState 4430 s))).regs)
        (Sail.BitVec.castWidth d))) fun _ =>
        setBase Rn addr (speExtendedTail 1#1 0#1 0#1 false)).run t'' := by
    intro d t'' hel
    simp only [bind_assoc, run_call, Call.run, Mem.Call.run]
    show EStateM.bind _ _ _ = _
    simp only [EStateM.bind, dbytes]
    split
    · rename_i _ s' hres
      have hel' : s'.regs.PSTATE.EL = 0#2 := memSet_ok_el0 _ _ _ _ _ _ hres hel
      simp only [hres]
      unfold setBase
      by_cases hn : Rn.toNat = 31
      · simp only [hn, beq_self_eq_true, ↓reduceIte]
        exact setSP_run addr _ _ s' hel' fun u => speExtendedTail_run 1#1 0#1 0#1 false u
      · have hnb : (Rn.toNat == 31) = false := beq_false_of_ne hn
        simp only [hn, hnb, Bool.false_eq_true, ↓reduceIte]
        exact setX_run Rn hn addr _ _ s' fun u => speExtendedTail_run 1#1 0#1 0#1 false u
    · rename_i e s' hres
      simp only [hres]
  cases rtU
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
    have hRt := Rt.isLt
    rcases hd with rfl | rfl | rfl | rfl <;> (
      simp only [bind_map_left, run_peek]
      first
        | refine (bind_okS (x_read8_total_spec _ _ hRt)).trans ?_
        | refine (bind_okS (x_read16_total_spec _ _ hRt)).trans ?_
        | refine (bind_okS (x_read32_total_spec _ _ hRt)).trans ?_
        | refine (bind_okS (x_read64_total_spec _ _ hRt)).trans ?_
      simpa (config := { decide := true }) only [storeData, ↓reduceIte, Sail.BitVec.castWidth_eq,
        AArch64_SetLSInstructionSyndrome, dbytes, addr, hst_ld] using
          htail (storeData _ Rt t'.regs) t' hel0)
  · rcases hd with rfl | rfl | rfl | rfl <;> (
      simp only [↓reduceIte, bind_assoc, bind_map_left]
      refine unknown_run _ _ _ t' fun v => ?_
      simpa only [AArch64_SetLSInstructionSyndrome, dbytes, addr, hst_ld,
        Sail.BitVec.castWidth_eq] using htail (Sail.BitVec.castWidth v) (bumpState 6 t') hel0)

/-! ## Pointer-authenticated load (`LDRA`: LDRAA / LDRAB) -/

def ldraAuth (keyA : Bool) (a : BitVec 64) : Call (BitVec 64) :=
  .pac (.auth (if keyA then .da else .db) a 0#64 true)

def ldraBase (Rn : BitVec 5) (k : BitVec 64 → Prog) : Prog :=
  if Rn.toNat = 31 then .peek (fun r => r.SP_EL0) k else .peek (rd64 Rn) k

def spCheckIf (Rn : BitVec 5) (k : Prog) : Prog :=
  if Rn.toNat = 31 then spCheckProg k else k

def ldraTail (Rn Rt : BitVec 5) (offset : BitVec 64) (keyA wb wbU : Bool)
    (acc : AccessDescriptor) : Prog :=
  ldraBase Rn fun b =>
  .call (fun _ => ldraAuth keyA b) fun a =>
  spCheckIf Rn <|
  .call (fun _ => .mem (.read (a + offset) 8 acc)) fun d =>
  setX Rt d (wbTail Rn wb wbU (a + offset))

def ldraOverlap (overlap wb0 : Bool) (k : Bool → Bool → Prog) : Prog :=
  if overlap then
    .choose 1208 (.range 0 3) fun v =>
      match Sail.Int.toNatChecked v with
      | 0 => nopProg
      | 1 => undefProg
      | 2 => k true true
      | _ => k false false
  else k wb0 false

def ldraProg (Rn Rt : BitVec 5) (offset : BitVec 64) (keyA wb0 tc : Bool) : Prog :=
  .bump 4580 <|
  accGPRProg .MemOp_LOAD false false tc fun acc =>
  ldraOverlap (wb0 && Rn.toNat == Rt.toNat && Rn.toNat != 31) wb0 fun wb wbU =>
  ldraTail Rn Rt offset keyA wb wbU acc

private def ldraWb (Rn : BitVec 5) (wb wbU : Bool) (a : BitVec 64) : SailM Unit :=
  if wb = true then
    (((if wbU = true then __UNKNOWN_bits 64 else pure a) >>= fun address =>
        if (Rn.toNat == 31) = true then SP_set address else X_set (↑Rn.toNat) 64 address) >>=
      fun _ =>
        readReg Register.SPESampleInFlight >>= fun w__8 =>
          if w__8 = true then SPESampleGeneralPurposeLoadStore () else pure ())
  else
    (readReg Register.SPESampleInFlight >>= fun w__8 =>
      if w__8 = true then SPESampleGeneralPurposeLoadStore () else pure ())

private def ldraModelTail (Rn Rt : BitVec 5) (offset : BitVec 64) (wb wbU : Bool)
    (acc : AccessDescriptor) (address : BitVec 64) : SailM Unit := do
  let data ← Mem_read (address + offset) 8 acc
  X_set (↑Rt.toNat) 64 data
  ldraWb Rn wb wbU (address + offset)

private theorem ldraWb_run (Rn : BitVec 5) (wb wbU : Bool) (a : BitVec 64) (S : State)
    (el0 : S.regs.PSTATE.EL = 0#2) :
    ldraWb Rn wb wbU a S = (wbTail Rn wb wbU a).run S := by
  unfold ldraWb wbTail
  cases wb
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact speTail_run S
  · simp only [↓reduceIte]
    cases wbU
    · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      unfold setBase
      by_cases hn : Rn.toNat = 31
      · simp only [hn, beq_self_eq_true, ↓reduceIte]
        exact setSP_run a _ _ S el0 fun u => speTail_run u
      · have hnb : (Rn.toNat == 31) = false := beq_false_of_ne hn
        simp only [hn, hnb, Bool.false_eq_true, ↓reduceIte]
        exact setX_run Rn hn a _ _ S fun u => speTail_run u
    · simp only [↓reduceIte, bind_assoc]
      refine unknown_run _ _ _ S fun v => ?_
      unfold setBase
      by_cases hn : Rn.toNat = 31
      · simp only [hn, beq_self_eq_true, ↓reduceIte]
        exact setSP_run (Sail.BitVec.castWidth v) _ _ (bumpState 6 S) el0 fun u => speTail_run u
      · have hnb : (Rn.toNat == 31) = false := beq_false_of_ne hn
        simp only [hn, hnb, Bool.false_eq_true, ↓reduceIte]
        exact setX_run Rn hn (Sail.BitVec.castWidth v) _ _ (bumpState 6 S) fun u => speTail_run u

private theorem ldraRead_run (Rn Rt : BitVec 5) (offset : BitVec 64) (wb wbU : Bool)
    (acc : AccessDescriptor) (a : BitVec 64) (S : State) (el0 : S.regs.PSTATE.EL = 0#2) :
    ldraModelTail Rn Rt offset wb wbU acc a S =
      (Prog.call (fun _ => .mem (.read (a + offset) 8 acc)) fun d =>
        setX Rt d (wbTail Rn wb wbU (a + offset))).run S := by
  unfold ldraModelTail
  simp only [bind_assoc, run_call, Call.run, Mem.Call.run]
  show EStateM.bind _ _ _ = _
  simp only [EStateM.bind]
  split
  · rename_i v s' hres
    have hel0' : s'.regs.PSTATE.EL = 0#2 := read_ok_el0 hres el0
    simp only [hres, setX, run_setRegs]
    show EStateM.bind _ _ _ = _
    simp only [EStateM.bind, x_write64_total_spec _ _ _ Rt.isLt]
    rw [ldraWb_run Rn wb wbU (a + offset) _ (by split <;> exact hel0')]
    congr 1
    split <;> rename_i hz <;>
      simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte] <;> rfl
  · rename_i e s' hres
    simp only [hres]

private theorem spReady_of_readCfg {s t : State} (h : UserView.readCfg t = UserView.readCfg s)
    (el0 : s.regs.PSTATE.EL = 0#2) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    t.regs.PSTATE.EL = 0#2 ∧ noAArch32Above t.regs ∧ featureAt t.regs .FEAT_AA64EL0 = true := by
  have hel : t.regs.PSTATE.EL = s.regs.PSTATE.EL := congrArg (fun c => c.1) h
  have hf : t.regs.FeatureImpl = s.regs.FeatureImpl := congrArg (fun c => c.2.2.2.1) h
  refine ⟨by rw [hel]; exact el0, ?_, ?_⟩
  · unfold noAArch32Above at h32 ⊢
    simpa only [featureAt, hf] using h32
  · simpa [featureAt, hf] using h64

private theorem ldraTail_run (Rn Rt : BitVec 5) (offset : BitVec 64) (keyA wb wbU : Bool)
    (acc : AccessDescriptor) (u : State) (el0 : u.regs.PSTATE.EL = 0#2)
    (h32 : noAArch32Above u.regs) (h64 : featureAt u.regs .FEAT_AA64EL0 = true) :
    (((if (Rn.toNat == 31) = true then SP_read () else X_read (↑Rn.toNat) 64) >>= fun address =>
      (if keyA = true then (X_read 31 64 >>= fun w__3 => AuthDA address w__3 true)
        else (X_read 31 64 >>= fun w__5 => AuthDB address w__5 true)) >>= fun address =>
      if (Rn.toNat == 31) = true then
        (CheckSPAlignment () >>= fun _ => ldraModelTail Rn Rt offset wb wbU acc address)
      else ldraModelTail Rn Rt offset wb wbU acc address) : SailM Unit) u =
    (ldraTail Rn Rt offset keyA wb wbU acc).run u := by
  unfold ldraTail ldraBase spCheckIf
  by_cases hn : Rn.toNat = 31
  · have hb : (Rn.toNat == 31) = true := by simp [hn]
    simp only [hb, hn, ↓reduceIte, run_peek, bind_assoc]
    refine (bind_okS (sp_read_el0 u el0)).trans ?_
    cases keyA <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, ldraAuth, run_call, Call.run, PacOp.run,
        beq_self_eq_true, bind_assoc]
      refine (bind_okS (x_read64_total_spec 31 u (by decide))).trans ?_
      simp (config := { decide := true }) only [↓reduceIte]
      show EStateM.bind _ _ _ = _
      simp only [EStateM.bind]
      split
      · rename_i v u' hres
        have hcfg : UserView.readCfg u' = UserView.readCfg u := by
          first
            | exact authDA_ok_readCfg _ _ _ _ _ _ hres
            | exact authDB_ok_readCfg _ _ _ _ _ _ hres
        obtain ⟨el0', h32', h64'⟩ := spReady_of_readCfg hcfg el0 h32 h64
        simp only [hres]
        refine spCheckProg_run _ _ u' el0' h32' h64' ?_
        have hr : (spCheckState u').regs = u'.regs := by
          simp [spCheckState, skipState_regs, bump_regs]
        exact ldraRead_run Rn Rt offset wb wbU acc v _ (hr ▸ el0')
      · rename_i e u' hres
        simp only [hres]
  · have hb : (Rn.toNat == 31) = false := by simp [hn]
    simp only [hb, hn, Bool.false_eq_true, ↓reduceIte, run_peek, bind_assoc]
    refine (bind_okS (x_read64_total_spec Rn.toNat u Rn.isLt)).trans ?_
    simp only [rd64, hn, ↓reduceIte]
    cases keyA <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, ldraAuth, run_call, Call.run, PacOp.run,
        bind_assoc]
      refine (bind_okS (x_read64_total_spec 31 u (by decide))).trans ?_
      simp (config := { decide := true }) only [↓reduceIte]
      show EStateM.bind _ _ _ = _
      simp only [EStateM.bind]
      split
      · rename_i v u' hres
        have hcfg : UserView.readCfg u' = UserView.readCfg u := by
          first
            | exact authDA_ok_readCfg _ _ _ _ _ _ hres
            | exact authDB_ok_readCfg _ _ _ _ _ _ hres
        obtain ⟨el0', -, -⟩ := spReady_of_readCfg hcfg el0 h32 h64
        simp only [hres]
        rw [ldraRead_run Rn Rt offset wb wbU acc v u' el0', run_call]
        rfl
      · rename_i e u' hres
        simp only [hres]

set_option maxHeartbeats 1000000 in
theorem ldra_run (Rn Rt : BitVec 5) (offset : BitVec 64) (keyA wb0 tc : Bool)
    (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_pac .MemOp_LOAD Rn.toNat false
      offset Rt.toNat tc keyA wb0 s = (ldraProg Rn Rt offset keyA wb0 tc).run s := by
  unfold execute_aarch64_instrs_memory_single_general_immediate_signed_pac
  simp only [ldraProg, run_bump, accGPRProg_run]
  refine (bind_dead _ _ s (bumpState 4580 s) default ⟨_, rfl⟩ (fun _ _ => rfl)).trans ?_
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE)
    (s' := bumpState 4580 s) rfl).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_LOAD false (s.regs.PSTATE.EL != EL0) tc
    (bumpState 4580 s) hm.el0 hm.noAArch32Above hm.aa64el0 hm.securityEncoding hm.nRW)).trans ?_
  have hp : (s.regs.PSTATE.EL != EL0) = false := by simp [hm.el0, EL0]
  rw [hp]
  generalize accGPR0 MemOp.MemOp_LOAD false false tc (adDraw (bumpState 4580 s))
    (bumpState 4580 s).regs = acc
  generalize ht :
    skipState (accSites (bumpState 4580 s).regs) (bumpState 769 (bumpState 4580 s)) = t
  have hrt : t.regs = s.regs := by rw [← ht, skipState_regs]; rfl
  have el0 : t.regs.PSTATE.EL = 0#2 := hrt ▸ hm.el0
  have h32 : noAArch32Above t.regs := hrt ▸ hm.noAArch32Above
  have h64 : featureAt t.regs .FEAT_AA64EL0 = true := hrt ▸ hm.aa64el0
  unfold ldraOverlap
  by_cases hov : (wb0 && Rn.toNat == Rt.toNat && Rn.toNat != 31) = true
  · have hw : wb0 = true := by simp only [Bool.and_eq_true] at hov; exact hov.1.1
    obtain ⟨v, hc, hg⟩ := wbld_pair t
    simp only [hov, ↓reduceIte, hg]
    rw [bind_assoc]
    refine (bind_okS hc).trans ?_
    rw [bind_assoc]
    generalize Sail.Int.toNatChecked v = r
    rcases r with _ | _ | _ | r
    · simp (config := { decide := true }) [rankLD, ArmFull.assert, PreSail.assert, EndOfInstruction,
        nopProg, sailThrow, PreSail.sailThrow, bind, EStateM.bind, pure, EStateM.pure, throw,
        throwThe, MonadExceptOf.throw, EStateM.throw]; rfl
    · simp (config := { decide := true }) [rankLD, ArmFull.assert, PreSail.assert, undefProg,
        sailThrow, PreSail.sailThrow, bind, EStateM.bind, pure, EStateM.pure, throw, throwThe,
        MonadExceptOf.throw, EStateM.throw]; rfl
    · refine (bind_okS (a := ()) (s' := bumpState 1208 t) ?_).trans ?_
      · simp (config := { decide := true }) [rankLD, ArmFull.assert, PreSail.assert, pure,
          EStateM.pure]
      refine (bind_okS (a := ((true, true) : Bool × Bool)) (s' := bumpState 1208 t) ?_).trans ?_
      · simp (config := { decide := true }) [rankLD, hw, pure, EStateM.pure]
      show _ = (ldraTail Rn Rt offset keyA true true acc).run (bumpState 1208 t)
      exact ldraTail_run Rn Rt offset keyA true true acc (bumpState 1208 t) el0 h32 h64
    · have h0 : (r + 1 + 1 + 1 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      have h1 : (r + 1 + 1 + 1 == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
      have h2 : (r + 1 + 1 + 1 == 2) = false := beq_eq_false_iff_ne.mpr (by omega)
      refine (bind_okS (a := ()) (s' := bumpState 1208 t) ?_).trans ?_
      · simp (config := { decide := true }) [rankLD, h0, h1, h2, ArmFull.assert, PreSail.assert,
          pure, EStateM.pure]
      refine (bind_okS (a := ((false, false) : Bool × Bool)) (s' := bumpState 1208 t) ?_).trans ?_
      · simp (config := { decide := true }) [rankLD, h0, h1, h2, pure, EStateM.pure]
      show _ = (ldraTail Rn Rt offset keyA false false acc).run (bumpState 1208 t)
      exact ldraTail_run Rn Rt offset keyA false false acc (bumpState 1208 t) el0 h32 h64
  · simp only [hov, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact ldraTail_run Rn Rt offset keyA wb0 false acc t el0 h32 h64

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedWBKit
