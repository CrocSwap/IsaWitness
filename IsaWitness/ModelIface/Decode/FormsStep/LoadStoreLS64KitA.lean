/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairKit
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.LS64Frame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.LS64V0.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Branch.GcsPlan.Hcrx
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Ordered
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.RangeTransfer
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.ModelGenRun.Part0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.ModelGenRun.Part1
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.LdstKit IsaWitness.Std.EodCases
open IsaWitness.Std.SimdAccess (el2At el2Sites hostAt hostSites hcrTge el3TrapUndefined)
open IsaWitness.Std.Forms.AddSubShift (rd64 writeX64)
open IsaWitness.Std.Forms.Branch (hcrxAvailable)
open IsaWitness.Std.LdstKit.BigEnd (bigEndProg bigEndState bigEnd0)
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
open IsaWitness.ModelIface.ModelFacts.Add.LS64Frame.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Branch.GcsPlan.Hcrx.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Ordered.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1
open IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts
open IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts
open IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1
open IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLS64KitA

variable
  [IsaWitness.ModelIface.ModelFacts.Add.LS64Frame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Branch.GcsPlan.Hcrx.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Ordered.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]

theorem undef_pure {α : Type} (u : Undef α) (h : u.Safe) : u.Pure := by
  intro l s
  cases u with
  | model g => exact h l s
  | range lo hi =>
    have h' : lo ≤ hi := h
    simp only [Undef.run, PreSail.undefined_range_at, h', ↓reduceIte, PreSail.chooseAt,
      bind, EStateM.bind, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get]
    exact ⟨_, rfl⟩
  | bits n => exact ⟨_, rfl⟩
  | bool => exact ⟨_, rfl⟩
  | int => exact ⟨_, rfl⟩
  | nat => exact ⟨_, rfl⟩
  | real => exact ⟨_, rfl⟩

theorem setX_spe_run (Rn : BitVec 5) (hn : Rn.toNat ≠ 31) (v : BitVec 64) (s : State) :
    (X_set (Rn.toNat : Int) 64 v >>= fun _ =>
      readReg Register.SPESampleInFlight >>= fun w =>
        if w = true then SPESampleGeneralPurposeLoadStore () else pure ()) s =
      (setX Rn v speTail).run s := by
  simp only [setX, run_setRegs]
  rw [bind_okS (x_write64_total_spec Rn.toNat v s Rn.isLt)]
  simp only [hn, ↓reduceIte]
  rw [speTail_run _]
  congr 2
  simp (config := { decide := true }) only [writeX64, hn, ↓reduceIte]

theorem mem_boundsFrom {first size : Nat} {i : Int} :
    i ∈ RangeFold.boundsFrom first size ↔ (first : Int) ≤ i ∧ i < (first : Int) + size := by
  change (if (1 : Int) > 0 then (first : Int) ≤ i ∧ i ≤ (first : Int) + size - 1 else _) ∧
    (i - (first : Int)) % 1 = 0 ↔ _
  simp only [show (1 : Int) > 0 by decide, ↓reduceIte, Int.emod_one, and_true]
  omega

/-! ## LS64/Defs.lean -/

/-- The `EnALS` bits, as "accesses trap". -/
def enALS1 (r : Regs) : Bool := _get_SCTLR_EL1_Type_EnALS (Register.SCTLR_EL1.get r) == 0#1
def enALS2 (r : Regs) : Bool := _get_SCTLR_EL2_Type_EnALS (Register.SCTLR_EL2.get r) == 0#1
def enALSx (r : Regs) : Bool := _get_HCRX_EL2_Type_EnALS (Register.HCRX_EL2.get r) == 0#1

/-- The first decision: the `SCTLR` trap of the EL0 regime. -/
def ls64Trap1 (r : Regs) : Bool := if hostAt r then enALS2 r else enALS1 r
/-- Whether the `HCRX_EL2` check applies: no `SCTLR` trap, EL2 enabled, not in host. -/
def ls64Hcrx (r : Regs) : Bool := !ls64Trap1 r && el2At r && !hostAt r
def ls64Trap (r : Regs) : Bool := if ls64Hcrx r then !hcrxAvailable r || enALSx r else ls64Trap1 r
def ls64El (r : Regs) : BitVec 2 :=
  if ls64Hcrx r then EL2 else if hostAt r then EL2 else if el2At r && hcrTge r then EL2 else EL1

def ls64Sites (r : Regs) : List Nat :=
  2405 :: hostSites r ++ (if hostAt r then [] else el2Sites r) ++
    (if ls64Trap1 r then [] else el2Sites r ++ (if el2At r then hostSites r else [])) ++
    (if ls64Hcrx r then (if hcrxAvailable r then el2Sites r else []) else [])

def ls64Iss : BitVec 25 := Sail.BitVec.zeroExtend 0b10#2 25

/-- The LS64 trap record: `ExceptionSyndrome Exception_LDST64BTrap` with the syndrome `ls64Iss`. -/
def ls64Rec (r : ExceptionRecord) : ExceptionRecord :=
  { { r with exceptype := .Exception_LDST64BTrap, syndrome := 0#25 } with syndrome := ls64Iss }

/-- `LDST64BTrap el`: the syndrome draws (721, 137, 6), then `AArch64_TakeException` from `PC`. -/
def ls64TrapProg (el : BitVec 2) : Prog :=
  .choose 721 (.model .«ExceptionRecord») fun seed =>
  .choose 137 (.model .«PASpace») fun sp =>
  .choose 6 (.bits 56) fun pa =>
  .call (fun s => .exc (.takeException el (ls64Rec (SimdAccess.smTrapRecord seed sp pa)) s.regs._PC
      0))
    (fun _ => .done)

/-- `CreateAccDescLS64`: `NewAccDesc AccessType_GPR` with `pan` and `ls64`, its level the current
    one. -/
def accLS64 (memop : MemOp) (tagchecked : Bool) (D : AccessDescriptor) (el : BitVec 2) (ss :
    SecurityState)
    (mp : MPAMinfo) (tr : Bool) : AccessDescriptor :=
  { Mem.accGPR memop false tagchecked D el ss mp tr with ls64 := true }

/-- The EL0 LS64 descriptor from the draw `D`. -/
def accLS640 (memop : MemOp) (tagchecked : Bool) (D : AccessDescriptor) (r : Regs) :
    AccessDescriptor :=
  { Mem.accGPR0 memop false false tagchecked D r with ls64 := true }

/-- `CreateAccDescLS64` at EL0 as a program. -/
def accLS64Prog (memop : MemOp) (tagchecked : Bool) (k : AccessDescriptor → Prog) : Prog :=
  .choose 769 (.model .AccessDescriptor) fun D =>
    .skip Mem.accSites (.peek (accLS640 memop tagchecked D) k)

/-- One LD64B iteration, as the model writes it: doubleword `i` of the data, byte-reversed when
    big-endian, to
`X[t + i]`. -/
noncomputable def ld64Step (data : BitVec 512) (acctype : AccessType) (t : Nat) (i : Int) (_ :
    BitVec 64) :
    SailM (BitVec 64) := do
  let value : BitVec 64 := Sail.BitVec.castWidth (Sail.BitVec.extractLsb data
    (Sail.Int.toNatChecked ((63 +i (64 *i i)))) (Sail.Int.toNatChecked ((64 *i i))))
  let w ← BigEndian acctype
  let value : BitVec 64 := if w then reverse_endianness value else value
  X_set (t +i i) 64 value
  pure value

/-- The doubleword LD64B writes to `X[t + i]`. -/
def ld64Val (data : BitVec 512) (i : Nat) (be : Bool) : BitVec 64 :=
  let value : BitVec 64 := Sail.BitVec.castWidth (Sail.BitVec.extractLsb data
    (Sail.Int.toNatChecked ((63 +i (64 *i (i : Int))))) (Sail.Int.toNatChecked ((64 *i (i : Int)))))
  if be then reverse_endianness value else value

def ld64Lower (data : BitVec 512) (Rt : BitVec 5) (i : Nat) (_ : Unit) (k : Unit → Prog) : Prog :=
  bigEndProg fun be => setX (Rt + BitVec.ofNat 5 i) (ld64Val data i be) (k ())

/-- `CheckLDST64BEnabled` then `k`: the sites, then the trap or `k`. -/
def ls64Check (k : Prog) : Prog :=
  .skip ls64Sites <| .peek (fun r => (ls64Trap r, ls64El r)) fun p => if p.1 then ls64TrapProg p.2
      else k

/-- LD64B: the enable check, the two overwritten draws (4365, 4366), the LS64 descriptor, the base,
    the 64-byte
load, the eight register writes, the SPE tail. -/
def ld64Prog (Rn Rt : BitVec 5) (tc : Bool) : Prog :=
  ls64Check <| .bump 4365 <| .bump 4366 <| accLS64Prog .MemOp_LOAD tc fun acc =>
    baseProg Rn fun addr => .call (fun _ => .mem (.load64B addr acc)) fun data =>
      RangeTransfer.program 8 (ld64Lower data Rt) () fun _ => speTail

/-! ## Reads and effects -/

/-! ## LS64.lean -/

private theorem host_at (s t : State) (hm : MemReady s) (ht : t.regs = s.regs) :
    IsInHost () t = .ok (hostAt s.regs) (BtiStep.bumpsState (hostSites s.regs) t) := by
  have := isInHost_run t (ht ▸ hm.el0) (ht ▸ hm.noAArch32Above) (ht ▸ hm.aa64el0)
  rwa [ht] at this

private theorem el2_at (s t : State) (hm : MemReady s) (ht : t.regs = s.regs) :
    EL2Enabled () t = .ok (el2At s.regs) (BtiStep.bumpsState (el2Sites s.regs) t) := by
  rw [el2Enabled_run, el2EnabledSites t (ht ▸ hm.noAArch32Above) (ht ▸ hm.aa64el0), ht]

private theorem hcrx_at (s t : State) (hm : MemReady s) (ht : t.regs = s.regs) :
    IsHCRXEL2Enabled () t = .ok (hcrxAvailable s.regs && el2At s.regs)
      (BtiStep.bumpsState (if hcrxAvailable s.regs then el2Sites s.regs else []) t) := by
  have := hcrxPlan t
    ⟨ht ▸ hm.el0, ht ▸ hm.nRW, ht ▸ hm.aa64el0, ht ▸ hm.noAArch32Above, ht ▸
        hm.implementationParameters⟩
  rw [this, ht]
  split <;> rfl

theorem bs_one (k : Nat) (s : State) : bumpState k s = BtiStep.bumpsState [k] s := rfl

theorem bs_bs (L1 L2 : List Nat) (s : State) :
    BtiStep.bumpsState L2 (BtiStep.bumpsState L1 s) = BtiStep.bumpsState (L1 ++ L2) s := by
  simp only [BtiStep.bumpsState, List.foldl_append]

theorem checkLS64_eq (s : State) (hm : MemReady s) :
    CheckLDST64BEnabled () s =
      if ls64Trap s.regs then LDST64BTrap (ls64El s.regs) ls64Iss (BtiStep.bumpsState (ls64Sites
          s.regs) s)
      else .ok () (BtiStep.bumpsState (ls64Sites s.regs) s) := by
  have hH : ∀ L, IsInHost () (BtiStep.bumpsState L s) =
      .ok (hostAt s.regs) (BtiStep.bumpsState (L ++ hostSites s.regs) s) := fun L => by
    rw [host_at s _ hm (bumpsState_regs _ _), bs_bs]
  have hE : ∀ L, EL2Enabled () (BtiStep.bumpsState L s) =
      .ok (el2At s.regs) (BtiStep.bumpsState (L ++ el2Sites s.regs) s) := fun L => by
    rw [el2_at s _ hm (bumpsState_regs _ _), bs_bs]
  have hX : ∀ L, IsHCRXEL2Enabled () (BtiStep.bumpsState L s) =
      .ok (hcrxAvailable s.regs && el2At s.regs)
        (BtiStep.bumpsState (L ++ if hcrxAvailable s.regs then el2Sites s.regs else []) s) := fun L
            => by
    rw [hcrx_at s _ hm (bumpsState_regs _ _), bs_bs]
  have h0 : (Register.PSTATE.get s.regs).EL = EL0 := hm.el0
  unfold CheckLDST64BEnabled
  refine (bind_okS (s' := bumpState 2405 s) rfl).trans ?_
  rw [bs_one]
  simp only [ls64Trap, ls64Trap1, ls64Hcrx, ls64El, ls64Sites, enALS1, enALS2, enALSx, hcrTge]
  rcases Bool.eq_false_or_eq_true (hostAt s.regs) with hh | hh <;>
  rcases Bool.eq_false_or_eq_true (el2At s.regs) with he | he <;>
  rcases Bool.eq_false_or_eq_true (hcrxAvailable s.regs) with hx | hx <;>
  rcases Bool.eq_false_or_eq_true (_get_SCTLR_EL1_Type_EnALS (Register.SCTLR_EL1.get s.regs) == 0#1)
      with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (_get_SCTLR_EL2_Type_EnALS (Register.SCTLR_EL2.get s.regs) == 0#1)
      with h2 | h2 <;>
  rcases Bool.eq_false_or_eq_true (_get_HCRX_EL2_Type_EnALS (Register.HCRX_EL2.get s.regs) == 0#1)
      with h3 | h3 <;>
  rcases Bool.eq_false_or_eq_true (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1) with
      ht | ht <;>
  simp only [bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply, bumpsState_regs, h0,
    beq_self_eq_true, ↓reduceIte, hH, hE, hX, hh, he, hx, h1, h2, h3, ht, Bool.not_true,
        Bool.not_false,
    Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false,
        Bool.true_or,
    Bool.false_or, Bool.false_eq_true, List.append_assoc, List.cons_append, List.nil_append,
        List.append_nil] <;>
  rfl

theorem ldst64bTrap_eq (el : BitVec 2) (s : State) :
    LDST64BTrap el ls64Iss s =
      AArch64_TakeException el (ls64Rec (SimdAccess.syndrome s).1) s.regs._PC 0 (SimdAccess.syndrome
          s).2 := by
  unfold LDST64BTrap
  simp only [bind, EStateM.bind, thisInstrAddr_run, exceptionSyndrome_run]
  rfl

theorem ls64TrapProg_run (el : BitVec 2) (s : State) : (ls64TrapProg el).run s = LDST64BTrap el
    ls64Iss s := by
  rw [ldst64bTrap_eq]
  unfold ls64TrapProg SimdAccess.syndrome
  simp only [run_choose, Undef.run, ModelGen_run_ExceptionRecord, ModelGen_run_PASpace,
      ModelGen_run_AccessDescriptor]
  let s1 := bumpState 721 s
  let s2 := bumpState 137 s1
  let s3 := bumpState 6 s2
  have h1 := undef_pure (.model .«ExceptionRecord») (by
    intro l state; exact ⟨_, rfl⟩) (nextLabel 721 s) s1
  have h2 := undef_pure (.model .«PASpace») (by
    intro l state; exact ⟨_, rfl⟩) (nextLabel 137 s1) s2
  have h3 := undef_pure (.bits 56) (by trivial) (nextLabel 6 s2) s3
  obtain ⟨rec, hrec⟩ := h1
  obtain ⟨sp, hsp⟩ := h2
  obtain ⟨pa, hpa⟩ := h3
  simp only [Undef.run, ModelGen_run_ExceptionRecord, ModelGen_run_PASpace,
      ModelGen_run_AccessDescriptor] at hrec hsp hpa
  simp only [hrec, hsp, hpa, run_call, Call.run, Exc.run, s1, s2, s3, bump_regs]
  obtain ⟨e, t, ht⟩ := (ae_take el (ls64Rec (SimdAccess.smTrapRecord rec sp pa)) s.regs._PC 0).err
      s3
  simp [ht, s1, s2, s3]

theorem createAccDescLS64_eq (memop : MemOp) (tagchecked : Bool) :
    (CreateAccDescLS64 memop tagchecked : SailM AccessDescriptor) = (do
      let D ← (Undef.model .AccessDescriptor).run (← occLabel 769)
      let _ ← readReg Register.PSTATE
      let r ← readReg Register.PSTATE
      let ss ← SecurityStateAtEL r.EL
      let mp ← GenMPAMcurEL AccessType.AccessType_GPR
      let tr ← (HaveTME () >>= fun b =>
        (if b = true then (readReg Register.TSTATE >>= fun w => pure (w.depth >b 0)) else pure
            false))
      pure (accLS64 memop tagchecked D r.EL ss mp tr)) := by
  funext s
  simp only [CreateAccDescLS64, NewAccDesc, Undef.run, ModelGen_run_ExceptionRecord,
      ModelGen_run_PASpace, ModelGen_run_AccessDescriptor, accLS64, Mem.accGPR, bind_assoc,
      pure_bind]
  rfl

theorem createAccDescLS64_run (memop : MemOp) (tagchecked : Bool) (s : State) (hm : MemReady s) :
    CreateAccDescLS64 memop tagchecked s =
      .ok (accLS640 memop tagchecked (Mem.adDraw s) s.regs) (skipState (Mem.accSites s.regs)
          (bumpState 769 s)) := by
  let s1 := bumpState 769 s
  let t1 := skipState (Mem.security0Sites s.regs) s1
  let t2 := skipState (Mem.mpamGPR0Sites s.regs) t1
  have ht1 : t1.regs = s.regs := by simp [t1, s1, skipState_regs, bump_regs]
  have ht2 : t2.regs = s.regs := by simp [t2, ht1, skipState_regs]
  rw [createAccDescLS64_eq]
  refine (bind_okS (occLabel_run 769 s)).trans ?_
  refine (bind_okS (adDraw_eq s)).trans ?_
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s1) rfl).trans ?_
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s1) rfl).trans ?_
  refine (bind_okS (securityStateAtEL_run' _ hm.el0 s1 hm.noAArch32Above hm.securityEncoding)).trans
      ?_
  refine (bind_okS (genMpamCur_run s.regs t1 ht1 hm.el0 hm.noAArch32Above hm.aa64el0
    hm.securityEncoding hm.nRW)).trans ?_
  refine (bind_okS (a := Mem.tmeFlag s.regs) (s' := t2) ?_).trans ?_
  · refine (bind_okS (show HaveTME () t2 = .ok (featureAt s.regs .FEAT_TME) t2 by
      rw [HaveTME, feature_run, ht2])).trans ?_
    cases hT : featureAt s.regs .FEAT_TME
    · simp [Mem.tmeFlag, hT, pure, EStateM.pure]
    · simp [Mem.tmeFlag, hT, bind, EStateM.bind, PreSail.readReg_apply, pure, EStateM.pure, ht2]
  have h0 : s.regs.PSTATE.EL = EL0 := hm.el0
  simp only [Mem.accSites, Align.Facts.skipState_append, accLS640, accLS64, Mem.accGPR0, Mem.accEL,
      h0]
  rfl

theorem accLS64Prog_run (memop : MemOp) (tagchecked : Bool) (k : AccessDescriptor → Prog) (s :
    State) :
    (accLS64Prog memop tagchecked k).run s =
      (k (accLS640 memop tagchecked (Mem.adDraw s) s.regs)).run (skipState (Mem.accSites s.regs)
          (bumpState 769 s)) := by
  simp only [accLS64Prog, run_choose, Undef.run, ModelGen_run_ExceptionRecord, ModelGen_run_PASpace,
      ModelGen_run_AccessDescriptor, adDraw_eq, run_skip, run_peek,
    skipState_regs, bump_regs]

theorem memReady_setX (n : Nat) (v : BitVec 64) (s : State) (hm : MemReady s) :
    MemReady { s with regs := { s.regs with gpr := s.regs.gpr.setIfInBounds n v } } :=
  ⟨hm.el0, hm.nRW, hm.noAArch32Above, hm.aa64el0, hm.securityEncoding, hm.implementationParameters⟩

/-- `setX_run` with the continuation needed only on `MemReady` states. -/
theorem setXR_run (Rn : BitVec 5) (hn : Rn.toNat ≠ 31) (v : BitVec 64) (k : Prog) (m : SailM Unit)
    (s : State)
    (hm : MemReady s) (hk : ∀ t, MemReady t → m t = k.run t) :
    (X_set (Rn.toNat : Int) 64 v >>= fun _ => m) s = (setX Rn v k).run s := by
  simp only [setX, run_setRegs]
  rw [bind_okS (x_write64_total_spec Rn.toNat v s Rn.isLt)]
  simp only [hn, ↓reduceIte]
  rw [hk _ (memReady_setX _ _ _ hm)]
  congr 2
  simp (config := { decide := true }) only [Forms.AddSubShift.writeX64, hn, ↓reduceIte]

theorem ld64Step_run (data : BitVec 512) (acctype : AccessType) (hNV2 : (acctype == .AccessType_NV2)
    = false)
    (Rt : BitVec 5) (ht : Rt.toNat + 7 < 31) (i : Nat) (hi : i < 8) (a : BitVec 64)
    (m : BitVec 64 → SailM Unit) (k : Unit → Prog) (s : State) (hm : MemReady s)
    (hk : ∀ a t, MemReady t → m a t = (k ()).run t) :
    EStateM.bind (ld64Step data acctype Rt.toNat i a) m s = (ld64Lower data Rt i () k).run s := by
  have hidx : (Rt + BitVec.ofNat 5 i).toNat = Rt.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hn : (Rt + BitVec.ofNat 5 i).toNat ≠ 31 := by omega
  have hb : EStateM.bind (ld64Step data acctype Rt.toNat i a) m =
      (BigEndian acctype >>= fun w =>
        X_set (((Rt + BitVec.ofNat 5 i).toNat : Nat) : Int) 64 (ld64Val data i w) >>= fun _ =>
          m (ld64Val data i w)) := by
    rw [hidx]
    change (ld64Step data acctype Rt.toNat i a >>= m) = _
    simp only [ld64Step, ld64Val, bind_assoc, pure_bind]
    rfl
  rw [hb]
  unfold ld64Lower
  refine bigEndProg_run acctype hNV2 _ _ s hm ?_
  exact setXR_run _ hn _ _ _ _ (memReady_regs (bigEndState_regs s) hm) (fun t ht => hk _ t ht)

theorem ld64Loop_run (data : BitVec 512) (acctype : AccessType) (hNV2 : (acctype == .AccessType_NV2)
    = false)
    (Rt : BitVec 5) (ht : Rt.toNat + 7 < 31) (v0 : BitVec 64) (m : BitVec 64 → SailM Unit) (k : Unit
        → Prog)
    (s : State) (hm : MemReady s) (hk : ∀ a t, MemReady t → m a t = (k ()).run t) :
    EStateM.bind (RangeTransfer.model 8 (ld64Step data acctype Rt.toNat) v0) m s =
      (RangeTransfer.program 8 (ld64Lower data Rt) () k).run s :=
  model_run 8 _ (fun _ => ()) _ (fun _ => MemReady)
    (fun i hi a m k s hs hm' => ld64Step_run data acctype hNV2 Rt ht i hi a m k s hs hm') v0 m k s
        hm hk

/-- A state with the same `readCfg` as a `MemReady` one is `MemReady`. -/
theorem memReady_of_readCfg {s t : State} (h : UserView.readCfg t = UserView.readCfg s) (hm :
    MemReady s) :
    MemReady t := by
  have hc := execConfig_of_readCfg h
    ⟨hm.el0, hm.nRW, hm.aa64el0, hm.noAArch32Above, hm.implementationParameters⟩
  refine ⟨hc.el0, hc.aarch64, hc.noAArch32Above, hc.aa64el0, ?_, hc.implementationParameters⟩
  simp only [UserView.readCfg, Prod.mk.injEq] at h
  obtain ⟨-, -, -, hf, -, -, -, hscr, -⟩ := h
  have hfa : ∀ f, featureAt t.regs f = featureAt s.regs f := fun f => by simp only [featureAt, hf]
  have := hm.securityEncoding
  simp only [SecurityEncodingValid, effectiveSCR_EL3_NS, rmeEL3, hfa, hscr] at this ⊢
  exact this


theorem ae_ldst64bTrap (el : BitVec 2) : AlwaysErr (LDST64BTrap el ls64Iss) :=
  ⟨fun s => by rw [ldst64bTrap_eq]; exact (ae_take _ _ _ _).err _⟩

theorem ls64Check_run (m : SailM Unit) (k : Prog) (s : State) (hm : MemReady s)
    (hk : ∀ t, MemReady t → m t = k.run t) :
    (CheckLDST64BEnabled () >>= fun _ => m) s = (ls64Check k).run s := by
  have hm' : MemReady (BtiStep.bumpsState (ls64Sites s.regs) s) := memReady_regs (bumpsState_regs _
      _) hm
  simp only [ls64Check, run_skip, run_peek]
  rw [show skipState (ls64Sites s.regs) s = BtiStep.bumpsState (ls64Sites s.regs) s from rfl,
    bumpsState_regs]
  show EStateM.bind (CheckLDST64BEnabled ()) (fun _ => m) s = _
  rw [EStateM.bind, checkLS64_eq s hm]
  cases ht : ls64Trap s.regs
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hk _ hm'
  · simp only [↓reduceIte, ls64TrapProg_run]
    obtain ⟨e, t, he⟩ := (ae_ldst64bTrap (ls64El s.regs)).err (BtiStep.bumpsState (ls64Sites s.regs)
        s)
    rw [he]

theorem ld64_run (lst : BitVec 2) (Rn Rt : BitVec 5) (ht : Rt.toNat + 7 < 31) (tc : Bool) (s :
    State)
    (hm : MemReady s) :
    execute_aarch64_instrs_memory_atomicops_ld_acc lst .MemOp_LOAD Rn.toNat Rt.toNat tc s =
      (ld64Prog Rn Rt tc).run s := by
  unfold execute_aarch64_instrs_memory_atomicops_ld_acc ld64Prog
  refine ls64Check_run _ _ s hm fun t ht0 => ?_
  simp only [run_bump]
  refine (bind_okS (s' := bumpState 4365 t) rfl).trans ?_
  refine (bind_okS (s' := bumpState 4366 (bumpState 4365 t)) rfl).trans ?_
  have h2 : MemReady (bumpState 4366 (bumpState 4365 t)) :=
    memReady_regs (s := t) (t := bumpState 4366 (bumpState 4365 t)) rfl ht0
  rw [accLS64Prog_run]
  refine (bind_okS (createAccDescLS64_run _ _ _ h2)).trans ?_
  have h3 : MemReady (skipState (Mem.accSites (bumpState 4366 (bumpState 4365 t)).regs)
      (bumpState 769 (bumpState 4366 (bumpState 4365 t)))) :=
    memReady_regs (s := bumpState 4366 (bumpState 4365 t)) (by simp [skipState_regs, bump_regs]) h2
  simp only [bump_regs, skipState_regs] at h3 ⊢
  refine baseProg_run Rn _ _ _ h3 fun addr u hu => ?_
  have hu3 : MemReady u := memReady_regs hu h3
  simp only [run_call, Call.run, Mem.Call.run]
  generalize hacc : accLS640 MemOp.MemOp_LOAD tc (Mem.adDraw (bumpState 4366 (bumpState 4365 t)))
      t.regs = acc
  have hNV2 : (acc.acctype == .AccessType_NV2) = false := by
    subst hacc; rfl
  cases hr : MemLoad64B addr acc u with
  | error e u' =>
    show EStateM.bind (MemLoad64B addr acc) _ u = _
    simp only [EStateM.bind, hr]
  | ok data u' =>
    have hu' : MemReady u' := memReady_of_readCfg (memLoad64B_readCfg addr acc u data u' hr) hu3
    refine (bind_okS hr).trans ?_
    simp only [bind_pure]
    refine Eq.trans ?_ (ld64Loop_run data acc.acctype hNV2 Rt ht ?v0 _ (fun _ => speTail) u' hu'
      fun _ v _ => speTail_run v)
    show EStateM.bind _ _ u' = _
    simp only [RangeTransfer.model, RangeFold.bounds, ld64Step, map_eq_pure_bind, bind_assoc,
        pure_bind]
    rfl

/-! ## LS64Store/Defs.lean -/

/-- Lane `i` of the stored datum. -/
def st64Upd (data : BitVec 512) (i : Nat) (v : BitVec 64) : BitVec 512 :=
  Sail.BitVec.updateSubrange data (Sail.Int.toNatChecked ((63 +i (64 *i (i : Int)))))
    (Sail.Int.toNatChecked ((64 *i (i : Int)))) (Sail.BitVec.castWidth v)

def st64Val (v : BitVec 64) (be : Bool) : BitVec 64 := if be then reverse_endianness v else v

/-- The Sail loop body of the stores. -/
noncomputable def st64Step (acctype : AccessType) (t : Nat) (i : Int) (a : BitVec 512 × BitVec 64) :
    SailM (BitVec 512 × BitVec 64) := do
  let (data, _) := a
  let w ← X_read (t +i i) 64
  let be ← BigEndian acctype
  let v : BitVec 64 := if be then reverse_endianness w else w
  pure (Sail.BitVec.updateSubrange data (Sail.Int.toNatChecked ((63 +i (64 *i i))))
    (Sail.Int.toNatChecked ((64 *i i))) (Sail.BitVec.castWidth v), v)

def st64Lower (Rt : BitVec 5) (i : Nat) (data : BitVec 512) (k : BitVec 512 → Prog) : Prog :=
  .peek (rd64 (Rt + BitVec.ofNat 5 i)) fun w => bigEndProg fun be => k (st64Upd data i (st64Val w
      be))

/-- The three stores share everything before the store call. -/
def st64Prog (Rn Rt : BitVec 5) (tc : Bool) (store : BitVec 64 → BitVec 512 → AccessDescriptor →
    Prog) : Prog :=
  .choose 4985 (.bits 512) fun d0 => .bump 4986 <| .bump 4987 <| accLS64Prog .MemOp_STORE tc fun acc
      =>
    RangeTransfer.program 8 (st64Lower Rt) d0 fun data => baseProg Rn fun addr => store addr data
        acc

/-- ST64B: `ls64Check`, then `st64Prog` with the plain 64-byte store. -/
def st64bProg (Rn Rt : BitVec 5) (tc : Bool) : Prog :=
  ls64Check <| st64Prog Rn Rt tc fun addr data acc => .call (fun _ => .mem (.store64B addr data
      acc)) fun _ => speTail

/-! ## LS64Store.lean -/

/-- A draw of `n` unconstrained bits at `site`, as `.choose`. -/
theorem bitsDraw_run (site n : Nat) (m : BitVec n → SailM Unit) (k : BitVec n → Prog) (s : State)
    (hk : ∀ v, m v (bumpState site s) = (k v).run (bumpState site s)) :
    ((do let v ← (do undefined_bitvector_at (← occLabel site) n : SailM (BitVec n)); m v) : SailM
        Unit) s =
      (Prog.choose site (.bits n) k).run s := by
  simp only [run_choose, Undef.run, bind_assoc]
  rw [bind_okS (occLabel_run site s)]
  simp only [bind, EStateM.bind, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  exact hk _

theorem st64Step_run (acctype : AccessType) (hNV2 : (acctype == .AccessType_NV2) = false)
    (Rt : BitVec 5) (ht : Rt.toNat + 7 < 31) (i : Nat) (hi : i < 8) (a : BitVec 512 × BitVec 64)
    (m : BitVec 512 × BitVec 64 → SailM Unit) (k : BitVec 512 → Prog) (s : State) (hm : MemReady s)
    (hk : ∀ a t, MemReady t → m a t = (k a.1).run t) :
    EStateM.bind (st64Step acctype Rt.toNat i a) m s = (st64Lower Rt i a.1 k).run s := by
  have hidx : (Rt + BitVec.ofNat 5 i).toNat = Rt.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hb : EStateM.bind (st64Step acctype Rt.toNat i a) m =
      (X_read (((Rt + BitVec.ofNat 5 i).toNat : Nat) : Int) 64 >>= fun w => BigEndian acctype >>=
          fun be =>
        m (st64Upd a.1 i (st64Val w be), st64Val w be)) := by
    rw [hidx]
    change (st64Step acctype Rt.toNat i a >>= m) = _
    simp only [st64Step, st64Upd, st64Val, bind_assoc, pure_bind]
    rfl
  rw [hb]
  unfold st64Lower
  simp only [run_peek]
  refine (bind_okS (x_read64_total_spec _ s (by omega))).trans ?_
  refine bigEndProg_run acctype hNV2 _ _ s hm ?_
  exact hk _ _ (memReady_regs (bigEndState_regs s) hm)

theorem st64Loop_run (acctype : AccessType) (hNV2 : (acctype == .AccessType_NV2) = false)
    (Rt : BitVec 5) (ht : Rt.toNat + 7 < 31) (a0 : BitVec 512 × BitVec 64) (m : BitVec 512 × BitVec
        64 → SailM Unit)
    (k : BitVec 512 → Prog) (s : State) (hm : MemReady s) (hk : ∀ a t, MemReady t → m a t = (k
        a.1).run t) :
    EStateM.bind (RangeTransfer.model 8 (st64Step acctype Rt.toNat) a0) m s =
      (RangeTransfer.program 8 (st64Lower Rt) a0.1 k).run s :=
  model_run 8 _ Prod.fst _ (fun _ => MemReady)
    (fun i hi a m k s hs hm' => st64Step_run acctype hNV2 Rt ht i hi a m k s hs hm') a0 m k s hm hk


theorem st64b_run (lst : BitVec 2) (Rn Rt : BitVec 5) (ht : Rt.toNat + 7 < 31) (tc : Bool) (s :
    State)
    (hm : MemReady s) :
    execute_aarch64_instrs_memory_atomicops_st_acc_st64b lst .MemOp_STORE Rn.toNat Rt.toNat tc s =
      (st64bProg Rn Rt tc).run s := by
  unfold execute_aarch64_instrs_memory_atomicops_st_acc_st64b st64bProg st64Prog
  refine ls64Check_run _ _ s hm fun t ht0 => ?_
  refine bitsDraw_run 4985 512 _ _ t fun d0 => ?_
  simp only [run_bump]
  refine (bind_okS (s' := bumpState 4986 (bumpState 4985 t)) rfl).trans ?_
  obtain ⟨v0, hv0⟩ : ∃ v0, (do undefined_bitvector_at (← occLabel 4987) 64 : SailM (BitVec 64))
      (bumpState 4986 (bumpState 4985 t)) = .ok v0 (bumpState 4987 (bumpState 4986 (bumpState 4985
          t))) :=
    ⟨_, rfl⟩
  refine (bind_okS hv0).trans ?_
  have h2 : MemReady (bumpState 4987 (bumpState 4986 (bumpState 4985 t))) :=
    memReady_regs (s := t) (t := bumpState 4987 (bumpState 4986 (bumpState 4985 t))) rfl ht0
  rw [accLS64Prog_run]
  refine (bind_okS (createAccDescLS64_run _ _ _ h2)).trans ?_
  have h3 : MemReady (skipState (Mem.accSites (bumpState 4987 (bumpState 4986 (bumpState 4985
      t))).regs)
      (bumpState 769 (bumpState 4987 (bumpState 4986 (bumpState 4985 t))))) :=
    memReady_regs (s := bumpState 4987 (bumpState 4986 (bumpState 4985 t)))
      (by simp [skipState_regs, bump_regs]) h2
  generalize hacc : accLS640 MemOp.MemOp_STORE tc
    (Mem.adDraw (bumpState 4987 (bumpState 4986 (bumpState 4985 t))))
    (bumpState 4987 (bumpState 4986 (bumpState 4985 t))).regs = acc
  have hNV2 : (acc.acctype == .AccessType_NV2) = false := by
    subst hacc; rfl
  generalize skipState _ _ = u at h3 ⊢
  refine Eq.trans ?lhs (st64Loop_run acc.acctype hNV2 Rt ht (d0, v0) ?m _ u h3 ?fin)
  case lhs =>
    show EStateM.bind _ _ u = _
    simp only [RangeTransfer.model, RangeFold.bounds, st64Step, map_eq_pure_bind, bind_assoc,
        pure_bind, bind_pure]
    rfl
  case fin =>
    intro a w hw
    refine baseProg_run Rn _ _ _ hw fun addr u hu => ?_
    have hu3 : MemReady u := memReady_regs hu hw
    simp only [run_call, Call.run, Mem.Call.run]
    cases hr : MemStore64B addr a.1 acc u with
    | error e u' =>
      show EStateM.bind (MemStore64B addr a.1 acc) _ u = _
      simp only [EStateM.bind, hr]
    | ok x u' =>
      refine (bind_okS hr).trans ?_
      exact speTail_run _


/-! ## Reads and effects -/

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLS64KitA
