/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLS64KitA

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
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLS64KitA
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLS64KitB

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

/-! ## LS64V/Defs.lean -/

/-- The `EnASR` bits, as "accesses trap". -/
def enASR1 (r : Regs) : Bool := _get_SCTLR_EL1_Type_EnASR (Register.SCTLR_EL1.get r) == 0#1
def enASR2 (r : Regs) : Bool := _get_SCTLR_EL2_Type_EnASR (Register.SCTLR_EL2.get r) == 0#1
def enASRx (r : Regs) : Bool := _get_HCRX_EL2_Type_EnASR (Register.HCRX_EL2.get r) == 0#1

/-- The first decision: the `SCTLR` trap of the EL0 regime. -/
def lsvTrap1 (r : Regs) : Bool := if hostAt r then enASR2 r else enASR1 r
/-- Whether the `HCRX_EL2` check applies: no `SCTLR` trap, EL2 enabled, not in host. -/
def lsvHcrx (r : Regs) : Bool := !lsvTrap1 r && el2At r && !hostAt r
def lsvTrap (r : Regs) : Bool := if lsvHcrx r then !hcrxAvailable r || enASRx r else lsvTrap1 r
def lsvEl (r : Regs) : BitVec 2 :=
  if lsvHcrx r then EL2 else if hostAt r then EL2 else if el2At r && hcrTge r then EL2 else EL1

def lsvSites (r : Regs) : List Nat :=
  2406 :: hostSites r ++ (if hostAt r then [] else el2Sites r) ++
    (if lsvTrap1 r then [] else el2Sites r ++ (if el2At r then hostSites r else [])) ++
    (if lsvHcrx r then (if hcrxAvailable r then el2Sites r else []) else [])

def lsvIss : BitVec 25 := Zeros (n := 25)

/-- The LS64 trap record: `ExceptionSyndrome Exception_LDST64BTrap` with the syndrome `lsvIss`. -/
def lsvRec (r : ExceptionRecord) : ExceptionRecord :=
  { { r with exceptype := .Exception_LDST64BTrap, syndrome := 0#25 } with syndrome := lsvIss }

/-- `LDST64BTrap el`: the syndrome draws (721, 137, 6), then `AArch64_TakeException` from `PC`. -/
def lsvTrapProg (el : BitVec 2) : Prog :=
  .choose 721 (.model .«ExceptionRecord») fun seed =>
  .choose 137 (.model .«PASpace») fun sp =>
  .choose 6 (.bits 56) fun pa =>
  .call (fun s => .exc (.takeException el (lsvRec (SimdAccess.smTrapRecord seed sp pa)) s.regs._PC
      0))
    (fun _ => .done)

/-- `CheckST64BVEnabled` then `k`: the sites, then the trap or `k`. -/
def lsvCheck (k : Prog) : Prog :=
  .skip lsvSites <| .peek (fun r => (lsvTrap r, lsvEl r)) fun p => if p.1 then lsvTrapProg p.2 else
      k

/-- The `Rs` status write of ST64BV / ST64BV0 (skipped for `XZR`), then the SPE tail. -/
def statusProg (Rs : BitVec 5) (st : BitVec 64) : Prog :=
  if Rs.toNat = 31 then speTail else setX Rs st speTail

/-- ST64BV: `lsvCheck`, the data draw 4988, the lanes, the base, `store64BRet`, the status write. -/
def stvProg (Rn Rt Rs : BitVec 5) (tc : Bool) : Prog :=
  lsvCheck <| .choose 4988 (.bits 512) fun d0 => .bump 4989 <| .bump 4990 <|
    accLS64Prog .MemOp_STORE tc fun acc => RangeTransfer.program 8 (st64Lower Rt) d0 fun data =>
      baseProg Rn fun addr => .call (fun _ => .mem (.store64BRet addr data acc)) (statusProg Rs)

/-! ## LS64V.lean -/

private theorem host_at' (s t : State) (hm : MemReady s) (ht : t.regs = s.regs) :
    IsInHost () t = .ok (hostAt s.regs) (BtiStep.bumpsState (hostSites s.regs) t) := by
  have := isInHost_run t (ht ▸ hm.el0) (ht ▸ hm.noAArch32Above) (ht ▸ hm.aa64el0)
  rwa [ht] at this

private theorem el2_at' (s t : State) (hm : MemReady s) (ht : t.regs = s.regs) :
    EL2Enabled () t = .ok (el2At s.regs) (BtiStep.bumpsState (el2Sites s.regs) t) := by
  rw [el2Enabled_run, el2EnabledSites t (ht ▸ hm.noAArch32Above) (ht ▸ hm.aa64el0), ht]

private theorem hcrx_at' (s t : State) (hm : MemReady s) (ht : t.regs = s.regs) :
    IsHCRXEL2Enabled () t = .ok (hcrxAvailable s.regs && el2At s.regs)
      (BtiStep.bumpsState (if hcrxAvailable s.regs then el2Sites s.regs else []) t) := by
  have := hcrxPlan t
    ⟨ht ▸ hm.el0, ht ▸ hm.nRW, ht ▸ hm.aa64el0, ht ▸ hm.noAArch32Above, ht ▸
        hm.implementationParameters⟩
  rw [this, ht]
  split <;> rfl

theorem checkLSV_eq (s : State) (hm : MemReady s) :
    CheckST64BVEnabled () s =
      if lsvTrap s.regs then LDST64BTrap (lsvEl s.regs) lsvIss (BtiStep.bumpsState (lsvSites s.regs)
          s)
      else .ok () (BtiStep.bumpsState (lsvSites s.regs) s) := by
  have hH : ∀ L, IsInHost () (BtiStep.bumpsState L s) =
      .ok (hostAt s.regs) (BtiStep.bumpsState (L ++ hostSites s.regs) s) := fun L => by
    rw [host_at' s _ hm (bumpsState_regs _ _), bs_bs]
  have hE : ∀ L, EL2Enabled () (BtiStep.bumpsState L s) =
      .ok (el2At s.regs) (BtiStep.bumpsState (L ++ el2Sites s.regs) s) := fun L => by
    rw [el2_at' s _ hm (bumpsState_regs _ _), bs_bs]
  have hX : ∀ L, IsHCRXEL2Enabled () (BtiStep.bumpsState L s) =
      .ok (hcrxAvailable s.regs && el2At s.regs)
        (BtiStep.bumpsState (L ++ if hcrxAvailable s.regs then el2Sites s.regs else []) s) := fun L
            => by
    rw [hcrx_at' s _ hm (bumpsState_regs _ _), bs_bs]
  have h0 : (Register.PSTATE.get s.regs).EL = EL0 := hm.el0
  unfold CheckST64BVEnabled
  refine (bind_okS (s' := bumpState 2406 s) rfl).trans ?_
  rw [bs_one]
  simp only [lsvTrap, lsvTrap1, lsvHcrx, lsvEl, lsvSites, enASR1, enASR2, enASRx, hcrTge]
  rcases Bool.eq_false_or_eq_true (hostAt s.regs) with hh | hh <;>
  rcases Bool.eq_false_or_eq_true (el2At s.regs) with he | he <;>
  rcases Bool.eq_false_or_eq_true (hcrxAvailable s.regs) with hx | hx <;>
  rcases Bool.eq_false_or_eq_true (_get_SCTLR_EL1_Type_EnASR (Register.SCTLR_EL1.get s.regs) == 0#1)
      with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (_get_SCTLR_EL2_Type_EnASR (Register.SCTLR_EL2.get s.regs) == 0#1)
      with h2 | h2 <;>
  rcases Bool.eq_false_or_eq_true (_get_HCRX_EL2_Type_EnASR (Register.HCRX_EL2.get s.regs) == 0#1)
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

theorem ldst64bTrapV_eq (el : BitVec 2) (s : State) :
    LDST64BTrap el lsvIss s =
      AArch64_TakeException el (lsvRec (SimdAccess.syndrome s).1) s.regs._PC 0 (SimdAccess.syndrome
          s).2 := by
  unfold LDST64BTrap
  simp only [bind, EStateM.bind, thisInstrAddr_run, exceptionSyndrome_run]
  rfl

theorem lsvTrapProg_run (el : BitVec 2) (s : State) : (lsvTrapProg el).run s = LDST64BTrap el lsvIss
    s := by
  rw [ldst64bTrapV_eq]
  unfold lsvTrapProg SimdAccess.syndrome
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
  obtain ⟨e, t, ht⟩ := (ae_take el (lsvRec (SimdAccess.smTrapRecord rec sp pa)) s.regs._PC 0).err s3
  simp [ht, s1, s2, s3]


theorem ae_ldst64bTrapV (el : BitVec 2) : AlwaysErr (LDST64BTrap el lsvIss) :=
  ⟨fun s => by rw [ldst64bTrapV_eq]; exact (ae_take _ _ _ _).err _⟩

theorem lsvCheck_run (m : SailM Unit) (k : Prog) (s : State) (hm : MemReady s)
    (hk : ∀ t, MemReady t → m t = k.run t) :
    (CheckST64BVEnabled () >>= fun _ => m) s = (lsvCheck k).run s := by
  have hm' : MemReady (BtiStep.bumpsState (lsvSites s.regs) s) := memReady_regs (bumpsState_regs _
      _) hm
  simp only [lsvCheck, run_skip, run_peek]
  rw [show skipState (lsvSites s.regs) s = BtiStep.bumpsState (lsvSites s.regs) s from rfl,
    bumpsState_regs]
  show EStateM.bind (CheckST64BVEnabled ()) (fun _ => m) s = _
  rw [EStateM.bind, checkLSV_eq s hm]
  cases ht : lsvTrap s.regs
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hk _ hm'
  · simp only [↓reduceIte, lsvTrapProg_run]
    obtain ⟨e, t, he⟩ := (ae_ldst64bTrapV (lsvEl s.regs)).err (BtiStep.bumpsState (lsvSites s.regs)
        s)
    rw [he]


theorem stv_run (lst : BitVec 2) (Rn Rt Rs : BitVec 5) (ht : Rt.toNat + 7 < 31) (tc : Bool) (s :
    State)
    (hm : MemReady s) :
    execute_aarch64_instrs_memory_atomicops_st_acc_st64bv Rs lst .MemOp_STORE Rn.toNat Rs.toNat
        Rt.toNat tc s =
      (stvProg Rn Rt Rs tc).run s := by
  unfold execute_aarch64_instrs_memory_atomicops_st_acc_st64bv stvProg
  refine lsvCheck_run _ _ s hm fun t ht0 => ?_
  refine bitsDraw_run 4988 512 _ _ t fun d0 => ?_
  simp only [run_bump]
  refine (bind_okS (s' := bumpState 4989 (bumpState 4988 t)) rfl).trans ?_
  obtain ⟨v0, hv0⟩ : ∃ v0, (do undefined_bitvector_at (← occLabel 4990) 64 : SailM (BitVec 64))
      (bumpState 4989 (bumpState 4988 t)) = .ok v0 (bumpState 4990 (bumpState 4989 (bumpState 4988
          t))) :=
    ⟨_, rfl⟩
  refine (bind_okS hv0).trans ?_
  have h2 : MemReady (bumpState 4990 (bumpState 4989 (bumpState 4988 t))) :=
    memReady_regs (s := t) (t := bumpState 4990 (bumpState 4989 (bumpState 4988 t))) rfl ht0
  rw [accLS64Prog_run]
  refine (bind_okS (createAccDescLS64_run _ _ _ h2)).trans ?_
  have h3 : MemReady (skipState (Mem.accSites (bumpState 4990 (bumpState 4989 (bumpState 4988
      t))).regs)
      (bumpState 769 (bumpState 4990 (bumpState 4989 (bumpState 4988 t))))) :=
    memReady_regs (s := bumpState 4990 (bumpState 4989 (bumpState 4988 t)))
      (by simp [skipState_regs, bump_regs]) h2
  generalize hacc : accLS640 MemOp.MemOp_STORE tc
    (Mem.adDraw (bumpState 4990 (bumpState 4989 (bumpState 4988 t))))
    (bumpState 4990 (bumpState 4989 (bumpState 4988 t))).regs = acc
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
    cases hr : MemStore64BWithRet addr a.1 acc u with
    | error e u' =>
      show EStateM.bind (MemStore64BWithRet addr a.1 acc) _ u = _
      simp only [EStateM.bind, hr]
    | ok x u' =>
      refine (bind_okS hr).trans ?_
      unfold statusProg
      by_cases hs : Rs.toNat = 31
      · simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
        exact speTail_run _
      · have hs' : (Rs.toNat != 31) = true := by simpa using hs
        simp only [hs', ↓reduceIte, hs]
        exact setX_spe_run Rs hs x u'

/-! ## Reads and effects -/

/-! ## LS64V0/Defs.lean -/

/-- The `EnAS0` bits, as "accesses trap". -/
def enAS01 (r : Regs) : Bool := _get_SCTLR_EL1_Type_EnAS0 (Register.SCTLR_EL1.get r) == 0#1
def enAS02 (r : Regs) : Bool := _get_SCTLR_EL2_Type_EnAS0 (Register.SCTLR_EL2.get r) == 0#1
def enAS0x (r : Regs) : Bool := _get_HCRX_EL2_Type_EnAS0 (Register.HCRX_EL2.get r) == 0#1

/-- The first decision: the `SCTLR` trap of the EL0 regime. -/
def lsoTrap1 (r : Regs) : Bool := if hostAt r then enAS02 r else enAS01 r
/-- Whether the `HCRX_EL2` check applies: no `SCTLR` trap, EL2 enabled, not in host. -/
def lsoHcrx (r : Regs) : Bool := !lsoTrap1 r && el2At r && !hostAt r
def lsoTrapB (r : Regs) : Bool := if lsoHcrx r then !hcrxAvailable r || enAS0x r else lsoTrap1 r
def lsoElB (r : Regs) : BitVec 2 :=
  if lsoHcrx r then EL2 else if hostAt r then EL2 else if el2At r && hcrTge r then EL2 else EL1

def lsoSites (r : Regs) : List Nat :=
  2407 :: hostSites r ++ (if hostAt r then [] else el2Sites r) ++
    (if lsoTrap1 r then [] else el2Sites r ++ (if el2At r then hostSites r else [])) ++
    (if lsoHcrx r then (if hcrxAvailable r then el2Sites r else []) else [])

def lsoIss : BitVec 25 := Sail.BitVec.zeroExtend 1#1 25

/-- The EL3 leg: `SCR_EL3.EnAS0` traps to EL3 when EL3 is implemented. -/
private def scrAS0_dup (r : Regs) : Bool := _get_SCR_EL3_Type_EnAS0 (Register.SCR_EL3.get r) == 0#1
def lsoTrap (r : Regs) : Bool := lsoTrapB r || (Regime.haveEL r EL3 && scrAS0 r)
def lsoEl (r : Regs) : BitVec 2 := if lsoTrapB r then lsoElB r else EL3
/-- A trap to EL3 that `EL3SDDUndef` turns into UNDEFINED. -/
def lsoUndef (r : Regs) : Bool := !lsoTrapB r && el3TrapUndefined r

/-- The LS64 trap record: `ExceptionSyndrome Exception_LDST64BTrap` with the syndrome `lsoIss`. -/
def lsoRec (r : ExceptionRecord) : ExceptionRecord :=
  { { r with exceptype := .Exception_LDST64BTrap, syndrome := 0#25 } with syndrome := lsoIss }

/-- `LDST64BTrap el`: the syndrome draws (721, 137, 6), then `AArch64_TakeException` from `PC`. -/
def lsoTrapProg (el : BitVec 2) : Prog :=
  .choose 721 (.model .«ExceptionRecord») fun seed =>
  .choose 137 (.model .«PASpace») fun sp =>
  .choose 6 (.bits 56) fun pa =>
  .call (fun s => .exc (.takeException el (lsoRec (SimdAccess.smTrapRecord seed sp pa)) s.regs._PC
      0))
    (fun _ => .done)

/-- `CheckST64BV0Enabled` then `k`: the sites, then UNDEFINED, the trap, or `k`. -/
def lsoCheck (k : Prog) : Prog :=
  .skip lsoSites <| .peek (fun r => (lsoTrap r, lsoUndef r, lsoEl r)) fun p =>
    if p.1 then (if p.2.1 then .raise (fun _ => .Error_Undefined ()) else lsoTrapProg p.2.2) else k

/-! ## The loop from lane 1 -/

noncomputable def modelFrom {α : Type} (first count : Nat) (step : Int → α → SailM α) (accum : α) :
    SailM α :=
  forIn (RangeFold.boundsFrom first count) accum (fun i a => .yield <$> step i a)

/-! ## ST64BV0 -/

/-- Lane 0 of ST64BV0: `ACCDATA_EL1[31:0]` below `X[t][63:32]`, over the value draw. -/
def lane0Val (v0 ad xt : BitVec 64) : BitVec 64 :=
  Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange v0 31 0 (Sail.BitVec.extractLsb ad 31 0))
      63 32
    (Sail.BitVec.extractLsb xt 63 32)

def lane0 (d0 : BitVec 512) (v0 ad xt : BitVec 64) (be : Bool) : BitVec 512 :=
  Sail.BitVec.updateSubrange d0 63 0 (st64Val (lane0Val v0 ad xt) be)

/-- ST64BV0: `lsoCheck`, the data and value draws (4991, 4993), the descriptor, `X[t]` and
    `ACCDATA_EL1` into
lane 0, lanes 1..7, the base, `store64BRet`, the status write. -/
def stvoProg (Rn Rt Rs : BitVec 5) (tc : Bool) : Prog :=
  lsoCheck <| .choose 4991 (.bits 512) fun d0 => .bump 4992 <| .choose 4993 (.bits 64) fun v0 =>
    accLS64Prog .MemOp_STORE tc fun acc =>
      .peek (Forms.AddSubShift.rd64 Rt) fun xt => .peek (fun r => Register.ACCDATA_EL1.get r) fun ad
          =>
        bigEndProg fun be => RangeTransfer.programFrom 1 7 (st64Lower Rt) (lane0 d0 v0 ad xt be) fun
            data =>
          baseProg Rn fun addr => .call (fun _ => .mem (.store64BRet addr data acc)) (statusProg Rs)

/-! ## LS64V0.lean -/

private theorem host_at0 (s t : State) (hm : MemReady s) (ht : t.regs = s.regs) :
    IsInHost () t = .ok (hostAt s.regs) (BtiStep.bumpsState (hostSites s.regs) t) := by
  have := isInHost_run t (ht ▸ hm.el0) (ht ▸ hm.noAArch32Above) (ht ▸ hm.aa64el0)
  rwa [ht] at this

private theorem el2_at0 (s t : State) (hm : MemReady s) (ht : t.regs = s.regs) :
    EL2Enabled () t = .ok (el2At s.regs) (BtiStep.bumpsState (el2Sites s.regs) t) := by
  rw [el2Enabled_run, el2EnabledSites t (ht ▸ hm.noAArch32Above) (ht ▸ hm.aa64el0), ht]

private theorem hcrx_at0 (s t : State) (hm : MemReady s) (ht : t.regs = s.regs) :
    IsHCRXEL2Enabled () t = .ok (hcrxAvailable s.regs && el2At s.regs)
      (BtiStep.bumpsState (if hcrxAvailable s.regs then el2Sites s.regs else []) t) := by
  have := hcrxPlan t
    ⟨ht ▸ hm.el0, ht ▸ hm.nRW, ht ▸ hm.aa64el0, ht ▸ hm.noAArch32Above, ht ▸
        hm.implementationParameters⟩
  rw [this, ht]
  split <;> rfl

theorem checkLSO_eq (s : State) (hm : MemReady s) :
    CheckST64BV0Enabled () s =
      if lsoTrap s.regs then
        (if lsoUndef s.regs then (sailThrow (.Error_Undefined ()) : SailM Unit) (BtiStep.bumpsState
            (lsoSites s.regs) s)
         else LDST64BTrap (lsoEl s.regs) lsoIss (BtiStep.bumpsState (lsoSites s.regs) s))
      else .ok () (BtiStep.bumpsState (lsoSites s.regs) s) := by
  have hH : ∀ L, IsInHost () (BtiStep.bumpsState L s) =
      .ok (hostAt s.regs) (BtiStep.bumpsState (L ++ hostSites s.regs) s) := fun L => by
    rw [host_at0 s _ hm (bumpsState_regs _ _), bs_bs]
  have hE : ∀ L, EL2Enabled () (BtiStep.bumpsState L s) =
      .ok (el2At s.regs) (BtiStep.bumpsState (L ++ el2Sites s.regs) s) := fun L => by
    rw [el2_at0 s _ hm (bumpsState_regs _ _), bs_bs]
  have hX : ∀ L, IsHCRXEL2Enabled () (BtiStep.bumpsState L s) =
      .ok (hcrxAvailable s.regs && el2At s.regs)
        (BtiStep.bumpsState (L ++ if hcrxAvailable s.regs then el2Sites s.regs else []) s) := fun L
            => by
    rw [hcrx_at0 s _ hm (bumpsState_regs _ _), bs_bs]
  have h3 : ∀ L, HaveEL EL3 (BtiStep.bumpsState L s) =
      .ok (Regime.haveEL s.regs EL3) (BtiStep.bumpsState L s) := fun L => by
    rw [haveEL_run, bumpsState_regs]
  have hP : ∀ L, EL3SDDUndefPriority () (BtiStep.bumpsState L s) = .ok false (BtiStep.bumpsState L
      s) :=
    fun L => el3Priority_run _
  have hU : ∀ L, EL3SDDUndef () (BtiStep.bumpsState L s) =
      .ok (el3TrapUndefined s.regs) (BtiStep.bumpsState L s) := fun L => by
    rw [el3TrapUndefined_run, bumpsState_regs]
  have h0 : (Register.PSTATE.get s.regs).EL = EL0 := hm.el0
  have hne : (EL0 != EL3) = true := by decide
  have e01 : (EL0 == EL1) = false := by decide
  have e03 : (EL0 == EL3) = false := by decide
  have e13 : (EL1 == EL3) = false := by decide
  have e23 : (EL2 == EL3) = false := by decide
  unfold CheckST64BV0Enabled
  refine (bind_okS (s' := bumpState 2407 s) rfl).trans ?_
  rw [bs_one]
  simp only [lsoTrap, lsoUndef, lsoEl, lsoTrapB, lsoTrap1, lsoHcrx, lsoElB, lsoSites, scrAS0,
      enAS01, enAS02,
    enAS0x, hcrTge]
  rcases Bool.eq_false_or_eq_true (hostAt s.regs) with hh | hh <;>
  rcases Bool.eq_false_or_eq_true (el2At s.regs) with he | he <;>
  rcases Bool.eq_false_or_eq_true (hcrxAvailable s.regs) with hx | hx <;>
  rcases Bool.eq_false_or_eq_true (Regime.haveEL s.regs EL3) with h3e | h3e <;>
  rcases Bool.eq_false_or_eq_true (_get_SCTLR_EL1_Type_EnAS0 (Register.SCTLR_EL1.get s.regs) == 0#1)
      with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (_get_SCTLR_EL2_Type_EnAS0 (Register.SCTLR_EL2.get s.regs) == 0#1)
      with h2 | h2 <;>
  rcases Bool.eq_false_or_eq_true (_get_HCRX_EL2_Type_EnAS0 (Register.HCRX_EL2.get s.regs) == 0#1)
      with hc | hc <;>
  rcases Bool.eq_false_or_eq_true (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1) with
      ht | ht <;>
  rcases Bool.eq_false_or_eq_true (_get_SCR_EL3_Type_EnAS0 (Register.SCR_EL3.get s.regs) == 0#1)
      with hs | hs <;>
  simp only [bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply, bumpsState_regs, h0,
    beq_self_eq_true, hne, e01, e03, e13, e23, ↓reduceIte, hH, hE, hX, h3, hP, hU, hh, he, hx, h3e,
        h1, h2, hc, ht, hs, Bool.not_true,
    Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_true,
        Bool.or_false,
    Bool.true_or, Bool.false_or, Bool.false_eq_true, List.append_assoc, List.cons_append,
        List.nil_append,
    List.append_nil, ite_self] <;>
  first | rfl | (split <;> rfl)

theorem ldst64bTrapO_eq (el : BitVec 2) (s : State) :
    LDST64BTrap el lsoIss s =
      AArch64_TakeException el (lsoRec (SimdAccess.syndrome s).1) s.regs._PC 0 (SimdAccess.syndrome
          s).2 := by
  unfold LDST64BTrap
  simp only [bind, EStateM.bind, thisInstrAddr_run, exceptionSyndrome_run]
  rfl

theorem lsoTrapProg_run (el : BitVec 2) (s : State) : (lsoTrapProg el).run s = LDST64BTrap el lsoIss
    s := by
  rw [ldst64bTrapO_eq]
  unfold lsoTrapProg SimdAccess.syndrome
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
  obtain ⟨e, t, ht⟩ := (ae_take el (lsoRec (SimdAccess.smTrapRecord rec sp pa)) s.regs._PC 0).err s3
  simp [ht, s1, s2, s3]


theorem ae_ldst64bTrapO (el : BitVec 2) : AlwaysErr (LDST64BTrap el lsoIss) :=
  ⟨fun s => by rw [ldst64bTrapO_eq]; exact (ae_take _ _ _ _).err _⟩

theorem lsoCheck_run (m : SailM Unit) (k : Prog) (s : State) (hm : MemReady s)
    (hk : ∀ t, MemReady t → m t = k.run t) :
    (CheckST64BV0Enabled () >>= fun _ => m) s = (lsoCheck k).run s := by
  have hm' : MemReady (BtiStep.bumpsState (lsoSites s.regs) s) := memReady_regs (bumpsState_regs _
      _) hm
  simp only [lsoCheck, run_skip, run_peek]
  rw [show skipState (lsoSites s.regs) s = BtiStep.bumpsState (lsoSites s.regs) s from rfl,
    bumpsState_regs]
  show EStateM.bind (CheckST64BV0Enabled ()) (fun _ => m) s = _
  rw [EStateM.bind, checkLSO_eq s hm]
  cases ht : lsoTrap s.regs
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hk _ hm'
  · cases hu : lsoUndef s.regs
    · simp only [↓reduceIte, Bool.false_eq_true, lsoTrapProg_run]
      obtain ⟨e, t, he⟩ := (ae_ldst64bTrapO (lsoEl s.regs)).err (BtiStep.bumpsState (lsoSites
          s.regs) s)
      rw [he]
    · simp only [↓reduceIte, run_raise]
      rfl

theorem modelFrom_run {α β : Type} (first count : Nat) (step : Int → α → SailM α)
    (project : α → β) (lower : Nat → β → (β → Prog) → Prog) (I : α → State → Prop)
    (step_run : ∀ (i : Nat), first ≤ i → i < first + count → ∀ (a : α) (m : α → SailM Unit) (k : β →
        Prog)
      (s : State), I a s → (∀ a t, I a t → m a t = (k (project a)).run t) →
      EStateM.bind (step i a) m s = (lower i (project a) k).run s)
    (accum : α) (m : α → SailM Unit) (k : β → Prog) (s : State) (hs : I accum s)
    (ends : ∀ a t, I a t → m a t = (k (project a)).run t) :
    EStateM.bind (modelFrom first count step accum) m s =
      (RangeTransfer.programFrom first count lower (project accum) k).run s := by
  have aux (remaining start : Nat) (h : start + remaining = first + count) (hf : first ≤ start) (a :
      α)
      (t : State) (ht : I a t)
      (modular : (↑start - (RangeFold.boundsFrom first count).start) % (RangeFold.boundsFrom first
          count).step = 0) :
      EStateM.bind (IntRange.forIn'.loop (RangeFold.boundsFrom first count)
        (fun i _ x => ForInStep.yield <$> step i x) a start modular) m t =
        (RangeTransfer.programFrom start remaining lower (project a) k).run t := by
    induction remaining generalizing start a t with
    | zero =>
      have outside : ¬ (start : Int) ∈ RangeFold.boundsFrom first count := by
        rw [mem_boundsFrom]; omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right outside]
      exact ends a t ht
    | succ n ih =>
      have member : (start : Int) ∈ RangeFold.boundsFrom first count :=
        mem_boundsFrom.mpr ⟨by omega, by omega⟩
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left member]
      have modNext : (↑(start + 1 : Nat) - (RangeFold.boundsFrom first count).start) %
          (RangeFold.boundsFrom first count).step = 0 := by simp [RangeFold.boundsFrom]
      let rest := fun v => IntRange.forIn'.loop (RangeFold.boundsFrom first count)
        (fun i _ x => ForInStep.yield <$> step i x) v (start + 1 : Nat) modNext
      have same : EStateM.bind
          (EStateM.bind (ForInStep.yield <$> step start a) (fun v =>
            match v with
            | .done v => pure v
            | .yield v => rest v)) m t =
          EStateM.bind (step start a) (fun v => EStateM.bind (rest v) m) t := by
        cases he : step start a t <;>
          simp [Functor.map, EStateM.map, EStateM.bind, he]
      change EStateM.bind
        (EStateM.bind (ForInStep.yield <$> step start a) (fun v =>
          match v with
          | .done v => pure v
          | .yield v => rest v)) m t = _
      rw [same]
      exact step_run start hf (by omega) a _ _ t ht fun v u hu =>
        ih (start + 1) (by omega) (by omega) v u hu modNext
  exact aux count first rfl (Nat.le_refl _) accum s hs (by simp [RangeFold.boundsFrom])

theorem st64LoopFrom_run (acctype : AccessType) (hNV2 : (acctype == .AccessType_NV2) = false)
    (Rt : BitVec 5) (ht : Rt.toNat + 7 < 31) (a0 : BitVec 512 × BitVec 64)
    (m : BitVec 512 × BitVec 64 → SailM Unit) (k : BitVec 512 → Prog) (s : State) (hm : MemReady s)
    (hk : ∀ a t, MemReady t → m a t = (k a.1).run t) :
    EStateM.bind (modelFrom 1 7 (st64Step acctype Rt.toNat) a0) m s =
      (RangeTransfer.programFrom 1 7 (st64Lower Rt) a0.1 k).run s :=
  modelFrom_run 1 7 _ Prod.fst _ (fun _ => MemReady)
    (fun i _ hi a m k s hs hm' => st64Step_run acctype hNV2 Rt ht i (by omega) a m k s hs hm') a0 m
        k s hm hk

theorem stvo_run (lst : BitVec 2) (Rn Rt Rs : BitVec 5) (ht : Rt.toNat + 7 < 31) (tc : Bool) (s :
    State)
    (hm : MemReady s) :
    execute_aarch64_instrs_memory_atomicops_st_acc_st64bv0 Rs lst .MemOp_STORE Rn.toNat Rs.toNat
        Rt.toNat tc s =
      (stvoProg Rn Rt Rs tc).run s := by
  unfold execute_aarch64_instrs_memory_atomicops_st_acc_st64bv0 stvoProg
  refine lsoCheck_run _ _ s hm fun t ht0 => ?_
  refine bitsDraw_run 4991 512 _ _ t fun d0 => ?_
  simp only [run_bump]
  refine (bind_okS (s' := bumpState 4992 (bumpState 4991 t)) rfl).trans ?_
  refine bitsDraw_run 4993 64 _ _ _ fun v0 => ?_
  have h2 : MemReady (bumpState 4993 (bumpState 4992 (bumpState 4991 t))) :=
    memReady_regs (s := t) (t := bumpState 4993 (bumpState 4992 (bumpState 4991 t))) rfl ht0
  rw [accLS64Prog_run]
  refine (bind_okS (createAccDescLS64_run _ _ _ h2)).trans ?_
  have h3 : MemReady (skipState (Mem.accSites (bumpState 4993 (bumpState 4992 (bumpState 4991
      t))).regs)
      (bumpState 769 (bumpState 4993 (bumpState 4992 (bumpState 4991 t))))) :=
    memReady_regs (s := bumpState 4993 (bumpState 4992 (bumpState 4991 t)))
      (by simp [skipState_regs, bump_regs]) h2
  generalize hacc : accLS640 MemOp.MemOp_STORE tc
    (Mem.adDraw (bumpState 4993 (bumpState 4992 (bumpState 4991 t))))
    (bumpState 4993 (bumpState 4992 (bumpState 4991 t))).regs = acc
  have hNV2 : (acc.acctype == .AccessType_NV2) = false := by
    subst hacc; rfl
  generalize skipState _ _ = u at h3 ⊢
  simp only [run_peek]
  refine (bind_okS (x_read64_total_spec _ u (by omega))).trans ?_
  refine (bind_okS (x := readReg Register.ACCDATA_EL1) (a := Register.ACCDATA_EL1.get u.regs)
    (s' := u) rfl).trans ?_
  refine bigEndProg_run acc.acctype hNV2 _ _ u h3 ?_
  have hb : MemReady (bigEndState u) := memReady_regs (bigEndState_regs u) h3
  generalize bigEndState u = w at hb ⊢
  refine Eq.trans ?lhs (st64LoopFrom_run acc.acctype hNV2 Rt ht
    (lane0 d0 v0 (Register.ACCDATA_EL1.get u.regs) (Forms.AddSubShift.rd64 Rt u.regs) (bigEnd0
        u.regs),
     st64Val (lane0Val v0 (Register.ACCDATA_EL1.get u.regs) (Forms.AddSubShift.rd64 Rt u.regs))
         (bigEnd0 u.regs))
    ?m _ w hb ?fin)
  case lhs =>
    show EStateM.bind _ _ w = _
    simp only [modelFrom, RangeFold.boundsFrom, st64Step, lane0, lane0Val, st64Val,
        map_eq_pure_bind, bind_assoc,
      pure_bind, bind_pure]
    rfl
  case fin =>
    intro a w hw
    refine baseProg_run Rn _ _ _ hw fun addr u hu => ?_
    have hu3 : MemReady u := memReady_regs hu hw
    simp only [run_call, Call.run, Mem.Call.run]
    cases hr : MemStore64BWithRet addr a.1 acc u with
    | error e u' =>
      show EStateM.bind (MemStore64BWithRet addr a.1 acc) _ u = _
      simp only [EStateM.bind, hr]
    | ok x u' =>
      refine (bind_okS hr).trans ?_
      unfold statusProg
      by_cases hs : Rs.toNat = 31
      · simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
        exact speTail_run _
      · have hs' : (Rs.toNat != 31) = true := by simpa using hs
        simp only [hs', ↓reduceIte, hs]
        exact setX_spe_run Rs hs x u'

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLS64KitB
