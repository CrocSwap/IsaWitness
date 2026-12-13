/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Kit.LoadStore.LS64Store.Defs
import IsaWitness.ModelIface.Arch.Kit.LoadStore.LS64Store.Defs
public import IsaWitness.ModelIface.Arch.Kit.LoadStore.LS64

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # LOAD/STORE kit: the FEAT_LS64 stores

* `st64_run`: ST64B's execute as `st64Prog`: the enable check, the data draw (4985), the address and
value draws,
  the LS64 descriptor, the eight reads of `X[t+i]` assembled into the 512-bit datum, the base, the
  store. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std.LdstKit.BigEnd (bigEndProg bigEndProg_run bigEndState_regs bigEndState bigEnd0)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

/-- A draw of `n` unconstrained bits at `site`, as `.choose`. -/
theorem bitsDraw_run (site n : Nat) (m : BitVec n → SailM Unit) (k : BitVec n → Prog) (s : State)
    (hk : ∀ v, m v (bumpState site s) = (k v).run (bumpState site s)) :
    ((do let v ← (do undefined_bitvector_at (← occLabel site) n : SailM (BitVec n)); m v) : SailM
        Unit) s =
      (Prog.choose site (.bits n) k).run s := by
  simp only [Prog.run_choose, Undef.run, bind_assoc]
  rw [Regime.bind_okS (occLabel_run site s)]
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
      (X_read (((Rt + BitVec.ofNat 5 i).toNat : Nat) : Int) 64 >>= fun w =>
          BigEndian acctype >>= fun be =>
        m (st64Upd a.1 i (st64Val w be), st64Val w be)) := by
    rw [hidx]
    change (st64Step acctype Rt.toNat i a >>= m) = _
    simp only [st64Step, st64Upd, st64Val, bind_assoc, pure_bind]
    rfl
  rw [hb]
  unfold st64Lower
  simp only [Prog.run_peek]
  refine (Regime.bind_okS (IsaWitness.Std.Regs.x_read64_total_spec _ s (by omega))).trans ?_
  refine bigEndProg_run acctype hNV2 _ _ s hm ?_
  exact hk _ _ (memReady_regs (bigEndState_regs s) hm)

theorem st64Loop_run (acctype : AccessType) (hNV2 : (acctype == .AccessType_NV2) = false)
    (Rt : BitVec 5) (ht : Rt.toNat + 7 < 31) (a0 : BitVec 512 × BitVec 64) (m : BitVec 512 × BitVec
        64 → SailM Unit)
    (k : BitVec 512 → Prog) (s : State) (hm : MemReady s) (hk : ∀ a t, MemReady t → m a t = (k
        a.1).run t) :
    EStateM.bind (RangeTransfer.model 8 (st64Step acctype Rt.toNat) a0) m s =
      (RangeTransfer.program 8 (st64Lower Rt) a0.1 k).run s :=
  RangeTransfer.model_run 8 _ Prod.fst _ (fun _ => MemReady)
    (fun i hi a m k s hs hm' => st64Step_run acctype hNV2 Rt ht i hi a m k s hs hm') a0 m k s hm hk

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.UserView.readCfg_occ" in
source_success_projection_frame memStore64B_readCfg :
  (fun (va : BitVec 64) (v : BitVec 512) (acc : AccessDescriptor) => MemStore64B va v acc) using
      UserView.readCfg

theorem st64b_run (lst : BitVec 2) (Rn Rt : BitVec 5) (ht : Rt.toNat + 7 < 31) (tc : Bool) (s :
    State)
    (hm : MemReady s) :
    execute_aarch64_instrs_memory_atomicops_st_acc_st64b lst .MemOp_STORE Rn.toNat Rt.toNat tc s =
      (st64bProg Rn Rt tc).run s := by
  unfold execute_aarch64_instrs_memory_atomicops_st_acc_st64b st64bProg st64Prog
  refine ls64Check_run _ _ s hm fun t ht0 => ?_
  refine bitsDraw_run 4985 512 _ _ t fun d0 => ?_
  simp only [Prog.run_bump]
  refine (Regime.bind_okS (s' := bumpState 4986 (bumpState 4985 t)) rfl).trans ?_
  obtain ⟨v0, hv0⟩ : ∃ v0, (do undefined_bitvector_at (← occLabel 4987) 64 : SailM (BitVec 64))
      (bumpState 4986 (bumpState 4985 t)) = .ok v0 (bumpState 4987 (bumpState 4986 (bumpState 4985
          t))) :=
    ⟨_, rfl⟩
  refine (Regime.bind_okS hv0).trans ?_
  have h2 : MemReady (bumpState 4987 (bumpState 4986 (bumpState 4985 t))) :=
    memReady_regs (s := t) (t := bumpState 4987 (bumpState 4986 (bumpState 4985 t))) rfl ht0
  rw [accLS64Prog_run]
  refine (Regime.bind_okS (createAccDescLS64_run _ _ _ h2)).trans ?_
  have h3 : MemReady (skipState (Mem.accSites (bumpState 4987 (bumpState 4986 (bumpState 4985
      t))).regs)
      (bumpState 769 (bumpState 4987 (bumpState 4986 (bumpState 4985 t))))) :=
    memReady_regs (s := bumpState 4987 (bumpState 4986 (bumpState 4985 t)))
      (by simp [skipState_regs, Regime.bump_regs]) h2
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
    simp only [Prog.run_call, Call.run, Mem.Call.run]
    cases hr : MemStore64B addr a.1 acc u with
    | error e u' =>
      show EStateM.bind (MemStore64B addr a.1 acc) _ u = _
      simp only [EStateM.bind, hr]
    | ok x u' =>
      have hu' : MemReady u' := memReady_of_readCfg (memStore64B_readCfg addr a.1 acc u x u' hr) hu3
      refine (Regime.bind_okS hr).trans ?_
      exact speTail_run _


/-! ## Reads and effects -/

theorem st64Lower_reads (Rt : BitVec 5) (i : Nat) (data : BitVec 512) {k : BitVec 512 → Prog}
    (hk : ∀ v, (k v).Reads ldstReads) : (st64Lower Rt i data k).Reads ldstReads :=
  .peek (fun _ _ h => IsaWitness.Std.Forms.AddSubShift.rd64_agree _ (toReadsList h)) fun _ =>
    .bump <| .skip (fun _ _ h => by rw [regime0Sites_agree (sysEq_of_agree h)]) <|
      .peek (fun _ _ h => by unfold BigEnd.bigEnd0; rw [sctlr0_agree (sysEq_of_agree h)]) fun _ =>
          hk _

theorem st64Prog_reads (Rn Rt : BitVec 5) (tc : Bool) {store : BitVec 64 → BitVec 512 →
    AccessDescriptor → Prog}
    (hs : ∀ a d acc, (store a d acc).Reads ldstReads) : (st64Prog Rn Rt tc store).Reads ldstReads :=
  .choose fun d0 => .bump <| .bump <| accLS64Prog_reads _ _ fun _ =>
    RangeTransfer.program_property (fun p => p.Reads ldstReads) 8 _ d0 _
      (fun i _ _ hk => st64Lower_reads _ i _ hk) fun _ => baseProg_reads Rn fun _ => hs _ _ _

theorem st64bProg_reads (Rn Rt : BitVec 5) (tc : Bool) : (st64bProg Rn Rt tc).Reads ls64Reads :=
  ls64Check_reads <| UserView.Prog.Reads.mono ldst_sub_ls64 <|
    st64Prog_reads Rn Rt tc fun _ _ _ => .call (fun _ _ _ => rfl) fun _ => speTail_reads

theorem st64Lower_fx (Rt : BitVec 5) (i : Nat) (data : BitVec 512) {k : BitVec 512 → Prog}
    (hk : ∀ v, FxL (k v)) : FxL (st64Lower Rt i data k) :=
  ⟨.peek fun _ => .bump <| .skip <| .peek fun _ => (hk _).w,
   .peek fun _ => .bump <| .skip <| .peek fun _ => (hk _).c,
   .peek fun _ => .bump <| .skip <| .peek fun _ => (hk _).k⟩

theorem st64Prog_fx (Rn Rt : BitVec 5) (tc : Bool) {store : BitVec 64 → BitVec 512 →
    AccessDescriptor → Prog}
    (hs : ∀ a d acc, FxL (store a d acc)) : FxL (st64Prog Rn Rt tc store) := by
  have h : ∀ d0 acc, FxL (RangeTransfer.program 8 (st64Lower Rt) d0 fun data =>
      baseProg Rn fun addr => store addr data acc) := fun d0 acc =>
    RangeTransfer.program_property FxL 8 _ d0 _ (fun i _ _ hk => st64Lower_fx _ _ _ hk) fun _ =>
      baseProgL_fx Rn fun _ => hs _ _ _
  exact ⟨.choose fun _ => .bump <| .bump <| (accLS64Prog_fx _ _ fun _ => h _ _).w,
    .choose fun _ => .bump <| .bump <| (accLS64Prog_fx _ _ fun _ => h _ _).c,
    .choose (by decide) fun _ => .bump <| .bump <| (accLS64Prog_fx _ _ fun _ => h _ _).k⟩

theorem st64bProg_fx (Rn Rt : BitVec 5) (tc : Bool) : FxL (st64bProg Rn Rt tc) :=
  ls64Check_fx (st64Prog_fx _ _ _ fun _ _ _ =>
    ⟨.call fun _ => speTailL_fx.w, .call (fun _ => by simp [Call.kind, Mem.Call.kind, ls64Calls])
        fun _ => speTailL_fx.c,
     .call fun _ => speTailL_fx.k⟩)

end IsaWitness.Std.LdstKit
