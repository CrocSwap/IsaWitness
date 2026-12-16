/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.MemReadOkLeaves
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.TstateMdscr
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.MemReadP
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.MemSingleRead

/-!
# `CallFootprintOk.MemReadOk`: OK-path `memReadOkWrites` frame for `Mem_read` / `Mem_read__1`

Lifts `checkDebug_okInv` and the unconditional `cfg5Proj` / `tmProj` frames from `P1` through
`AArch64_TranslateAddress`, `AArch64_MemSingle_read__1`, `Mem_read__2`, `Mem_read`, and
`Mem_read__1`, and combines them with `CallFootprintFrames.memReadP_outside` to prove the OK-path
register frame for `memReadOkWrites` (i.e. `memCallWrites` minus the 5 `cfgLocs` overlaps:
`TSTATE`, `MDSCR_EL1`, `NUM_BREAKPOINTS`, `NUM_WATCHPOINTS`, `__num_ctx_breakpoints`) whenever the
3 debug-resource counts are `≠ -1`.
-/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.CallFootprintCore IsaWitness.Std.Mem.CallFootprintFrames
open IsaWitness.Std.Kit.Core.SuccessFrame

namespace IsaWitness.Std.Mem.CallFootprintOk
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

omit hMF in
theorem translate_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1)
    (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (sz : Int) :
    OkInv (DebugEq b₀ w₀ c₀) (AArch64_TranslateAddress va acc aligned sz) := by
  unfold AArch64_TranslateAddress
  ok_inv [fullTranslate_cfg5, gpc_cfg5, checkDebug_okInv hb hw hc,
    transRegime_dbg3, getTSI_dbg3, startTrans_dbg3, endTrans_dbg3,
    speStart_dbg3, speStop_dbg3, haveRME_dbg3, impdefBool_dbg3]

omit hMF in
theorem memSingleRead1_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1)
    (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (aligned ispair : Bool) :
    OkInv (DebugEq b₀ w₀ c₀) (AArch64_MemSingle_read__1 va sz acc aligned ispair) := by
  unfold AArch64_MemSingle_read__1
  ok_inv [translate_okInv hb hw hc, abort_cfg5, a32Abort_cfg5, takeExc_cfg5, failTx_cfg5,
    accessIsTagChecked_cfg5, checkTag_cfg5, tagCheckFault_cfg5, memHasTx_cfg5,
    speSampleLS_cfg5, physMemRead_cfg5, handleExtReadAbort_cfg5, alignFault_cfg5,
    haveLSE2_dbg3, haveMTE2_dbg3, haveTME_dbg3, allInAlignedQty_dbg3,
    undefPMRS_dbg3, constrainBool_dbg3, impdefBool_dbg3]

omit hMF in
theorem memSingleRead_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1)
    (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (aligned : Bool) :
    OkInv (DebugEq b₀ w₀ c₀) (AArch64_MemSingle_read va sz acc aligned) := by
  unfold AArch64_MemSingle_read
  ok_inv [memSingleRead1_okInv hb hw hc]

omit hMF in
theorem memRead2_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1)
    (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (ispair hi : Bool) :
    OkInv (DebugEq b₀ w₀ c₀) (Mem_read__2 va sz acc ispair hi) := by
  unfold Mem_read__2
  ok_inv [memSingleRead1_okInv hb hw hc, memSingleRead_okInv hb hw hc,
    abort_cfg5, alignFault_cfg5, bigEndian_cfg5, unalignedFaults_cfg5,
    haveLSE2_dbg3, allInAlignedQty_dbg3, undefConstraint_dbg3]

omit hMF in
theorem memRead_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1)
    (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) :
    OkInv (DebugEq b₀ w₀ c₀) (Mem_read va sz acc) := by
  unfold Mem_read
  ok_inv [memRead2_okInv hb hw hc]

omit hMF in
theorem memReadP_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1)
    (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (ispair : Bool) :
    OkInv (DebugEq b₀ w₀ c₀) (Mem_read__1 va sz acc ispair) := by
  unfold Mem_read__1
  ok_inv [memRead2_okInv hb hw hc]

omit hMF in
/-- Explicit OK-path register footprint for `Mem_read` / `Mem_read__1`: `memCallWrites` with the 5
`cfgLocs` overlaps (`TSTATE`, `MDSCR_EL1`, `NUM_BREAKPOINTS`, `NUM_WATCHPOINTS`,
`__num_ctx_breakpoints`) removed. Retains `EDSCR`, `DLR_EL0`, `DSPSR_EL0` for halting paths. -/
def memReadOkWrites : List Loc :=
  memCallWrites.filter (fun l =>
    l != .field .TSTATE &&
    l != .bBitVec_64 .MDSCR_EL1 &&
    l != .bInt .NUM_BREAKPOINTS &&
    l != .bInt .NUM_WATCHPOINTS &&
    l != .bInt .«__num_ctx_breakpoints»)

omit hMF in
private theorem avoids_memCallWrites_or_cfg5 (l : Loc)
    (havoid : ∀ x ∈ memReadOkWrites, x.overlaps l = false) :
    (∀ x ∈ memCallWrites, x.overlaps l = false) ∨
    l = .field .TSTATE ∨ l = .bBitVec_64 .MDSCR_EL1 ∨
    l = .bInt .NUM_BREAKPOINTS ∨ l = .bInt .NUM_WATCHPOINTS ∨
    l = .bInt .«__num_ctx_breakpoints» := by
  by_cases h1 : l = .field .TSTATE
  · exact Or.inr (Or.inl h1)
  by_cases h2 : l = .bBitVec_64 .MDSCR_EL1
  · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : l = .bInt .NUM_BREAKPOINTS
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  by_cases h4 : l = .bInt .NUM_WATCHPOINTS
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  by_cases h5 : l = .bInt .«__num_ctx_breakpoints»
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))
  left
  intro x hx
  by_cases hkeep : (x != .field .TSTATE && x != .bBitVec_64 .MDSCR_EL1 &&
      x != .bInt .NUM_BREAKPOINTS && x != .bInt .NUM_WATCHPOINTS &&
      x != .bInt .«__num_ctx_breakpoints») = true
  · exact havoid x (List.mem_filter.mpr ⟨hx, hkeep⟩)
  · simp only [Bool.and_eq_true, bne_iff_ne, not_and, Classical.not_not] at hkeep
    have hcases : x = .field .TSTATE ∨ x = .bBitVec_64 .MDSCR_EL1 ∨
        x = .bInt .NUM_BREAKPOINTS ∨ x = .bInt .NUM_WATCHPOINTS ∨
        x = .bInt .«__num_ctx_breakpoints» := by
      by_cases e1 : x = .field .TSTATE
      · exact Or.inl e1
      by_cases e2 : x = .bBitVec_64 .MDSCR_EL1
      · exact Or.inr (Or.inl e2)
      by_cases e3 : x = .bInt .NUM_BREAKPOINTS
      · exact Or.inr (Or.inr (Or.inl e3))
      by_cases e4 : x = .bInt .NUM_WATCHPOINTS
      · exact Or.inr (Or.inr (Or.inr (Or.inl e4)))
      exact Or.inr (Or.inr (Or.inr (Or.inr (hkeep ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩))))
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
      cases l <;> simp [Loc.overlaps] <;> intro he <;> subst he <;>
      first | exact h1 rfl | exact h2 rfl | exact h3 rfl | exact h4 rfl | exact h5 rfl

omit hMF in
private theorem agree_of_outside_tm_dbg3 {s t : State}
    (hout : memOutside t = memOutside s)
    (htm : tmProj t = tmProj s)
    (hdbg : dbg3Proj t = dbg3Proj s)
    (l : Loc) (havoid : ∀ x ∈ memReadOkWrites, x.overlaps l = false) :
    Agree [l] s.regs t.regs := by
  rcases avoids_memCallWrites_or_cfg5 l havoid with hall | rfl | rfl | rfl | rfl | rfl
  · intro l' hl'
    simp only [List.mem_singleton] at hl'; subst hl'
    have hcopy : l'.copy t.regs default = l'.copy s.regs default := congrFun hout ⟨l', hall⟩
    calc l'.copy s.regs t.regs
        = l'.copy (l'.copy s.regs default) t.regs :=
            (IsaWitness.Std.UserView.LocAlg.copy_src l' s.regs default _).symm
      _ = l'.copy (l'.copy t.regs default) t.regs := by rw [hcopy]
      _ = l'.copy t.regs t.regs := IsaWitness.Std.UserView.LocAlg.copy_src l' _ default _
      _ = t.regs := IsaWitness.Std.UserView.LocAlg.copy_self l' _
  · intro l' hl'
    simp only [List.mem_singleton] at hl'; subst hl'
    have h1 : t.regs.TSTATE = s.regs.TSTATE := congrArg Prod.fst htm
    simp only [Loc.copy, ← h1]
  · intro l' hl'
    simp only [List.mem_singleton] at hl'; subst hl'
    have h1 : t.regs.bank_BitVec_64 .MDSCR_EL1 = s.regs.bank_BitVec_64 .MDSCR_EL1 :=
      congrArg Prod.snd htm
    simp only [Loc.copy, ← h1]
    have hs : t.regs.bank_BitVec_64.set .MDSCR_EL1 (t.regs.bank_BitVec_64 .MDSCR_EL1) =
        t.regs.bank_BitVec_64 := by
      funext k; by_cases hk : k = .MDSCR_EL1 <;> simp [RegMap.set, hk]
    rw [hs]
  · intro l' hl'
    simp only [List.mem_singleton] at hl'; subst hl'
    have h1 : t.regs.bank_Int .NUM_BREAKPOINTS = s.regs.bank_Int .NUM_BREAKPOINTS :=
      congrArg Prod.fst hdbg
    simp only [Loc.copy, ← h1]
    have hs : t.regs.bank_Int.set .NUM_BREAKPOINTS (t.regs.bank_Int .NUM_BREAKPOINTS) =
        t.regs.bank_Int := by
      funext k; by_cases hk : k = .NUM_BREAKPOINTS <;> simp [RegMap.set, hk]
    rw [hs]
  · intro l' hl'
    simp only [List.mem_singleton] at hl'; subst hl'
    have h1 : t.regs.bank_Int .NUM_WATCHPOINTS = s.regs.bank_Int .NUM_WATCHPOINTS :=
      congrArg (fun p => p.2.1) hdbg
    simp only [Loc.copy, ← h1]
    have hs : t.regs.bank_Int.set .NUM_WATCHPOINTS (t.regs.bank_Int .NUM_WATCHPOINTS) =
        t.regs.bank_Int := by
      funext k; by_cases hk : k = .NUM_WATCHPOINTS <;> simp [RegMap.set, hk]
    rw [hs]
  · intro l' hl'
    simp only [List.mem_singleton] at hl'; subst hl'
    have h1 : t.regs.bank_Int .«__num_ctx_breakpoints» =
        s.regs.bank_Int .«__num_ctx_breakpoints» := congrArg (fun p => p.2.2) hdbg
    simp only [Loc.copy, ← h1]
    have hs : t.regs.bank_Int.set .«__num_ctx_breakpoints»
        (t.regs.bank_Int .«__num_ctx_breakpoints») = t.regs.bank_Int := by
      funext k; by_cases hk : k = .«__num_ctx_breakpoints» <;> simp [RegMap.set, hk]
    rw [hs]

/-- OK-path register frame for `Mem_read__1` (`readP`) with footprint `memReadOkWrites` under
debug-count initialization (`NUM_BREAKPOINTS ≠ -1`, `NUM_WATCHPOINTS ≠ -1`,
`__num_ctx_breakpoints ≠ -1`). -/
theorem memReadP_ok_agree (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (ispair : Bool)
    (s t : State) (v : BitVec (sz * 8))
    (hbp : s.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hwp : s.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hcb : s.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (hok : Mem_read__1 va sz acc ispair s = .ok v t)
    (l : Loc) (havoid : ∀ x ∈ memReadOkWrites, x.overlaps l = false) :
    Agree [l] s.regs t.regs :=
  agree_of_outside_tm_dbg3
    (Kit.Core.ObservationFrame.success_projection memOutside _
      (memReadP_outside va sz acc ispair) s t v hok)
    (memReadP_tm va sz acc ispair s v t hok)
    (memReadP_okInv hbp hwp hcb va sz acc ispair s v t rfl hok)
    l havoid

/-- OK-path register frame for `Mem_read` (`read`) with footprint `memReadOkWrites` under
debug-count initialization (`NUM_BREAKPOINTS ≠ -1`, `NUM_WATCHPOINTS ≠ -1`,
`__num_ctx_breakpoints ≠ -1`). -/
theorem memRead_ok_agree (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (s t : State) (v : BitVec (sz * 8))
    (hbp : s.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hwp : s.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hcb : s.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (hok : Mem_read va sz acc s = .ok v t)
    (l : Loc) (havoid : ∀ x ∈ memReadOkWrites, x.overlaps l = false) :
    Agree [l] s.regs t.regs := by
  have hout : memOutside t = memOutside s := by
    have h1 : Mem_read__1 va sz acc false s = .ok v t := by
      unfold Mem_read at hok
      unfold Mem_read__1
      cases hsz : ((((sz == 1) || (sz == 2)) || (sz == 4)) || (sz == 8)) || (sz == 16)
      · simp only [ArmFull.assert, PreSail.assert, hsz, Bool.false_eq_true, ↓reduceIte,
          bind, EStateM.bind] at hok; cases hok
      · simp only [ArmFull.assert, PreSail.assert, hsz, ↓reduceIte, bind, EStateM.bind,
          pure, EStateM.pure] at hok ⊢
        exact hok
    exact Kit.Core.ObservationFrame.success_projection memOutside _
      (memReadP_outside va sz acc false) s t v h1
  exact agree_of_outside_tm_dbg3 hout
    (memRead_tm va sz acc s v t hok)
    (memRead_okInv hbp hwp hcb va sz acc s v t rfl hok)
    l havoid

end IsaWitness.Std.Mem.CallFootprintOk
