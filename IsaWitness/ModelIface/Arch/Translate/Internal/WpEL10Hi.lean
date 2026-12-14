module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.WpProj

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Translate
namespace IsaWitness.Std.Translate.Proof

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
/-- `AArch64_GetS1TTWParams` (EL1&0, upper VA half) computes the same walk parameters (`wpProj`) in
any two runs from
the same registers, when the selected granule field is a valid encoding of a granule the model
implements: its oracle
draws are dead. -/
theorem WpEL10Hi_det (va : BitVec 64) (s0 : State) (tg : TGx)
    (hva : (AArch64_GetVARange va == VARange.VARange_LOWER) = false)
    (hdec : decodeTG1 (_get_TCR_EL1_Type_TG1 (Register.TCR_EL1.get s0.regs)) = some tg)
    (hEL2 : EvalTo (EL2Enabled ()) s0 false)
    (hHas : EvalTo (AArch64_HaveS1TG tg) s0 true) :
    DetH (AArch64_GetS1TTWParams .Regime_EL10 .SS_NonSecure va)
      (AArch64_GetS1TTWParams .Regime_EL10 .SS_NonSecure va) s0 (fun a b => wpProj a = wpProj b) :=
        by
    unfold AArch64_GetS1TTWParams
    refine DetH.bind (Q := fun _ _ => True) ?_ (fun _ _ _ => ?_)
    · det_tac
    · unfold AArch64_S1TTWParamsEL10
      refine DetH.bind (Q := fun _ _ => True) ?_ (fun v0 v0' h0 => ?_)
      · det_tac
      refine DetH.bind (Q := Eq) ?_ (fun v1 v1' h1 => ?_)
      · det_tac
      subst h1
      refine DetH.bind (Q := fun a b => a.d128 = b.d128) ?_ (fun v2 v2' h2 => ?_)
      · det_tac
      have e2_d128 := h2
      refine DetH.bind (Q := fun a b => a.d128 = b.d128 ∧ a.e0pd = b.e0pd ∧ a.hpd = b.hpd ∧
          a.mtx = b.mtx ∧ a.tbi = b.tbi ∧ a.tbid = b.tbid ∧ a.tgx = b.tgx ∧
          a.txsz = b.txsz) ?_ (fun v3 v3' h3 => ?_)
      · -- Only the granule selection depends on the concrete decode.
        unfold decodeTG1 at hdec
        split at hdec <;> (try simp only [Option.some.injEq, reduceCtorEq] at hdec) <;> subst hdec
        all_goals
          (try simp only [← e2_d128]) <;> det_tac <;> (try simp only [← e2_d128, and_self])
      obtain ⟨e3_d128, e3_e0pd, e3_hpd, e3_mtx, e3_tbi, e3_tbid, e3_tgx, e3_txsz⟩ := h3
      refine DetH.bind (Q := Eq) ?_ (fun v4 v4' h4 => ?_)
      · (try simp only [← e3_d128, ← e3_e0pd, ← e3_hpd, ← e3_mtx, ← e3_tbi, ← e3_tbid, ← e3_tgx,
          ← e3_txsz]) <;> det_tac <;> (try simp only [← e3_d128, ← e3_e0pd, ← e3_hpd, ← e3_mtx,
          ← e3_tbi, ← e3_tbid, ← e3_tgx, ← e3_txsz, and_self])
      subst h4
      refine DetH.bind (Q := Eq) ?_ (fun v6 v6' h6 => ?_)
      · (try simp only [← e3_d128, ← e3_e0pd, ← e3_hpd, ← e3_mtx, ← e3_tbi, ← e3_tbid, ← e3_tgx,
          ← e3_txsz]) <;> det_tac <;> (try simp only [← e3_d128, ← e3_e0pd, ← e3_hpd, ← e3_mtx,
          ← e3_tbi, ← e3_tbid, ← e3_tgx, ← e3_txsz, and_self])
      subst h6
      refine DetH.bind (Q := fun a b => a.d128 = b.d128 ∧ a.e0pd = b.e0pd ∧ a.hpd = b.hpd ∧
          a.mair = b.mair ∧ a.mtx = b.mtx ∧ a.tbi = b.tbi ∧ a.tbid = b.tbid ∧ a.tgx = b.tgx ∧
          a.txsz = b.txsz) ?_ (fun v7 v7' h7 => ?_)
      · (try simp only [← e3_d128, ← e3_e0pd, ← e3_hpd, ← e3_mtx, ← e3_tbi, ← e3_tbid, ← e3_tgx,
          ← e3_txsz]) <;> det_tac <;> (try simp only [← e3_d128, ← e3_e0pd, ← e3_hpd, ← e3_mtx,
          ← e3_tbi, ← e3_tbid, ← e3_tgx, ← e3_txsz, and_self])
      obtain ⟨e7_d128, e7_e0pd, e7_hpd, e7_mair, e7_mtx, e7_tbi, e7_tbid, e7_tgx, e7_txsz⟩ := h7
      refine DetH.bind (Q := Eq) ?_ (fun v8 v8' h8 => ?_)
      · (try simp only [← e7_d128, ← e7_e0pd, ← e7_hpd, ← e7_mair, ← e7_mtx, ← e7_tbi, ← e7_tbid,
          ← e7_tgx, ← e7_txsz]) <;> det_tac <;> (try simp only [← e7_d128, ← e7_e0pd, ← e7_hpd,
          ← e7_mair, ← e7_mtx, ← e7_tbi, ← e7_tbid, ← e7_tgx, ← e7_txsz, and_self])
      subst h8
      refine DetH.bind (Q := Eq) ?_ (fun v9 v9' h9 => ?_)
      · (try simp only [← e7_d128, ← e7_e0pd, ← e7_hpd, ← e7_mair, ← e7_mtx, ← e7_tbi, ← e7_tbid,
          ← e7_tgx, ← e7_txsz]) <;> det_tac <;> (try simp only [← e7_d128, ← e7_e0pd, ← e7_hpd,
          ← e7_mair, ← e7_mtx, ← e7_tbi, ← e7_tbid, ← e7_tgx, ← e7_txsz, and_self])
      subst h9
      refine DetH.bind (Q := Eq) ?_ (fun v11 v11' h11 => ?_)
      · (try simp only [← e7_d128, ← e7_e0pd, ← e7_hpd, ← e7_mair, ← e7_mtx, ← e7_tbi, ← e7_tbid,
          ← e7_tgx, ← e7_txsz]) <;> det_tac <;> (try simp only [← e7_d128, ← e7_e0pd, ← e7_hpd,
          ← e7_mair, ← e7_mtx, ← e7_tbi, ← e7_tbid, ← e7_tgx, ← e7_txsz, and_self])
      subst h11
      refine DetH.bind (Q := Eq) ?_ (fun v13 v13' h13 => ?_)
      · (try simp only [← e7_d128, ← e7_e0pd, ← e7_hpd, ← e7_mair, ← e7_mtx, ← e7_tbi, ← e7_tbid,
          ← e7_tgx, ← e7_txsz]) <;> det_tac <;> (try simp only [← e7_d128, ← e7_e0pd, ← e7_hpd,
          ← e7_mair, ← e7_mtx, ← e7_tbi, ← e7_tbid, ← e7_tgx, ← e7_txsz, and_self])
      subst h13
      refine DetH.bind (Q := Eq) ?_ (fun v15 v15' h15 => ?_)
      · (try simp only [← e7_d128, ← e7_e0pd, ← e7_hpd, ← e7_mair, ← e7_mtx, ← e7_tbi, ← e7_tbid,
          ← e7_tgx, ← e7_txsz]) <;> det_tac <;> (try simp only [← e7_d128, ← e7_e0pd, ← e7_hpd,
          ← e7_mair, ← e7_mtx, ← e7_tbi, ← e7_tbid, ← e7_tgx, ← e7_txsz, and_self])
      subst h15
      refine DetH.bind (Q := Eq) ?_ (fun v17 v17' h17 => ?_)
      · (try simp only [← e7_d128, ← e7_e0pd, ← e7_hpd, ← e7_mair, ← e7_mtx, ← e7_tbi, ← e7_tbid,
          ← e7_tgx, ← e7_txsz]) <;> det_tac <;> (try simp only [← e7_d128, ← e7_e0pd, ← e7_hpd,
          ← e7_mair, ← e7_mtx, ← e7_tbi, ← e7_tbid, ← e7_tgx, ← e7_txsz, and_self])
      subst h17
      refine DetH.bind (Q := fun a b => a.aie = b.aie ∧ a.d128 = b.d128 ∧ a.e0pd = b.e0pd ∧
          a.ee = b.ee ∧ a.hpd = b.hpd ∧ a.mair = b.mair ∧ a.mtx = b.mtx ∧ a.ps = b.ps ∧
          a.tbi = b.tbi ∧ a.tbid = b.tbid ∧ a.tgx = b.tgx ∧ a.txsz = b.txsz ∧
          a.wxn = b.wxn) ?_ (fun v18 v18' h18 => ?_)
      · (try simp only [← e7_d128, ← e7_e0pd, ← e7_hpd, ← e7_mair, ← e7_mtx, ← e7_tbi, ← e7_tbid,
          ← e7_tgx, ← e7_txsz]) <;> det_tac <;> (try simp only [← e7_d128, ← e7_e0pd, ← e7_hpd,
          ← e7_mair, ← e7_mtx, ← e7_tbi, ← e7_tbid, ← e7_tgx, ← e7_txsz, and_self])
      obtain ⟨e18_aie, e18_d128, e18_e0pd, e18_ee, e18_hpd, e18_mair, e18_mtx, e18_ps, e18_tbi,
          e18_tbid, e18_tgx, e18_txsz, e18_wxn⟩ := h18
      refine DetH.bindVal hEL2 hEL2 ?_
      refine DetH.bind (Q := fun a b => a.aie = b.aie ∧ a.d128 = b.d128 ∧ a.e0pd = b.e0pd ∧
          a.ee = b.ee ∧ a.hpd = b.hpd ∧ a.mair = b.mair ∧ a.mtx = b.mtx ∧ a.ps = b.ps ∧
          a.tbi = b.tbi ∧ a.tbid = b.tbid ∧ a.tgx = b.tgx ∧ a.txsz = b.txsz ∧
          a.wxn = b.wxn) ?_ (fun v20 v20' h20 => ?_)
      · (try simp only [← e18_aie, ← e18_d128, ← e18_e0pd, ← e18_ee, ← e18_hpd, ← e18_mair,
          ← e18_mtx, ← e18_ps, ← e18_tbi, ← e18_tbid, ← e18_tgx, ← e18_txsz, ← e18_wxn]) <;>
          det_tac <;> (try simp only [← e18_aie, ← e18_d128, ← e18_e0pd, ← e18_ee, ← e18_hpd,
          ← e18_mair, ← e18_mtx, ← e18_ps, ← e18_tbi, ← e18_tbid, ← e18_tgx, ← e18_txsz, ← e18_wxn,
          and_self])
      obtain ⟨e20_aie, e20_d128, e20_e0pd, e20_ee, e20_hpd, e20_mair, e20_mtx, e20_ps, e20_tbi,
          e20_tbid, e20_tgx, e20_txsz, e20_wxn⟩ := h20
      refine DetH.bind (Q := Eq) ?_ (fun v21 v21' h21 => ?_)
      · (try simp only [← e20_aie, ← e20_d128, ← e20_e0pd, ← e20_ee, ← e20_hpd, ← e20_mair,
          ← e20_mtx, ← e20_ps, ← e20_tbi, ← e20_tbid, ← e20_tgx, ← e20_txsz, ← e20_wxn]) <;>
          det_tac <;> (try simp only [← e20_aie, ← e20_d128, ← e20_e0pd, ← e20_ee, ← e20_hpd,
          ← e20_mair, ← e20_mtx, ← e20_ps, ← e20_tbi, ← e20_tbid, ← e20_tgx, ← e20_txsz, ← e20_wxn,
          and_self])
      subst h21
      refine DetH.bind (Q := fun a b => a.aie = b.aie ∧ a.d128 = b.d128 ∧ a.e0pd = b.e0pd ∧
          a.ee = b.ee ∧ a.hpd = b.hpd ∧ a.mair = b.mair ∧ a.mtx = b.mtx ∧ a.ps = b.ps ∧
          a.tbi = b.tbi ∧ a.tbid = b.tbid ∧ a.tgx = b.tgx ∧ a.txsz = b.txsz ∧
          a.wxn = b.wxn) ?_ (fun v22 v22' h22 => ?_)
      · (try simp only [← e20_aie, ← e20_d128, ← e20_e0pd, ← e20_ee, ← e20_hpd, ← e20_mair,
          ← e20_mtx, ← e20_ps, ← e20_tbi, ← e20_tbid, ← e20_tgx, ← e20_txsz, ← e20_wxn]) <;>
          det_tac <;> (try simp only [← e20_aie, ← e20_d128, ← e20_e0pd, ← e20_ee, ← e20_hpd,
          ← e20_mair, ← e20_mtx, ← e20_ps, ← e20_tbi, ← e20_tbid, ← e20_tgx, ← e20_txsz, ← e20_wxn,
          and_self])
      obtain ⟨e22_aie, e22_d128, e22_e0pd, e22_ee, e22_hpd, e22_mair, e22_mtx, e22_ps, e22_tbi,
          e22_tbid, e22_tgx, e22_txsz, e22_wxn⟩ := h22
      refine DetH.bindVal hEL2 hEL2 ?_
      refine DetH.bind (Q := fun a b => a.aie = b.aie ∧ a.d128 = b.d128 ∧ a.e0pd = b.e0pd ∧
          a.ee = b.ee ∧ a.hpd = b.hpd ∧ a.mair = b.mair ∧ a.mtx = b.mtx ∧ a.nv1 = b.nv1 ∧
          a.ps = b.ps ∧ a.tbi = b.tbi ∧ a.tbid = b.tbid ∧ a.tgx = b.tgx ∧ a.txsz = b.txsz ∧
          a.wxn = b.wxn) ?_ (fun v24 v24' h24 => ?_)
      · (try simp only [← e22_aie, ← e22_d128, ← e22_e0pd, ← e22_ee, ← e22_hpd, ← e22_mair,
          ← e22_mtx, ← e22_ps, ← e22_tbi, ← e22_tbid, ← e22_tgx, ← e22_txsz, ← e22_wxn]) <;>
          det_tac <;> (try simp only [← e22_aie, ← e22_d128, ← e22_e0pd, ← e22_ee, ← e22_hpd,
          ← e22_mair, ← e22_mtx, ← e22_ps, ← e22_tbi, ← e22_tbid, ← e22_tgx, ← e22_txsz, ← e22_wxn,
          and_self])
      obtain ⟨e24_aie, e24_d128, e24_e0pd, e24_ee, e24_hpd, e24_mair, e24_mtx, e24_nv1, e24_ps,
          e24_tbi, e24_tbid, e24_tgx, e24_txsz, e24_wxn⟩ := h24
      refine DetH.bind (Q := Eq) ?_ (fun v25 v25' h25 => ?_)
      · (try simp only [← e24_aie, ← e24_d128, ← e24_e0pd, ← e24_ee, ← e24_hpd, ← e24_mair,
          ← e24_mtx, ← e24_nv1, ← e24_ps, ← e24_tbi, ← e24_tbid, ← e24_tgx, ← e24_txsz,
          ← e24_wxn]) <;> det_tac <;> (try simp only [← e24_aie, ← e24_d128, ← e24_e0pd, ← e24_ee,
          ← e24_hpd, ← e24_mair, ← e24_mtx, ← e24_nv1, ← e24_ps, ← e24_tbi, ← e24_tbid, ← e24_tgx,
          ← e24_txsz, ← e24_wxn, and_self])
      subst h25
      refine DetH.bind (Q := Eq) ?_ (fun v26 v26' h26 => ?_)
      · (try simp only [← e24_aie, ← e24_d128, ← e24_e0pd, ← e24_ee, ← e24_hpd, ← e24_mair,
          ← e24_mtx, ← e24_nv1, ← e24_ps, ← e24_tbi, ← e24_tbid, ← e24_tgx, ← e24_txsz,
          ← e24_wxn]) <;> det_tac <;> (try simp only [← e24_aie, ← e24_d128, ← e24_e0pd, ← e24_ee,
          ← e24_hpd, ← e24_mair, ← e24_mtx, ← e24_nv1, ← e24_ps, ← e24_tbi, ← e24_tbid, ← e24_tgx,
          ← e24_txsz, ← e24_wxn, and_self])
      subst h26
      refine DetH.bind (Q := Eq) ?_ (fun v28 v28' h28 => ?_)
      · (try simp only [← e24_aie, ← e24_d128, ← e24_e0pd, ← e24_ee, ← e24_hpd, ← e24_mair,
          ← e24_mtx, ← e24_nv1, ← e24_ps, ← e24_tbi, ← e24_tbid, ← e24_tgx, ← e24_txsz,
          ← e24_wxn]) <;> det_tac <;> (try simp only [← e24_aie, ← e24_d128, ← e24_e0pd, ← e24_ee,
          ← e24_hpd, ← e24_mair, ← e24_mtx, ← e24_nv1, ← e24_ps, ← e24_tbi, ← e24_tbid, ← e24_tgx,
          ← e24_txsz, ← e24_wxn, and_self])
      subst h28
      refine DetH.bind (Q := Eq) ?_ (fun v29 v29' h29 => ?_)
      · (try simp only [← e24_aie, ← e24_d128, ← e24_e0pd, ← e24_ee, ← e24_hpd, ← e24_mair,
          ← e24_mtx, ← e24_nv1, ← e24_ps, ← e24_tbi, ← e24_tbid, ← e24_tgx, ← e24_txsz,
          ← e24_wxn]) <;> det_tac <;> (try simp only [← e24_aie, ← e24_d128, ← e24_e0pd, ← e24_ee,
          ← e24_hpd, ← e24_mair, ← e24_mtx, ← e24_nv1, ← e24_ps, ← e24_tbi, ← e24_tbid, ← e24_tgx,
          ← e24_txsz, ← e24_wxn, and_self])
      subst h29
      refine DetH.bind (Q := Eq) ?_ (fun v31 v31' h31 => ?_)
      · (try simp only [← e24_aie, ← e24_d128, ← e24_e0pd, ← e24_ee, ← e24_hpd, ← e24_mair,
          ← e24_mtx, ← e24_nv1, ← e24_ps, ← e24_tbi, ← e24_tbid, ← e24_tgx, ← e24_txsz,
          ← e24_wxn]) <;> det_tac <;> (try simp only [← e24_aie, ← e24_d128, ← e24_e0pd, ← e24_ee,
          ← e24_hpd, ← e24_mair, ← e24_mtx, ← e24_nv1, ← e24_ps, ← e24_tbi, ← e24_tbid, ← e24_tgx,
          ← e24_txsz, ← e24_wxn, and_self])
      subst h31
      refine DetH.bind (Q := Eq) ?_ (fun v32 v32' h32 => ?_)
      · (try simp only [← e24_aie, ← e24_d128, ← e24_e0pd, ← e24_ee, ← e24_hpd, ← e24_mair,
          ← e24_mtx, ← e24_nv1, ← e24_ps, ← e24_tbi, ← e24_tbid, ← e24_tgx, ← e24_txsz,
          ← e24_wxn]) <;> det_tac <;> (try simp only [← e24_aie, ← e24_d128, ← e24_e0pd, ← e24_ee,
          ← e24_hpd, ← e24_mair, ← e24_mtx, ← e24_nv1, ← e24_ps, ← e24_tbi, ← e24_tbid, ← e24_tgx,
          ← e24_txsz, ← e24_wxn, and_self])
      subst h32
      refine DetH.bind (Q := Eq) ?_ (fun v34 v34' h34 => ?_)
      · (try simp only [← e24_aie, ← e24_d128, ← e24_e0pd, ← e24_ee, ← e24_hpd, ← e24_mair,
          ← e24_mtx, ← e24_nv1, ← e24_ps, ← e24_tbi, ← e24_tbid, ← e24_tgx, ← e24_txsz,
          ← e24_wxn]) <;> det_tac <;> (try simp only [← e24_aie, ← e24_d128, ← e24_e0pd, ← e24_ee,
          ← e24_hpd, ← e24_mair, ← e24_mtx, ← e24_nv1, ← e24_ps, ← e24_tbi, ← e24_tbid, ← e24_tgx,
          ← e24_txsz, ← e24_wxn, and_self])
      subst h34
      refine DetH.bind (Q := fun a b => a.aie = b.aie ∧ a.d128 = b.d128 ∧ a.ds = b.ds ∧
          a.e0pd = b.e0pd ∧ a.ee = b.ee ∧ a.ha = b.ha ∧ a.hd = b.hd ∧ a.hpd = b.hpd ∧
          a.mair = b.mair ∧ a.mtx = b.mtx ∧ a.nv1 = b.nv1 ∧ a.ps = b.ps ∧ a.tbi = b.tbi ∧
          a.tbid = b.tbid ∧ a.tgx = b.tgx ∧ a.txsz = b.txsz ∧
          a.wxn = b.wxn) ?_ (fun v35 v35' h35 => ?_)
      · (try simp only [← e24_aie, ← e24_d128, ← e24_e0pd, ← e24_ee, ← e24_hpd, ← e24_mair,
          ← e24_mtx, ← e24_nv1, ← e24_ps, ← e24_tbi, ← e24_tbid, ← e24_tgx, ← e24_txsz,
          ← e24_wxn]) <;> det_tac <;> (try simp only [← e24_aie, ← e24_d128, ← e24_e0pd, ← e24_ee,
          ← e24_hpd, ← e24_mair, ← e24_mtx, ← e24_nv1, ← e24_ps, ← e24_tbi, ← e24_tbid, ← e24_tgx,
          ← e24_txsz, ← e24_wxn, and_self])
      obtain ⟨e35_aie, e35_d128, e35_ds, e35_e0pd, e35_ee, e35_ha, e35_hd, e35_hpd, e35_mair,
          e35_mtx, e35_nv1, e35_ps, e35_tbi, e35_tbid, e35_tgx, e35_txsz, e35_wxn⟩ := h35
      refine DetH.bind (Q := fun a b => a.aie = b.aie ∧ a.d128 = b.d128 ∧ a.ds = b.ds ∧
          a.e0pd = b.e0pd ∧ a.ee = b.ee ∧ a.ha = b.ha ∧ a.hd = b.hd ∧ a.hpd = b.hpd ∧
          a.mair = b.mair ∧ a.mtx = b.mtx ∧ a.nv1 = b.nv1 ∧ a.pie = b.pie ∧ a.ps = b.ps ∧
          a.tbi = b.tbi ∧ a.tbid = b.tbid ∧ a.tgx = b.tgx ∧ a.txsz = b.txsz ∧
          a.wxn = b.wxn) ?_ (fun v36 v36' h36 => ?_)
      · (try simp only [← e35_aie, ← e35_d128, ← e35_ds, ← e35_e0pd, ← e35_ee, ← e35_ha, ← e35_hd,
          ← e35_hpd, ← e35_mair, ← e35_mtx, ← e35_nv1, ← e35_ps, ← e35_tbi, ← e35_tbid, ← e35_tgx,
          ← e35_txsz, ← e35_wxn]) <;> det_tac <;> (try simp only [← e35_aie, ← e35_d128, ← e35_ds,
          ← e35_e0pd, ← e35_ee, ← e35_ha, ← e35_hd, ← e35_hpd, ← e35_mair, ← e35_mtx, ← e35_nv1,
          ← e35_ps, ← e35_tbi, ← e35_tbid, ← e35_tgx, ← e35_txsz, ← e35_wxn, and_self])
      obtain ⟨e36_aie, e36_d128, e36_ds, e36_e0pd, e36_ee, e36_ha, e36_hd, e36_hpd, e36_mair,
          e36_mtx, e36_nv1, e36_pie, e36_ps, e36_tbi, e36_tbid, e36_tgx, e36_txsz, e36_wxn⟩ := h36
      refine DetH.bind (Q := Eq) ?_ (fun v37 v37' h37 => ?_)
      · (try simp only [← e36_aie, ← e36_d128, ← e36_ds, ← e36_e0pd, ← e36_ee, ← e36_ha, ← e36_hd,
          ← e36_hpd, ← e36_mair, ← e36_mtx, ← e36_nv1, ← e36_pie, ← e36_ps, ← e36_tbi, ← e36_tbid,
          ← e36_tgx, ← e36_txsz, ← e36_wxn]) <;> det_tac <;> (try simp only [← e36_aie, ← e36_d128,
          ← e36_ds, ← e36_e0pd, ← e36_ee, ← e36_ha, ← e36_hd, ← e36_hpd, ← e36_mair, ← e36_mtx,
          ← e36_nv1, ← e36_pie, ← e36_ps, ← e36_tbi, ← e36_tbid, ← e36_tgx, ← e36_txsz, ← e36_wxn,
          and_self])
      subst h37
      refine DetH.bind (Q := fun a b => a.aie = b.aie ∧ a.d128 = b.d128 ∧ a.ds = b.ds ∧
          a.e0pd = b.e0pd ∧ a.ee = b.ee ∧ a.ha = b.ha ∧ a.hd = b.hd ∧ a.hpd = b.hpd ∧
          a.mair = b.mair ∧ a.mtx = b.mtx ∧ a.pie = b.pie ∧ a.ps = b.ps ∧ a.tbi = b.tbi ∧
          a.tbid = b.tbid ∧ a.tgx = b.tgx ∧ a.txsz = b.txsz ∧
          a.wxn = b.wxn) ?_ (fun v38 v38' h38 => ?_)
      · (try simp only [← e36_aie, ← e36_d128, ← e36_ds, ← e36_e0pd, ← e36_ee, ← e36_ha, ← e36_hd,
          ← e36_hpd, ← e36_mair, ← e36_mtx, ← e36_nv1, ← e36_pie, ← e36_ps, ← e36_tbi, ← e36_tbid,
          ← e36_tgx, ← e36_txsz, ← e36_wxn]) <;> det_tac <;> (try simp only [← e36_aie, ← e36_d128,
          ← e36_ds, ← e36_e0pd, ← e36_ee, ← e36_ha, ← e36_hd, ← e36_hpd, ← e36_mair, ← e36_mtx,
          ← e36_nv1, ← e36_pie, ← e36_ps, ← e36_tbi, ← e36_tbid, ← e36_tgx, ← e36_txsz, ← e36_wxn,
          and_self])
      obtain ⟨e38_aie, e38_d128, e38_ds, e38_e0pd, e38_ee, e38_ha, e38_hd, e38_hpd, e38_mair,
          e38_mtx, e38_pie, e38_ps, e38_tbi, e38_tbid, e38_tgx, e38_txsz, e38_wxn⟩ := h38
      refine DetH.bind (Q := Eq) ?_ (fun v39 v39' h39 => ?_)
      · (try simp only [← e38_aie, ← e38_d128, ← e38_ds, ← e38_e0pd, ← e38_ee, ← e38_ha, ← e38_hd,
          ← e38_hpd, ← e38_mair, ← e38_mtx, ← e38_pie, ← e38_ps, ← e38_tbi, ← e38_tbid, ← e38_tgx,
          ← e38_txsz, ← e38_wxn]) <;> det_tac <;> (try simp only [← e38_aie, ← e38_d128, ← e38_ds,
          ← e38_e0pd, ← e38_ee, ← e38_ha, ← e38_hd, ← e38_hpd, ← e38_mair, ← e38_mtx, ← e38_pie,
          ← e38_ps, ← e38_tbi, ← e38_tbid, ← e38_tgx, ← e38_txsz, ← e38_wxn, and_self])
      subst h39
      refine DetH.bind (Q := fun a b => a.aie = b.aie ∧ a.d128 = b.d128 ∧ a.ds = b.ds ∧
          a.e0pd = b.e0pd ∧ a.ee = b.ee ∧ a.ha = b.ha ∧ a.hd = b.hd ∧ a.hpd = b.hpd ∧
          a.mair = b.mair ∧ a.mtx = b.mtx ∧ a.pie = b.pie ∧ a.ps = b.ps ∧ a.tbi = b.tbi ∧
          a.tbid = b.tbid ∧ a.tgx = b.tgx ∧ a.txsz = b.txsz ∧
          a.wxn = b.wxn) ?_ (fun v40 v40' h40 => ?_)
      · (try simp only [← e38_aie, ← e38_d128, ← e38_ds, ← e38_e0pd, ← e38_ee, ← e38_ha, ← e38_hd,
          ← e38_hpd, ← e38_mair, ← e38_mtx, ← e38_pie, ← e38_ps, ← e38_tbi, ← e38_tbid, ← e38_tgx,
          ← e38_txsz, ← e38_wxn]) <;> det_tac <;> (try simp only [← e38_aie, ← e38_d128, ← e38_ds,
          ← e38_e0pd, ← e38_ee, ← e38_ha, ← e38_hd, ← e38_hpd, ← e38_mair, ← e38_mtx, ← e38_pie,
          ← e38_ps, ← e38_tbi, ← e38_tbid, ← e38_tgx, ← e38_txsz, ← e38_wxn, and_self])
      obtain ⟨e40_aie, e40_d128, e40_ds, e40_e0pd, e40_ee, e40_ha, e40_hd, e40_hpd, e40_mair,
          e40_mtx, e40_pie, e40_ps, e40_tbi, e40_tbid, e40_tgx, e40_txsz, e40_wxn⟩ := h40
      refine DetH.bind (Q := Eq) ?_ (fun v41 v41' h41 => ?_)
      · (try simp only [← e40_aie, ← e40_d128, ← e40_ds, ← e40_e0pd, ← e40_ee, ← e40_ha, ← e40_hd,
          ← e40_hpd, ← e40_mair, ← e40_mtx, ← e40_pie, ← e40_ps, ← e40_tbi, ← e40_tbid, ← e40_tgx,
          ← e40_txsz, ← e40_wxn]) <;> det_tac <;> (try simp only [← e40_aie, ← e40_d128, ← e40_ds,
          ← e40_e0pd, ← e40_ee, ← e40_ha, ← e40_hd, ← e40_hpd, ← e40_mair, ← e40_mtx, ← e40_pie,
          ← e40_ps, ← e40_tbi, ← e40_tbid, ← e40_tgx, ← e40_txsz, ← e40_wxn, and_self])
      subst h41
      refine DetH.bind (Q := fun a b => a.aie = b.aie ∧ a.d128 = b.d128 ∧ a.ds = b.ds ∧
          a.e0pd = b.e0pd ∧ a.ee = b.ee ∧ a.ha = b.ha ∧ a.hd = b.hd ∧ a.hpd = b.hpd ∧
          a.mair = b.mair ∧ a.mtx = b.mtx ∧ a.pie = b.pie ∧ a.pnch = b.pnch ∧ a.ps = b.ps ∧
          a.tbi = b.tbi ∧ a.tbid = b.tbid ∧ a.tgx = b.tgx ∧ a.txsz = b.txsz ∧
          a.wxn = b.wxn) ?_ (fun v42 v42' h42 => ?_)
      · (try simp only [← e40_aie, ← e40_d128, ← e40_ds, ← e40_e0pd, ← e40_ee, ← e40_ha, ← e40_hd,
          ← e40_hpd, ← e40_mair, ← e40_mtx, ← e40_pie, ← e40_ps, ← e40_tbi, ← e40_tbid, ← e40_tgx,
          ← e40_txsz, ← e40_wxn]) <;> det_tac <;> (try simp only [← e40_aie, ← e40_d128, ← e40_ds,
          ← e40_e0pd, ← e40_ee, ← e40_ha, ← e40_hd, ← e40_hpd, ← e40_mair, ← e40_mtx, ← e40_pie,
          ← e40_ps, ← e40_tbi, ← e40_tbid, ← e40_tgx, ← e40_txsz, ← e40_wxn, and_self])
      obtain ⟨e42_aie, e42_d128, e42_ds, e42_e0pd, e42_ee, e42_ha, e42_hd, e42_hpd, e42_mair,
          e42_mtx, e42_pie, e42_pnch, e42_ps, e42_tbi, e42_tbid, e42_tgx, e42_txsz, e42_wxn⟩ := h42
      refine DetH.bind (Q := Eq) ?_ (fun v43 v43' h43 => ?_)
      · (try simp only [← e42_aie, ← e42_d128, ← e42_ds, ← e42_e0pd, ← e42_ee, ← e42_ha, ← e42_hd,
          ← e42_hpd, ← e42_mair, ← e42_mtx, ← e42_pie, ← e42_pnch, ← e42_ps, ← e42_tbi, ← e42_tbid,
          ← e42_tgx, ← e42_txsz, ← e42_wxn]) <;> det_tac <;> (try simp only [← e42_aie, ← e42_d128,
          ← e42_ds, ← e42_e0pd, ← e42_ee, ← e42_ha, ← e42_hd, ← e42_hpd, ← e42_mair, ← e42_mtx,
          ← e42_pie, ← e42_pnch, ← e42_ps, ← e42_tbi, ← e42_tbid, ← e42_tgx, ← e42_txsz, ← e42_wxn,
          and_self])
      subst h43
      refine DetH.bind (Q := fun a b => a.aie = b.aie ∧ a.d128 = b.d128 ∧ a.ds = b.ds ∧
          a.e0pd = b.e0pd ∧ a.ee = b.ee ∧ a.ha = b.ha ∧ a.haft = b.haft ∧ a.hd = b.hd ∧
          a.hpd = b.hpd ∧ a.mair = b.mair ∧ a.mtx = b.mtx ∧ a.pie = b.pie ∧ a.pnch = b.pnch ∧
          a.ps = b.ps ∧ a.tbi = b.tbi ∧ a.tbid = b.tbid ∧ a.tgx = b.tgx ∧ a.txsz = b.txsz ∧
          a.wxn = b.wxn) ?_ (fun v44 v44' h44 => ?_)
      · (try simp only [← e42_aie, ← e42_d128, ← e42_ds, ← e42_e0pd, ← e42_ee, ← e42_ha, ← e42_hd,
          ← e42_hpd, ← e42_mair, ← e42_mtx, ← e42_pie, ← e42_pnch, ← e42_ps, ← e42_tbi, ← e42_tbid,
          ← e42_tgx, ← e42_txsz, ← e42_wxn]) <;> det_tac <;> (try simp only [← e42_aie, ← e42_d128,
          ← e42_ds, ← e42_e0pd, ← e42_ee, ← e42_ha, ← e42_hd, ← e42_hpd, ← e42_mair, ← e42_mtx,
          ← e42_pie, ← e42_pnch, ← e42_ps, ← e42_tbi, ← e42_tbid, ← e42_tgx, ← e42_txsz, ← e42_wxn,
          and_self])
      obtain ⟨e44_aie, e44_d128, e44_ds, e44_e0pd, e44_ee, e44_ha, e44_haft, e44_hd, e44_hpd,
          e44_mair, e44_mtx, e44_pie, e44_pnch, e44_ps, e44_tbi, e44_tbid, e44_tgx, e44_txsz,
          e44_wxn⟩ := h44
      refine DetH.bind (Q := Eq) ?_ (fun v45 v45' h45 => ?_)
      · (try simp only [← e44_aie, ← e44_d128, ← e44_ds, ← e44_e0pd, ← e44_ee, ← e44_ha,
          ← e44_haft, ← e44_hd, ← e44_hpd, ← e44_mair, ← e44_mtx, ← e44_pie, ← e44_pnch, ← e44_ps,
          ← e44_tbi, ← e44_tbid, ← e44_tgx, ← e44_txsz, ← e44_wxn]) <;> det_tac <;>
          (try simp only [← e44_aie, ← e44_d128, ← e44_ds, ← e44_e0pd, ← e44_ee, ← e44_ha,
          ← e44_haft, ← e44_hd, ← e44_hpd, ← e44_mair, ← e44_mtx, ← e44_pie, ← e44_pnch, ← e44_ps,
          ← e44_tbi, ← e44_tbid, ← e44_tgx, ← e44_txsz, ← e44_wxn, and_self])
      subst h45
      refine DetH.bind (Q := Eq) ?_ (fun v46 v46' h46 => ?_)
      · (try simp only [← e44_aie, ← e44_d128, ← e44_ds, ← e44_e0pd, ← e44_ee, ← e44_ha,
          ← e44_haft, ← e44_hd, ← e44_hpd, ← e44_mair, ← e44_mtx, ← e44_pie, ← e44_pnch, ← e44_ps,
          ← e44_tbi, ← e44_tbid, ← e44_tgx, ← e44_txsz, ← e44_wxn]) <;> det_tac <;>
          (try simp only [← e44_aie, ← e44_d128, ← e44_ds, ← e44_e0pd, ← e44_ee, ← e44_ha,
          ← e44_haft, ← e44_hd, ← e44_hpd, ← e44_mair, ← e44_mtx, ← e44_pie, ← e44_pnch, ← e44_ps,
          ← e44_tbi, ← e44_tbid, ← e44_tgx, ← e44_txsz, ← e44_wxn, and_self])
      subst h46
      (try simp only [← e44_aie, ← e44_d128, ← e44_ds, ← e44_e0pd, ← e44_ee, ← e44_ha, ← e44_haft,
          ← e44_hd, ← e44_hpd, ← e44_mair, ← e44_mtx, ← e44_pie, ← e44_pnch, ← e44_ps, ← e44_tbi,
          ← e44_tbid, ← e44_tgx, ← e44_txsz, ← e44_wxn]) <;> det_tac <;> (try simp only [← e44_aie,
          ← e44_d128, ← e44_ds, ← e44_e0pd, ← e44_ee, ← e44_ha, ← e44_haft, ← e44_hd, ← e44_hpd,
          ← e44_mair, ← e44_mtx, ← e44_pie, ← e44_pnch, ← e44_ps, ← e44_tbi, ← e44_tbid, ← e44_tgx,
          ← e44_txsz, ← e44_wxn, and_self])

end IsaWitness.Std.Translate.Proof
