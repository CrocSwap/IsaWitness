module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Env
public import IsaWitness.ModelIface.Arch.Translate.Internal.Loop.WalkLoopBodies

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Loop.WalkLoopBodies

omit hMF in
/-- The tuple the inner walk loop carries: (aligned, descriptor address, descriptor, type, fault,
new descriptor,
s1aarch64, s2 fault, skl, walk state). -/
abbrev L0 := Bool × FullAddress × BitVec 64 × DescriptorType × FaultRecord × BitVec 64 × Bool ×
    FaultRecord ×
  BitVec 2 × TTWState

theorem loop0_body_runs (c : Cfg) (wp : S1TTWParams) (regime : Regime) (accdesc : AccessDescriptor)
    (va : BitVec 64) (fa : FullAddress) (ad : AddressDescriptor) (ws0 : TTWState) (mro : Bool) (s0 s
        : State)
    (env : WalkEnv c wp regime s0) (hs : s.regs = s0.regs)
    (b : Bool) (fa' : FullAddress) (d : BitVec 64) (dt : DescriptorType) (f : FaultRecord) (nd :
        BitVec 64)
    (b2 : Bool) (f2 : FaultRecord) (skl : BitVec 2) (ws : TTWState) (L : Nat) (hL : ws.level = (L :
        Int))
    (hL3 : L ≤ 3) {Pok : L0 → State → Prop} {Pth : FaultRecord × AddressDescriptor × TTWState ×
        BitVec 64 → State → Prop}
    (hpas : ws.baseaddress.paspace = PASpace.PAS_NonSecure) (hdisch : ws.disch = 0#1)
    (hss : accdesc.ss = SecurityState.SS_NonSecure)
    (hInv : (d.getLsbD 0 = false ∨ (d.getLsbD 1 = false ∧ c.blockOK L = false)) →
      ∀ e t, Frame s t → e.1 = { f with statuscode := Fault.Fault_Translation } → Pth e t)
    (hTab : d.getLsbD 0 = true → d.getLsbD 1 = true → L ≠ 3 →
      ∀ (ns : TTWState) (a : FullAddress) t, Frame s t → ns.level = ((L + 1 : Nat) : Int) →
        ns.baseaddress.address.toNat = c.nextTable d.toNat → ns.nG = ws.nG → ns.memattrs =
            ws.memattrs →
        (if c.hpd = true then ns.permissions = ws.permissions else
            env.TP ws.permissions d ns.permissions) →
        ns.baseaddress.paspace = PASpace.PAS_NonSecure → ns.disch = 0#1 →
        a.address.toNat = ns.baseaddress.address.toNat ||| field va.toNat ((3 - (L + 1)) * stride
            c.tgx +
          granuleBits c.tgx + stride c.tgx - 1) ((3 - (L + 1)) * stride c.tgx + granuleBits c.tgx)
              <<< 3 →
        (c.oaOutOfRange a.address.toNat = true →
          ∀ e t', Frame t t' → e.1 = { f with statuscode := Fault.Fault_AddressSize } → Pth e t') ∧
        (c.oaOutOfRange a.address.toNat = false → Pok (b, a, d, .DescriptorType_Table, f, d, b2, f2,
            0#2, ns) t))
    (hLeaf : d.getLsbD 0 = true → (d.getLsbD 1 = true ∧ L = 3 ∨ d.getLsbD 1 = false ∧ c.blockOK L =
        true) →
      ∀ ns t, Frame s t → ns.level = (L : Int) → ns.baseaddress.address.toNat = c.leafBase L d.toNat
          →
        ns.baseaddress.paspace = PASpace.PAS_NonSecure →
        env.MA (env.mairF ((BitVec.append (0#1 : BitVec 1) (Sail.BitVec.extractLsb d 4 2)).toNat :
            Int))
          (Sail.BitVec.extractLsb d 9 8) ns.memattrs →
        env.OP ws.permissions d ns.permissions → ns.contiguous = env.cbF d (L : Int) →
        ns.nG = BitVec.ofBool (d.getLsbD 11) → ns.guardedpage = BitVec.ofBool (d.getLsbD 50) →
        Pok (b, fa', d, .DescriptorType_Leaf, f, d, b2, f2, skl, ns) t) :
    RunsE (s1_loop0_body wp va regime accdesc 64 fa ad ws0 mro (b, fa', d, dt, f, nd, b2, f2, skl,
        ws)) s Pok Pth := by
  unfold s1_loop0_body
  simp only []
  rw [env.d128, env.ds, hL]
  refine RunsE.bind (RunsE.lift (decodeType_runs d 0#1 wp.tgx L s0 s _ (env.block L hL3) hs fun s'
      g0 => ?_))
  have hs' : s'.regs = s0.regs := by rw [g0.1, hs]
  cases h0 : d.getLsbD 0
  · simp only [Bool.false_eq_true, ite_true]
    refine RunsE.bind (RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun _ t1 g1 => RunsE.bind
      (RunsE.liftFrame FrameOk.unkTTW fun _ t2 g2 =>
          RunsE.bind (RunsE.map _ (RunsE.liftFrame (FrameOk.unkBits 64)
      fun _ t3 g3 => RunsE.bind (RunsE.throw (hInv (Or.inl h0) _ _ (g0.trans (g1.trans (g2.trans
                       g3))) rfl)))))))
  · cases h1 : d.getLsbD 1
    · cases hb : c.blockOK L
      · simp only [Bool.false_eq_true, ite_false]
        refine RunsE.bind (RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun _ t1 g1 => RunsE.bind
          (RunsE.liftFrame FrameOk.unkTTW fun _ t2 g2 => RunsE.bind (RunsE.map _ (RunsE.liftFrame
          (FrameOk.unkBits 64) fun _ t3 g3 =>
          RunsE.bind (RunsE.throw (hInv (Or.inr ⟨h1, hb⟩) _ _ (g0.trans (g1.trans (g2.trans g3)))
              rfl)))))))
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        refine RunsE.bind (RunsE.bind (RunsE.lift (nextWalkStateLeaf_runs ws mro regime accdesc.ss
            wp d s0 s' hs'
          env.d128 env.ds env.aie env.pnch hdisch hpas env.unp hss (env.lbF d L) (by
              rw [hL]; exact env.lbOk d L (Or.inr hb))
          env.mairF env.mairOk env.MA env.decOk (env.OP ws.permissions d) (env.opOk _ _) (env.cbF d
              ws.level)
          (env.cbOk _ _) fun ns t ht hlev hba hpa hma hpe hco hng hgp => RunsE.pure ?_)))
        simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
        refine RunsE.bind (RunsE.pure (RunsE.pure ?_))
        exact hLeaf h0 (Or.inr ⟨h1, hb⟩) ns t (g0.trans ht) (by rw [hlev, hL]) (by
            rw [hba]; exact env.lbVal d L (Or.inr hb)) hpa hma hpe
          (by rw [hco, hL]) hng hgp
    · by_cases h3 : L = 3
      · subst h3
        simp only [ite_true, show ((3 : Nat) : Int) = 3 from rfl]
        refine RunsE.bind (RunsE.bind (RunsE.lift (nextWalkStateLeaf_runs ws mro regime accdesc.ss
            wp d s0 s' hs'
          env.d128 env.ds env.aie env.pnch hdisch hpas env.unp hss (env.lbF d 3) (by
              rw [hL]; exact env.lbOk d 3 (Or.inl rfl))
          env.mairF env.mairOk env.MA env.decOk (env.OP ws.permissions d) (env.opOk _ _) (env.cbF d
              ws.level)
          (env.cbOk _ _) fun ns t ht hlev hba hpa hma hpe hco hng hgp => RunsE.pure ?_)))
        simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
        refine RunsE.bind (RunsE.pure (RunsE.pure ?_))
        exact hLeaf h0 (Or.inl ⟨h1, rfl⟩) ns t (g0.trans ht) (by rw [hlev, hL]) (by
            rw [hba]; exact env.lbVal d 3 (Or.inl rfl)) hpa hma
          hpe (by rw [hco, hL]) hng hgp
      · have h3' : ¬ ((L : Int) = 3) := by omega
        simp only [h3', ite_false]
        have e01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
        refine RunsE.bind (RunsE.bind (RunsE.lift (nextWalkStateTable_runs c ws mro regime wp d s0
            s' hs' env.d128
          env.ds env.tgx env.v56 env.v56Ok env.lpa (env.TP ws.permissions d) (env.tpOk _ _)
          fun ns t ht hlev hba hng hma hpe hpa hdi => ?_)))
        have hst : t.regs = s0.regs := by rw [ht.1, hs']
        have hlev' : ns.level = ((L + 1 : Nat) : Int) := by rw [hlev, hL]; omega
        simp only [e01, Bool.false_eq_true, ite_false]
        refine RunsE.bind (RunsE.pure ?_)
        rw [hlev', env.tgx]
        refine RunsE.bind (RunsE.lift (ttEntryAddress_runs c.tgx (L + 1) (by omega) (by omega) 0#2
            wp.txsz va
          ns.baseaddress t fun a t2 ht2 hapa haddr => ?_))
        have hst2 : t2.regs = s0.regs := by rw [ht2.1, hst]
        have hpe' : (if c.hpd = true then ns.permissions = ws.permissions else
            env.TP ws.permissions d ns.permissions) := by
          rw [env.pie, show ((0#1 : BitVec 1) == 0#1) = true from rfl, Bool.and_true, env.hpd]
              at hpe
          cases hh : c.hpd <;> rw [hh] at hpe <;>
            simp only [Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true]
                at hpe ⊢ <;> exact hpe
        rw [← env.tgx]
        refine RunsE.bind (RunsE.lift (Runs.regsRuns (env.oor a.address) hst2 fun ov tq gq hov =>
            ?_))
        subst hov
        have H := hTab h0 h1 h3 ns a tq (g0.trans (ht.trans (ht2.trans gq))) hlev' hba hng hma hpe'
          (by rw [hpa (by rw [hpas]; exact fun h => PASpace.noConfusion h), hpas]) hdi haddr
        cases hoor : c.oaOutOfRange a.address.toNat
        · simp only [Bool.false_eq_true, ite_false, env.haft, e01, Bool.false_and, pure_bind]
          refine RunsE.pure ?_
          simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, pure_bind]
          refine RunsE.pure ?_
          exact H.2 hoor
        · simp only [ite_true]
          refine RunsE.bind (RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun _ t3 g3 => RunsE.bind
            (RunsE.liftFrame FrameOk.unkTTW fun _ t4 g4 => RunsE.bind (RunsE.map _ (RunsE.liftFrame
            (FrameOk.unkBits 64) fun _ t5 g5 =>
            RunsE.bind (RunsE.throw (H.1 hoor _ _ (g3.trans (g4.trans g5)) rfl)))))))

theorem loop0_cond (x : L0) {s : State} {P : Bool → State → Prop} {Pth : _ → State → Prop}
    (h : P (x.2.2.2.2.2.1 == x.2.2.1) s) : RunsE (s1_loop0_condition 64 x) s P Pth := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := x
  exact RunsE.pure h

/-- The inner walk loop (no HAFT): exactly one iteration of `loop0_body_runs`, then the loop exits.
  -/
theorem loop0_runs (c : Cfg) (wp : S1TTWParams) (regime : Regime) (accdesc : AccessDescriptor)
    (va : BitVec 64) (fa : FullAddress) (ad : AddressDescriptor) (ws0 : TTWState) (mro : Bool) (s0 s
        : State)
    (env : WalkEnv c wp regime s0) (hs : s.regs = s0.regs)
    (b : Bool) (fa' : FullAddress) (d : BitVec 64) (dt : DescriptorType) (f : FaultRecord) (nd :
        BitVec 64)
    (b2 : Bool) (f2 : FaultRecord) (skl : BitVec 2) (ws : TTWState) (L : Nat) (hL : ws.level = (L :
        Int))
    (hL3 : L ≤ 3) {Pok : L0 → State → Prop} {Pth : FaultRecord × AddressDescriptor × TTWState ×
        BitVec 64 → State → Prop}
    (hpas : ws.baseaddress.paspace = PASpace.PAS_NonSecure) (hdisch : ws.disch = 0#1)
    (hss : accdesc.ss = SecurityState.SS_NonSecure)
    (hInv : (d.getLsbD 0 = false ∨ (d.getLsbD 1 = false ∧ c.blockOK L = false)) →
      ∀ e t, Frame s t → e.1 = { f with statuscode := Fault.Fault_Translation } → Pth e t)
    (hTab : d.getLsbD 0 = true → d.getLsbD 1 = true → L ≠ 3 →
      ∀ (ns : TTWState) (a : FullAddress) t, Frame s t → ns.level = ((L + 1 : Nat) : Int) →
        ns.baseaddress.address.toNat = c.nextTable d.toNat → ns.nG = ws.nG → ns.memattrs =
            ws.memattrs →
        (if c.hpd = true then ns.permissions = ws.permissions else
            env.TP ws.permissions d ns.permissions) →
        ns.baseaddress.paspace = PASpace.PAS_NonSecure → ns.disch = 0#1 →
        a.address.toNat = ns.baseaddress.address.toNat ||| field va.toNat ((3 - (L + 1)) * stride
            c.tgx +
          granuleBits c.tgx + stride c.tgx - 1) ((3 - (L + 1)) * stride c.tgx + granuleBits c.tgx)
              <<< 3 →
        (c.oaOutOfRange a.address.toNat = true →
          ∀ e t', Frame t t' → e.1 = { f with statuscode := Fault.Fault_AddressSize } → Pth e t') ∧
        (c.oaOutOfRange a.address.toNat = false → Pok (b, a, d, .DescriptorType_Table, f, d, b2, f2,
            0#2, ns) t))
    (hLeaf : d.getLsbD 0 = true → (d.getLsbD 1 = true ∧ L = 3 ∨ d.getLsbD 1 = false ∧ c.blockOK L =
        true) →
      ∀ ns t, Frame s t → ns.level = (L : Int) → ns.baseaddress.address.toNat = c.leafBase L d.toNat
          →
        ns.baseaddress.paspace = PASpace.PAS_NonSecure →
        env.MA (env.mairF ((BitVec.append (0#1 : BitVec 1) (Sail.BitVec.extractLsb d 4 2)).toNat :
            Int))
          (Sail.BitVec.extractLsb d 9 8) ns.memattrs →
        env.OP ws.permissions d ns.permissions → ns.contiguous = env.cbF d (L : Int) →
        ns.nG = BitVec.ofBool (d.getLsbD 11) → ns.guardedpage = BitVec.ofBool (d.getLsbD 50) →
        Pok (b, fa', d, .DescriptorType_Leaf, f, d, b2, f2, skl, ns) t) :
    RunsE (sailUntilFuelM 1048576 (s1_loop0_condition 64) (b, fa', d, dt, f, nd, b2, f2, skl, ws)
      (s1_loop0_body wp va regime accdesc 64 fa ad ws0 mro)) s Pok Pth := by
  refine RunsE.untilStep 1048575 (loop0_body_runs c wp regime accdesc va fa ad ws0 mro s0 s env hs b
      fa' d dt f nd
    b2 f2 skl ws L hL hL3 hpas hdisch hss hInv ?_ ?_)
  · intro h0 h1 h3 ns a t ht hlev hba hng hma hpe hpa hdi haddr
    have H := hTab h0 h1 h3 ns a t ht hlev hba hng hma hpe hpa hdi haddr
    exact ⟨H.1, fun hoor =>
        loop0_cond _ (by simp only [beq_self_eq_true, ite_true]; exact H.2 hoor)⟩
  · intro h0 hc ns t ht hlev hba hpa hma hpe hco hng hgp
    have H := hLeaf h0 hc ns t ht hlev hba hpa hma hpe hco hng hgp
    exact loop0_cond _ (by simp only [beq_self_eq_true, ite_true]; exact H)
end IsaWitness.Std.Translate.Proof
