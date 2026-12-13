module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.Loop1
import IsaWitness.ModelIface.Arch.Translate.Defs.Loop1
public import IsaWitness.ModelIface.Arch.Translate.Internal.Loop0

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Loop.WalkLoopBodies

theorem fetch_runs (ee : BitVec 1) (wa : AddressDescriptor) (wacc : AccessDescriptor) (f :
    FaultRecord)
    (ti : TranslationInfo) (s : State) (hrme : ∀ t : State, t.regs = s.regs → HaveRME () t = .ok
        false t)
    (hp : DescPresent s wa.paddress.address.toNat) {P : FaultRecord × BitVec 64 → State → Prop}
    (h : ∀ t ev, IsDescRead wa.paddress.address.toNat ev → FrameEv s t [ev] →
      P (f, readDesc (memOf s) (ee == 1#1) wa.paddress.address.toNat) t) :
    Runs (FetchDescriptor ee wa wacc f 64 ti) s P := by
  obtain ⟨hG, hU, hb⟩ := hp
  obtain ⟨b0, h0⟩ := hb 0 (by omega)
  obtain ⟨b1, h1⟩ := hb 1 (by omega)
  obtain ⟨b2, h2⟩ := hb 2 (by omega)
  obtain ⟨b3, h3⟩ := hb 3 (by omega)
  obtain ⟨b4, h4⟩ := hb 4 (by omega)
  obtain ⟨b5, h5⟩ := hb 5 (by omega)
  obtain ⟨b6, h6⟩ := hb 6 (by omega)
  obtain ⟨b7, h7⟩ := hb 7 (by omega)
  obtain ⟨s', hr, hreg, hmem, hev, hch, hcc, hso, htg⟩ :=
    fetchDescriptor_mem ee wa wacc f ti s hrme hG hU h0 h1 h2 h3 h4 h5 h6 h7
  exact ⟨_, s', hr, h s' _ ⟨_, _, rfl⟩ ⟨hreg, hmem, by rw [hev, Array.toList_push], hch, hcc, hso,
      htg⟩⟩

/-- One iteration of the outer walk loop (stage 2 off): fetch the descriptor at the walk address,
then the inner
loop. `d` is the descriptor in memory; the walk's fault record carries the current level. -/
theorem loop1_body_runs (c : Cfg) (wp : S1TTWParams) (regime : Regime) (accdesc : AccessDescriptor)
    (va : BitVec 64)
    (ws0 : TTWState) (s0 s : State) (env : WalkEnv c wp regime s0) (hs : s.regs = s0.regs)
    (al : Bool) (fa : FullAddress) (d0 : BitVec 64) (dt : DescriptorType) (f0 : FaultRecord) (b :
        Bool)
    (mro : Bool) (skl : BitVec 2) (ad : AddressDescriptor) (ws : TTWState) (L : Nat) (hL : ws.level
        = (L : Int))
    (hL3 : L ≤ 3) (hpas : ws.baseaddress.paspace = PASpace.PAS_NonSecure) (hdisch : ws.disch = 0#1)
    (hss : accdesc.ss = SecurityState.SS_NonSecure) (hf0 : f0.statuscode = Fault.Fault_None)
    (hmem : DescPresent s fa.address.toNat)
    {Pok : L1 → State → Prop} {Pth : FaultRecord × AddressDescriptor × TTWState × BitVec 64 → State
        → Prop}
    (K : ∀ (t1 : State) (ev : Event), IsDescRead fa.address.toNat ev → FrameEv s t1 [ev] →
      let d := readDesc (memOf s) c.ee fa.address.toNat
      let f := { f0 with level := ws.level }
      ((d.getLsbD 0 = false ∨ (d.getLsbD 1 = false ∧ c.blockOK L = false)) →
        ∀ e t, Frame t1 t → e.1 = { f with statuscode := Fault.Fault_Translation } → Pth e t) ∧
      (d.getLsbD 0 = true → d.getLsbD 1 = true → L ≠ 3 →
        ∀ (ns : TTWState) (a : FullAddress) t, Frame t1 t → ns.level = ((L + 1 : Nat) : Int) →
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
            ∀ e t', Frame t t' → e.1 = { f with statuscode := Fault.Fault_AddressSize } → Pth e t')
                ∧
          (c.oaOutOfRange a.address.toNat = false →
            Pok (al, a, d, .DescriptorType_Table, f, b, mro, 0#2, { ad with paddress := fa }, ns)
                t)) ∧
      (d.getLsbD 0 = true → (d.getLsbD 1 = true ∧ L = 3 ∨ d.getLsbD 1 = false ∧ c.blockOK L = true)
          →
        ∀ ns t, Frame t1 t → ns.level = (L : Int) → ns.baseaddress.address.toNat = c.leafBase L
            d.toNat →
          ns.baseaddress.paspace = PASpace.PAS_NonSecure →
          env.MA (env.mairF ((BitVec.append (0#1 : BitVec 1) (Sail.BitVec.extractLsb d 4 2)).toNat :
            Int)) (Sail.BitVec.extractLsb d 9 8) ns.memattrs →
          env.OP ws.permissions d ns.permissions → ns.contiguous = env.cbF d (L : Int) →
          ns.nG = BitVec.ofBool (d.getLsbD 11) → ns.guardedpage = BitVec.ofBool (d.getLsbD 50) →
          Pok (al, fa, d, .DescriptorType_Leaf, f, b, mro, skl, { ad with paddress := fa }, ns) t))
              :
    RunsE (s1_loop1_body wp va regime accdesc 64 ws0 (al, fa, d0, dt, f0, b, mro, skl, ad, ws)) s
        Pok Pth := by
  unfold s1_loop1_body
  simp only []
  refine RunsE.bind (RunsE.lift (Runs.regsFrameOk (env.accTTW _ _ _) hs fun wacc t1 g1 => ?_))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t2 g2 =>
    RunsE.liftFrame (by unfold undefined_FaultRecord; frame_tac) fun s2f t3 g3 => ?_))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t4 g4 =>
    RunsE.liftFrame (by unfold undefined_AddressDescriptor; frame_tac) fun _ t5 g5 => ?_))
  have g5' : Frame s t5 := g1.trans (g2.trans (g3.trans (g4.trans g5)))
  have hs5 : t5.regs = s0.regs := by rw [g5'.1, hs]
  have hmo : memOf t5 = memOf s := by unfold memOf; rw [g5'.2.1]
  have hm5 : DescPresent t5 fa.address.toNat := by unfold DescPresent; rw [g5'.2.1]; exact hmem
  cases hr : (regime == Regime.Regime_EL10)
  · simp only [Bool.false_eq_true, ite_false]
    refine RunsE.bind (RunsE.pure ?_)
    simp only [Bool.false_eq_true, ite_false]
    refine RunsE.bind (RunsE.bind (RunsE.lift (Runs.assert rfl ?_)))
    refine RunsE.bind (RunsE.map _ (RunsE.lift (fetch_runs wp.ee { ad with paddress := fa } wacc _ _
        t5
      (fun t ht => env.rme t (ht.trans hs5)) hm5 fun t6 ev hev g6 => ?_)))
    refine RunsE.pure ?_
    simp only [Sail.BitVec.castWidth_eq, hf0, bne_self_eq_false, Bool.false_eq_true, ite_false, hmo,
        env.ee]
    have F6 : FrameEv s t6 [ev] := by have h := FrameEv.trans g5'.ev g6; rwa [List.nil_append] at h
    obtain ⟨Ki, Kt, Kl⟩ := K t6 ev hev F6
    refine RunsE.bind (RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t7 g7 =>
      RunsE.map _ (RunsE.liftFrame (by unfold undefined_bitvector_at; frame_tac) fun nd t8 g8 =>
          ?_))))
    have g8' : Frame t6 t8 := g7.trans g8
    have hs8 : t8.regs = s0.regs := by rw [g8'.1, g6.1, hs5]
    refine RunsE.bind (loop0_runs c wp regime accdesc va fa ad ws mro s0 t8 env hs8 al fa _ dt _ _ b
        s2f skl ws L hL
      hL3 hpas hdisch hss (fun hc e t ht he => Ki hc e t (g8'.trans ht) he) ?_ ?_)
    · intro h0 h1 h3 ns a t ht hlev hba hng hma hpe hpa hdi haddr
      have H := Kt h0 h1 h3 ns a t (g8'.trans ht) hlev hba hng hma hpe hpa hdi haddr
      exact ⟨H.1, fun ho => RunsE.pure (RunsE.pure (by rw [← hf0]; exact H.2 ho))⟩
    · intro h0 hc ns t ht hlev hba hpa hma hpe hco hng hgp
      exact RunsE.pure (RunsE.pure (by
          rw [← hf0]; exact Kl h0 hc ns t (g8'.trans ht) hlev hba hpa hma hpe hco hng hgp))
  · simp only [ite_true]
    refine RunsE.bind (RunsE.lift (Runs.regsRuns (env.el2 hr) hs5 fun ve t5e g5e hve => ?_))
    subst hve
    have g5e' : Frame s t5e := g5'.trans g5e
    have hs5e : t5e.regs = s0.regs := by rw [g5e'.1, hs]
    have hmoe : memOf t5e = memOf s := by unfold memOf; rw [g5e'.2.1]
    have hm5e : DescPresent t5e fa.address.toNat := by unfold DescPresent; rw [g5e'.2.1]; exact hmem
    simp only [Bool.false_eq_true, ite_false]
    refine RunsE.bind (RunsE.bind (RunsE.lift (Runs.assert rfl ?_)))
    refine RunsE.bind (RunsE.map _ (RunsE.lift (fetch_runs wp.ee { ad with paddress := fa } wacc _ _
        t5e
      (fun t ht => env.rme t (ht.trans hs5e)) hm5e fun t6 ev hev g6 => ?_)))
    refine RunsE.pure ?_
    simp only [Sail.BitVec.castWidth_eq, hf0, bne_self_eq_false, Bool.false_eq_true, ite_false,
        hmoe, env.ee]
    have F6 : FrameEv s t6 [ev] := by have h := FrameEv.trans g5e'.ev g6; rwa [List.nil_append] at h
    obtain ⟨Ki, Kt, Kl⟩ := K t6 ev hev F6
    refine RunsE.bind (RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t7 g7 =>
      RunsE.map _ (RunsE.liftFrame (by unfold undefined_bitvector_at; frame_tac) fun nd t8 g8 =>
          ?_))))
    have g8' : Frame t6 t8 := g7.trans g8
    have hs8 : t8.regs = s0.regs := by rw [g8'.1, g6.1, hs5e]
    refine RunsE.bind (loop0_runs c wp regime accdesc va fa ad ws mro s0 t8 env hs8 al fa _ dt _ _ b
        s2f skl ws L hL
      hL3 hpas hdisch hss (fun hc e t ht he => Ki hc e t (g8'.trans ht) he) ?_ ?_)
    · intro h0 h1 h3 ns a t ht hlev hba hng hma hpe hpa hdi haddr
      have H := Kt h0 h1 h3 ns a t (g8'.trans ht) hlev hba hng hma hpe hpa hdi haddr
      exact ⟨H.1, fun ho => RunsE.pure (RunsE.pure (by rw [← hf0]; exact H.2 ho))⟩
    · intro h0 hc ns t ht hlev hba hpa hma hpe hco hng hgp
      exact RunsE.pure (RunsE.pure (by
          rw [← hf0]; exact Kl h0 hc ns t (g8'.trans ht) hlev hba hpa hma hpe hco hng hgp))
end IsaWitness.Std.Translate.Proof
