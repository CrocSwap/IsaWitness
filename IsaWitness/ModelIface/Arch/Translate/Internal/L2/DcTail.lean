module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcScope
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.Tail
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.S1Top

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
set_option linter.unusedSectionVars false
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
omit hMF in
def StDcTail : Prop :=
  ∀ {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams},
    L4Hyp s s0 va c wp0 w →
    ∀ (acc : AccessDescriptor), acc.ls64 = false →
    ∀ (aligned : Bool) (L : Nat) (d : BitVec 64) (ws : TTWState)
      (da : AccessDescriptor) (ipa : AddressDescriptor) (descriptor : BitVec 128)
      (f : FaultRecord) (memDesc newDesc : BitVec 128) (a64 aligned2 : Bool),
    (f.statuscode = Fault.Fault_None →
      (L = 3 ∨ c.blockOK L = true) ∧ ws.level = (L : Int) ∧
      ws.baseaddress.address.toNat = c.leafBase L d.toNat ∧ ws.baseaddress.paspace =
          PASpace.PAS_NonSecure ∧
      (ws.contiguous == 1#1) = c.contiguous L d.toNat ∧
      (let attrs := c.attrs (accessOf acc aligned) d.toNat
       maRel attrs.mairByte (BitVec.ofNat 2 attrs.sh) ws.memattrs)) →
    ∀ t : State, t.regs = s0.regs →
    RunsE (IsaWitness.Std.Translate.Loop.StageLoopBodies.s1Tail c.regime va acc w
        (da, ipa, descriptor, f, memDesc, newDesc, a64, aligned2, ws)) t
      (fun result u => Frame t u ∧ result.1 = f ∧
        (f.statuscode = Fault.Fault_None →
          Agrees s va acc c
            (.ok (c.outputAddr L (c.leafBase L d.toNat) d.toNat va)
              (c.attrs (accessOf acc aligned) d.toNat) (d.getLsbD 11) (d.getLsbD 50)) result.2))
      (fun _ _ => False)

theorem dc_s1Tail_ok : StDcTail := by
  intro s s0 va c wp0 w H acc ls64 aligned L d ws da ipa descriptor f memDesc newDesc a64 aligned2
      leaf t ht
  let a := accessOf acc aligned
  let attrs := c.attrs a d.toNat
  have tlb : ArmFull.readReg Register.__tlb_enabled t = .ok false t := by
    have localOff : Register.__tlb_enabled.get t.regs = false := by
        rw [ht, ← H.regs]; exact H.facts.tlb
    change EStateM.Result.ok (Register.__tlb_enabled.get t.regs) t = _
    rw [localOff]
  unfold IsaWitness.Std.Translate.Loop.StageLoopBodies.s1Tail
  dsimp only
  refine RunsE.bind (RunsE.bind (RunsE.lift ⟨false, t, tlb, ?_⟩))
  refine RunsE.bind (RunsE.pure ?_)
  refine RunsE.pure ?_
  simp only [Bool.false_and, Bool.false_eq_true, ite_false, pure_bind]
  refine RunsE.ite ?_ ?_
  · intro bad
    refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun adr u frame => RunsE.pure ⟨frame, rfl, ?_⟩)
    intro clean
    rw [clean] at bad
    cases bad
  · intro clean
    have hf : f.statuscode = Fault.Fault_None := flaggedFault f |>.mp (Bool.eq_false_iff.mpr clean)
    obtain ⟨legal, level, base, space, contiguous, raw⟩ := leaf hf
    have useOA : RegsRuns (StageOA va w.d128 w.tgx ws) s0
        (fun pa => pa.address.toNat = c.outputAddr L (c.leafBase L d.toNat) d.toNat va ∧
          pa.paspace = PASpace.PAS_NonSecure) := by
      intro st hs
      have hoa := oa_ok s s0 va c wp0 w H L d ws legal level base contiguous
      obtain ⟨out, u, hrun, frame, outAddr⟩ := hoa st hs
      have runW : StageOA va w.d128 w.tgx ws st = .ok out u := by
        rwa [H.zero.1]
      exact ⟨out, u, runW, frame, outAddr, ((oaSpace va w ws) st out u runW).trans space⟩
    refine RunsE.bind (RunsE.lift (Runs.regsRuns useOA ht fun oa u fo ⟨address, pas⟩ => ?_))
    refine RunsE.bind (RunsE.bind (RunsE.liftFrame (by frame2_tac) fun _ _ fl => ?_))
    refine RunsE.liftFrame (by unfold undefined_MemoryAttributes; frame2_tac) fun _ v fm => ?_
    have start := fo.trans (fl.trans fm)
    have ht' := start.1.trans ht
    have ic := EvalTo.ofDetH (icache_det c.regime s0 H.facts.v1) H.facts.ic H.regs
    have dc := EvalTo.ofDetH (dcache_det c.regime s0 H.facts.v1) H.facts.dc H.regs
    have device : (ws.memattrs.memtype == MemType.MemType_Device) = attrs.device := maRel_device raw
    have normal : (ws.memattrs.memtype == MemType.MemType_Normal) = !attrs.device := by
      rw [normal_iff_not_device, device]
    have force := forceNC_cases c a d
    let fetchNC := a.fetch && (attrs.device || !c.icache)
    let dataNC := !a.fetch && !attrs.device && !c.dcache
    have forceSplit : attrs.forceNC = (fetchNC || dataNC) := force
    refine RunsE.bind (RunsE.mono (fetchNC_runs c.regime acc ws.memattrs v s0 ht' c.icache ic)
      (fun b m hm => ?_) (fun _ _ h => h))
    obtain ⟨ff, bf⟩ := hm
    have eqFetch : b = fetchNC := by rw [bf, device]; rfl
    refine RunsE.bind (RunsE.mono (P := fun m u => Frame v u ∧ cachePrepared attrs ws.memattrs m)
      ?_ ?_ (fun _ _ h => h))
    · apply RunsE.ite
      · intro fetch
        have forceOn : attrs.forceNC = true := by rw [forceSplit, ← eqFetch, fetch, Bool.true_or]
        refine RunsE.bind (RunsE.lift (Runs.mono (normalNC_run m) fun _ _ hn => ?_))
        refine RunsE.pure ⟨ff.trans hn.1, ?_⟩
        simp only [cachePrepared, forceOn, ite_true]
        exact ⟨True.intro, hn.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1, hn.2.2.2.2.2.2⟩
      · intro fetch
        refine RunsE.bind (RunsE.mono (dataNC_runs c.regime acc ws.memattrs m s0 (ff.1.trans ht')
            c.dcache dc)
          (fun bb n hn => ?_) (fun _ _ h => h))
        obtain ⟨fd, bd⟩ := hn
        have eqData : bb = dataNC := by
          rw [bd, normal]
          change ((!a.fetch && !c.dcache && !attrs.device)) = _
          unfold dataNC
          ac_rfl
        refine RunsE.ite ?_ ?_
        · intro data
          have forceOn : attrs.forceNC = true := by rw [forceSplit, ← eqData, data, Bool.or_true]
          refine RunsE.bind (RunsE.lift (Runs.mono (normalNC_run n) fun nc z hc => ?_))
          have fNC := ff.trans (fd.trans hc.1)
          refine RunsE.bind (RunsE.mono (tailTagChoice ws.memattrs z) (fun choice finish ft => ?_)
            (fun _ _ h => h))
          refine RunsE.pure ⟨fNC.trans ft, ?_⟩
          simp only [cachePrepared, forceOn, ite_true]
          cases choice <;>
            exact ⟨rfl, hc.2.1, by first | exact hc.2.2.2.1 | rfl, hc.2.2.2.2.1,
              hc.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩
        · intro data
          have forceOff : attrs.forceNC = false := by
            rw [forceSplit, ← eqFetch, ← eqData, Bool.eq_false_iff.mpr fetch, Bool.eq_false_iff.mpr
                data]
            rfl
          exact RunsE.pure ⟨ff.trans fd, by simp [cachePrepared, forceOff]⟩
    · intro prepared u hp
      obtain ⟨preparedFrame, preparedOK⟩ := hp
      have stateFrame := start.trans preparedFrame
      refine RunsE.bind
        (RunsE.mono (tailEL2_off H _ u (stateFrame.1.trans ht)) (fun b z hb => ?_) (fun _ _ h => h))
      obtain ⟨el2Frame, eq⟩ := hb
      simp only [eq, Bool.false_eq_true, ite_false]
      simp only [ls64, Bool.false_and, Bool.false_eq_true, ite_false]
      refine RunsE.bind (RunsE.pure ?_)
      let cooked := { prepared with shareability := EffectiveShareability prepared }
      refine RunsE.bind (RunsE.lift (Runs.mono (createAddress_run va oa cooked z) fun ad m had =>
          ?_))
      obtain ⟨adFrame, adVA, adPA, adAttrs, adFault⟩ := had
      refine RunsE.bind (RunsE.lift ⟨DEFAULT_MECID, m, ?_, ?_⟩)
      · simpa only [adPA, pas] using outputMecid_nonSecure w c.regime va descriptor m
      · apply RunsE.pure
        refine ⟨stateFrame.trans (el2Frame.trans adFrame), rfl, fun _ => ?_⟩
        refine ⟨adVA, adFault, ?_, ?_, ?_⟩
        · simpa only [adPA] using address
        · simpa only [adPA] using pas
        · simpa only [adAttrs] using agreeAttrs H a d ws.memattrs cooked raw (cachePrepared_final
            preparedOK)


variable {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}

theorem DcKind.nonfetch {acc : AccessDescriptor} (h : DcKind acc) :
    (acc.acctype == AccessType.AccessType_IFETCH) = false := by
  rcases h.2 with h | h | h <;> rw [h.1] <;> rfl

theorem DcScope.regsAt {acc : AccessDescriptor} (I : DcScope s va acc c) (d : BitVec 64) :
    DcScope (Proof.regsAt acc d s) va acc c := by
  simpa only [Proof.regsAt, I.kind.nonfetch, Bool.false_eq_true, ite_false] using I

theorem dc_s1loop_epd (H : L4Hyp s s0 va c wp0 w) {acc : AccessDescriptor} (I : DcScope s va acc c)
    (hva : ∃ a, c.vaOutOfRange a va = false) (aligned : Bool) (hepd : c.epd = true)
    (da : AccessDescriptor) (dip : AddressDescriptor) (desc : BitVec 128) (f : FaultRecord) (md nd :
        BitVec 128)
    (b1 b2 : Bool) (ws : TTWState) (t : State) (ht : t.regs = s0.regs)
    {Pok : S1Tup → State → Prop} {Pth : FaultRecord × AddressDescriptor → State → Prop}
    (K : ∀ (ad : AddressDescriptor) (t' : State), Frame t t' →
      Pth ({ f with statuscode := Fault.Fault_Translation, level := 0 }, ad) t') :
    RunsE (ArmFull.sailUntilFuelM 1048576 Loop.StageLoopBodies.s1_loop0_condition (da, dip, desc, f,
        md, nd, b1, b2, ws)
      (Loop.StageLoopBodies.s1_loop0_body c.regime va aligned acc w (w.txsz.toNat : Int)
          (w.txsz.toNat : Int)))
      t Pok Pth := by
  have hd128 : (w.d128 == 1#1) = false := by rw [H.zero.1]; decide
  refine RunsE.untilStep 1048575 ?_
  simp only [Loop.StageLoopBodies.s1_loop0_body, Int.lt_irrefl, gt_iff_lt, decide_false,
      Bool.false_eq_true,
    ite_false, hd128]
  have E := s1walk_epd c w c.regime acc va s0 t (envOf H) permRel
    (mkS1Env H maRel _ (opRel c) (opOk H) acc I.nonsecure hva) ht hepd f
  refine RunsE.bind (RunsE.bind (RunsE.mono (RunsE.lift E) (fun r t1 hr => RunsE.pure ?_) (fun _ _
      h => h)))
  obtain ⟨g1, hr1⟩ := hr
  dsimp only
  rw [hr1]
  simp only [show (Fault.Fault_Translation != Fault.Fault_None) = true from rfl, ite_true]
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun ad t2 g2 => RunsE.throw ?_))
  exact K ad t2 (g1.trans g2)


end IsaWitness.Std.Translate.Proof
