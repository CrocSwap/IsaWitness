"""Adds the A6 heap family (heapW: LineCert.Heap line_run_H, LineCert.HeapLdp hstep_of_ldp) to
ldstu.tpl.json. Run once per template change; the template is the generator's input."""
import json, re, sys
P = sys.argv[1]
t = json.load(open(P))

# C5w (D2355) / C4: LineCertS3 stays untouched and exports no claims. The LineCertS3 facts the heap
# line needs (word 0's arm and cycle, word 1's NextWordFacts and LDP view after it) are carried
# into HeapW as PRIVATE declarations, extracted verbatim from LineCertS3.lean with their sections'
# opens and local instances (not restated).
S3SRC = "IsaWitness/Release/Export/D2049/LineCertS3.lean"
S3NEED = [["hyp0", "sl0", "harm0"], ["hav0", "inv0", "hnr1", "cyc0"],
          ["hav0R", "pc1", "frame0", "lo55", "after0", "next1", "view1"]]
S3CTX = [("section Closed\n", None), ("section Run3\n", "section Closed3\n"),
         ("section Piece5\n", "section Closed5\n")]


def s3_copies():
    src = open(S3SRC).read()
    L = src.split("\n")
    top = [l for l in L[:L.index("set_option autoImplicit false")] if l.startswith("open ")]
    item = re.compile(r"^(/--|private |theorem |def |abbrev |noncomputable |section |end |open "
                      r"|attribute |@\[)")

    def decl(name):
        i = next(k for k, l in enumerate(L)
                 if re.match(r"^private (theorem|def|abbrev) %s\b" % name, l))
        a = i
        if L[i - 1].endswith("-/"):   # its docstring
            a = next(k for k in range(i - 1, -1, -1) if L[k].startswith("/--"))
        b = next(k for k in range(i + 1, len(L)) if item.match(L[k]))
        return "\n".join(L[a:b]).rstrip("\n")

    def block(start):   # the opens (outer section) / the local-instance attribute (inner)
        k = L.index(start.rstrip("\n")) + 1; out = []
        while L[k].startswith(("open ", "  ", "attribute ")) and L[k].strip():
            out.append(L[k]); k += 1
        return out

    out = []
    for i, (names, (outer, inner)) in enumerate(zip(S3NEED, S3CTX)):
        ctx = top[:]
        if inner is None:
            ctx += block(outer)
        else:
            ctx += [l for l in block(outer) if l.startswith(("open ", "  ")) and
                    not l.startswith("open IsaWitness.Release.Export.CT0WitnessFacts in")]
            ctx += block(inner)
        out.append("section S3Copy%d\n" % i + "\n".join(ctx) + "\n\n" +
                   "\n\n".join(decl(n) for n in names) + "\n\nend S3Copy%d\n" % i)
    pub = set(re.findall(r"^(?:noncomputable )?(?:theorem|def|abbrev) (\w+)", src, re.M))
    used = sorted(n for n in pub if any(re.search(r"(?<![\w.])%s(?![\w'])" % n, o) for o in out))
    return "\n".join(out), used
S3COPY, S3USED = s3_copies()
t["heapW"] = r'''
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.CycleKeepsUserSplitPL
  IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CodeFetchView
  IsaWitness.Release IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.CardCycle
  IsaWitness.Release.Export.CardNoRetry
open IsaWitness.Release.Export.D2049.LineCertS3 (@@S3OPEN)
open IsaWitness.Release.Export.LtbCt0Witness (regsK)
open IsaWitness.Release.Export.LineCert (SiteH MemDep MemOnly)

@@S3COPY

/-- The heap slot: the low byte of word 0's LDP pair at `stK true` (VA `@VA@`). -/
abbrev slot : BitVec 64 := @VA@#64

/-- The heap predicate: the slot holds `@V@` in the EL0 read view (a concurrency `HoldsAt`
shape: memory-only, on the low-VA footprint `{slot}`). -/
abbrev heapH : Nat → State → Prop := fun _ s => Translate.el0ReadByte? s slot = some @V@#8

/-- The exit heap fact: the slot still holds `@V@` after the line. -/
abbrev heapFin : State → Prop := fun t => Translate.el0ReadByte? t slot = some @V@#8

/-- The footprint `{slot}`. -/
abbrev heapF : Nat → BitVec 64 → Prop := fun _ va => va = slot

/-- The line's site with read/descriptor separation (`HeapLdp.hstep_of_ldp`'s side condition). -/
abbrev siteR : Nat → State → Prop :=
  SiteH site1 (fun _ u => IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint u)

/-- The slot holds `@V@` at `stK true` (word 0's LDP view, `LineCertS3.view0`). -/
theorem heapH_s0 : heapH 0 s0 := by
  have h := (view0.2.1 0 (by decide))
  rw [va0, seeReset_s0] at h
  have e1 : slot = slot + BitVec.ofNat 64 0 := by decide
  have e2 : (pair16 (0 : BitVec 64) 0).extractLsb' (8 * 0) 8 = @V@#8 := by decide +kernel
  show Translate.el0ReadByte? s0 slot = some @V@#8
  rw [e1, h, e2]

theorem memOnly_heapH (k : Nat) : MemOnly (heapF k) (heapH k) :=
  fun _ _ hv h => by simp only [heapH] at h ⊢; rw [hv slot rfl, h]

theorem memDep_heapH (k : Nat) : MemDep (heapF k) (heapH k) :=
  fun s t hv _ h => memOnly_heapH k s t hv h

private theorem low_heapF (k : Nat) : ∀ va, heapF k va → va.getLsbD 55 = false := by
  rintro va rfl; decide

section ClosedH
attribute [local instance] missingSysValid modelFacts_ForArch modelFacts_Kit_Memory_Security
  arch_ArchFacts_Translate arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Fetch_FetchWord
  step_S3ExecSet step_S3ExecChain step_S3MemHelpers arch_S3Fetch modelFacts_Add_PairReads
  arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFull
  arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_WpDet
  arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_AFDB
  arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail
  arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchControl s3V2Top_Facts s3V2Top_Leaves
  arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose
  arch_ArchFacts_Exception_RestoreComposeMono modelFacts_Model_EndOfDecode
  arch_ArchFacts_Debug_Off_Pmu step_UserEndFrame modelFacts_Model_LocFrame_Restore step_S3Undef
  arch_S3ProfileOff arch_S3Interrupt step_S3SyncEnd step_StepFacts


private theorem rdd0 : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s0) := by
  rw [seeReset_s0]; exact IsaWitness.Release.Export.LtbCt0Witness.readDescDisjoint_stK true


private theorem invR0 {real : Type} [SailReal real] [SailReal.Laws real] :
    LineCert.Inv I0 hI0 (real := real) @@INV
      @@CW siteR regs1 0 s0 :=
  let ⟨c0, acc, h1, h2, h3, h4, h5, h6, h7, h8⟩ := (inv0 (real := real)).2
  ⟨inv0.1, ⟨c0, acc, h1, h2, h3, h4, h5, h6, ⟨h7, rdd0⟩, h8⟩⟩

/-! ### The two-word line `LDP x8, x11, [x1, #8]; LDP x9, x10, [x0, #8]` at `0x80` (MED-1)

The sites pin the run through `seeReset` (`UserCycle s t` is `InstrCycle (seeReset s) t`):
word 0 at `s0`, word 1 at `seeReset t0` for a cycle `s0 → t0`; each site also carries
read/descriptor separation (`hstep_of_ldp`'s side condition). -/

/-- Word 1's avoid facts. -/
private theorem hav1 : FormAvoidsOkPL @scallPT userPcall @@INV (rebuildAvoid ++ btLocs) (@@CW 1) :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem hav1R : FormAvoidsOkPL @scallPT userPcall @@INV rebuildAvoid (@@CW 1) :=
  IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop hav1

/-- The two-word line's sites. -/
abbrev siteL (real : Type) [SailReal real] : Nat → State → Prop := fun k u =>
  (k = 0 → LineCert.siteLdp (@@CW 0) x0F 0 0 u ∧ u = s0) ∧
  (k = 1 → LineCert.siteLdp (@@CW 1) x1F 1 0 u ∧
    ∃ t0, UserCycle real @@INV s0 t0 ∧ u = seeReset t0) ∧
  IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint u

/-- The two-word line's register predicate: the entry file, then X8 and X11 loaded with `0`. -/
abbrev regsL : Nat → Vector (BitVec 64) 31 → Prop := fun k g =>
  (k = 0 → g = regsK.gpr) ∧ (k = 1 → g = (regsK.gpr.setIfInBounds 8 0).setIfInBounds 11 0)

/-- The exit: X9 and X10 also loaded (with `1`, `0`). -/
abbrev finL : State → Prop := fun t =>
  t.regs.gpr = (((regsK.gpr.setIfInBounds 8 0).setIfInBounds 11 0).setIfInBounds 9 1).setIfInBounds
    10 0

private theorem houtL : ¬ InLine 0x80#64 2 0x88#64 := by
  rintro ⟨k, hk, h⟩
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> revert h <;> decide

private theorem siteOf {real : Type} [SailReal real] [SailReal.Laws real] {k : Nat} {s : State}
    (h : LineCert.Inv I0 hI0 (real := real) @@INV @@CW (siteL real) regsL k s) :
    siteL real k (seeReset s) := by
  obtain ⟨-, _, _, _, _, _, _, _, _, hs, _⟩ := h
  exact hs

private theorem cycPin {real : Type} [SailReal real] [SailReal.Laws real] {s t : State}
    (h : seeReset s = s0) (hc : UserCycle real @@INV s t) : UserCycle real @@INV s0 t := by
  simp only [UserCycle] at hc ⊢
  rw [seeReset_s0]; rwa [h] at hc

private theorem armL {real : Type} [SailReal real] [SailReal.Laws real] :
    ∀ k, k < 2 → ∀ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I0 hI0) @@INV u c0 acc →
      siteL real k u → IsaWitness.Release.Export.CardCycle.FormRunOkAt real @@INV u (@@CW k) := by
  intro k hk u c0 acc H hs
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact LineCert.armLdp I0 hI0 _ s4F H _ (by decide +kernel) x0F
      (by decide +kernel) (by decide) (by decide +kernel) (by decide) 0 0 (hs.1 rfl).1
  · exact LineCert.armLdp I0 hI0 _ s4F H _ (by decide +kernel) x1F
      (by decide +kernel) (by decide) (by decide +kernel) (by decide) 1 0 (hs.2.1 rfl).1

private theorem nrL : ∀ k, k < 2 → NonRaiserWord (@@CW k) = true := by
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> decide +kernel

private theorem nextL {real : Type} [SailReal real] [SailReal.Laws real] :
    ∀ (k : Nat) (s t : State), k + 1 < 2 →
      LineCert.Inv I0 hI0 (real := real) @@INV @@CW (siteL real) regsL k s →
      UserCycle real @@INV s t →
      ∃ e0 e1 e2 e3 : BitVec 8, CodeFetchView.codeWord e0 e1 e2 e3 = @@CW (k + 1) ∧
        NextWordFacts @@INV (seeReset t) e0 e1 e2 e3 := by
  intro k s t hk hI hc
  obtain rfl : k = 0 := by omega
  exact ⟨cb 4, cb 5, cb 6, cb 7, word1, next1 t (cycPin ((siteOf hI).1 rfl).2 hc)⟩

private theorem siteNextL {real : Type} [SailReal real] [SailReal.Laws real] :
    ∀ (k : Nat) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      k + 1 < 2 → LineCert.Inv I0 hI0 (real := real) @@INV @@CW (siteL real) regsL k s →
      UserCycle real @@INV s t → Start real @@INV t c acc (@@CW (k + 1)) sF →
      (seeReset t).regs.PSTATE.BTYPE = 0#2 → siteL real (k + 1) (seeReset t) := by
  intro k s t c acc sF hk hI hc B hbt
  obtain rfl : k = 0 := by omega
  have hc0 := cycPin ((siteOf hI).1 rfl).2 hc
  exact ⟨fun h => absurd h (by decide), fun _ => ⟨LineCert.siteLdp_of_view
      (inv := @@INV) cclF s4F x1F 1 0 _ B.H hbt (view1 t hc0), t, hc0, rfl⟩,
    (view1 t hc0).1⟩

private theorem regsStepL {real : Type} [SailReal real] [SailReal.Laws real] :
    ∀ k s t, k + 1 < 2 → s.regs._PC = 0x80#64 + BitVec.ofNat 64 (4 * k) →
      LineCert.Inv I0 hI0 (real := real) @@INV @@CW (siteL real) regsL k s →
      UserCycle real @@INV s t →
      t.regs._PC = 0x80#64 + BitVec.ofNat 64 (4 * (k + 1)) ∧ regsL (k + 1) t.regs.gpr := by
  intro k s t hk hps hI hc
  obtain rfl : k = 0 := by omega
  obtain ⟨hp, hg⟩ := LineCert.ldpStep I0 hI0 _ _ (siteL real) cclF s4F pnsF
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean I0 hI0)
    (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe I0 hI0 real) 0 x0F 0 0 s t
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide) (fun _ h => (h.1 rfl).1) hI.2 hc
  refine ⟨by rw [hp, hps]; decide, fun h => absurd h (by decide), fun _ => ?_⟩
  rw [hg, hI.1.1 rfl]
  rfl

private theorem lastL {real : Type} [SailReal real] [SailReal.Laws real] :
    ∀ s t, s.regs._PC = 0x80#64 + BitVec.ofNat 64 (4 * (2 - 1)) →
      LineCert.Inv I0 hI0 (real := real) @@INV @@CW (siteL real) regsL (2 - 1) s →
      UserCycle real @@INV s t → t.regs._PC = 0x88#64 ∧ finL t := by
  intro s t hps hI hc
  obtain ⟨hp, hg⟩ := LineCert.ldpStep I0 hI0 _ _ (siteL real) cclF s4F pnsF
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean I0 hI0)
    (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe I0 hI0 real) 1 x1F 1 0 s t
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide) (fun _ h => (h.2.1 rfl).1) hI.2 hc
  refine ⟨by rw [hp, hps]; decide, ?_⟩
  show t.regs.gpr = _
  rw [hg, hI.1.2 rfl]
  rfl

private theorem keepL {real : Type} [SailReal real] [SailReal.Laws real] :
    ∀ k u t, k < 2 → u.regs._PC = 0x80#64 + BitVec.ofNat 64 (4 * k) →
      LineCert.Inv I0 hI0 (real := real) @@INV @@CW (siteL real) regsL k u →
      UserCycle real @@INV u t → QuietPend u.regs → QuietPend t.regs := by
  intro k u t hk _ hIu hc hq
  have hav : FormAvoidsOkPL @scallPT userPcall @@INV (rebuildAvoid ++ btLocs) (@@CW k) := by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact hav0
    · exact hav1
  obtain ⟨c, acc, sF, B⟩ := LineCert.start_of_ready I0 hI0 _ _ (siteL real) k u hIu.2
  have hag := next_agree B
    (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop hav) hc
  obtain ⟨c0, acc0, H, -⟩ := hIu.2
  have hc0 : ∃ c1, Translate.cfgAt (seeReset u) (seeReset u).regs._PC = some c1 := by
    rcases H.tr with ⟨hs⟩ | ⟨_, _, hs⟩ <;> exact ⟨c0, hs.cfg⟩
  obtain ⟨c1, hc1⟩ := hc0
  obtain ⟨-, hhcr, -⟩ := IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree hc1 hag
  have hh : ArmFull.Register.HCR_EL2.get t.regs = ArmFull.Register.HCR_EL2.get u.regs := hhcr
  obtain ⟨hq1, hq2⟩ := hq
  refine ⟨?_, by rw [hh]; exact hq2⟩
  rcases IsaWitness.Release.Export.GicPendingMono.instrCycle_gicPendingMono hc with h | h
  · exact h
  · rw [h]; exact hq1

/-- **The per-word heap carry at word 0** (the clause MED-1 asks to exercise): the slot crosses
the first LDP by `hstep_of_ldp`. -/
private theorem heapStepL {real : Type} [SailReal real] [SailReal.Laws real] :
    ∀ k s t, k + 1 < 2 →
      LineCert.Inv I0 hI0 (real := real) @@INV @@CW (siteL real) regsL k s → heapH k s →
      UserCycle real @@INV s t → heapH (k + 1) t := by
  intro k s t hk hI hH hc
  obtain rfl : k = 0 := by omega
  exact LineCert.hstep_of_ldp I0 hI0 _ _ (siteL real) cclF s4F pnsF
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean I0 hI0)
    (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe I0 hI0 real) (memOnly_heapH 0)
    (low_heapF 0) 0 x0F 0 0 s t (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide) (fun _ h => (h.1 rfl).1)
    (fun _ h => h.2.2) hav0R hI.2 hc hH

/-- The exit heap fact at word 1: the slot crosses the second LDP. -/
private theorem heapFinL {real : Type} [SailReal real] [SailReal.Laws real] :
    ∀ s t, s.regs._PC = 0x80#64 + BitVec.ofNat 64 (4 * (2 - 1)) →
      LineCert.Inv I0 hI0 (real := real) @@INV @@CW (siteL real) regsL (2 - 1) s →
      heapH (2 - 1) s → UserCycle real @@INV s t → heapFin t :=
  fun s t _ hI hH hc => LineCert.hstep_of_ldp I0 hI0 _ _ (siteL real) cclF s4F pnsF
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean I0 hI0)
    (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe I0 hI0 real) (memOnly_heapH 1)
    (low_heapF 1) 1 x1F 1 0 s t (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide) (fun _ h => (h.2.1 rfl).1)
    (fun _ h => h.2.2) hav1R hI.2 hc hH

private theorem invL0 {real : Type} [SailReal real] [SailReal.Laws real] :
    LineCert.Inv I0 hI0 (real := real) @@INV @@CW (siteL real) regsL 0 s0 :=
  ⟨⟨fun _ => by show s0.regs.gpr = regsK.gpr; rw [LtbCt0Witness.regs_stK],
      fun h => absurd h (by decide)⟩,
    LineCert.readyInit I0 hI0 _ _ _ s0 chip_s0 os_s0 run_s0 cfgScope_s0 emu_s0 userP_s0
      (fun h => absurd h (by rw [ls64_s0]; decide)) (fun _ _ h => h) word0 next0
      (fun _ _ _ _ => ⟨fun _ => ⟨sl0, seeReset_s0⟩, fun h => absurd h (by decide), rdd0⟩)
      btype_s0 btn_s0⟩

end ClosedH

section ClosedH2
attribute [local instance] missingSysValid

/-- **D2189 joint witness of `LineCert.line_run_H`**: at `stK true`, the card's TWO-word LDP
line `0x80`, `0x84` (reviewer-2 MED-1: the per-word carry `hH` is
real at word 0), the slot `@VA@` holding `@V@` carried by `hstep_of_ldp` at both words. -/
theorem w_line_run_H : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (IsaWitness.ModelIface.Arch.S3Interrupt.Facts ∧
      IsaWitness.ModelIface.Step.S3SyncEnd.Facts ∧
      ∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32) (Site : Nat → State → Prop)
        (Regs : Nat → Vector (BitVec 64) 31 → Prop),
      IsaWitness.ModelIface.Step.StepFacts ∧
      ∃ (n : Nat), 0 < n ∧
      ∃ (base ret : BitVec 64) (Fin : State → Prop), ¬ InLine base n ret ∧
      (∀ k, k < n → ∀ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
        S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc → Site k u →
        FormRunOkAt real inv u (words k)) ∧
      (∀ k, k < n → NonRaiserWord (words k) = true) ∧
      (∀ k : Nat, k + 1 < n →
        FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) (words k)) ∧
      (∀ k : Nat, k + 1 < n → (words k).extractLsb' 12 20 ≠ eretTop) ∧
      (∀ (k : Nat) (s t : State), k + 1 < n →
        LineCert.Inv I hI (real := real) inv words Site Regs k s → UserCycle real inv s t →
        ∃ e0 e1 e2 e3 : BitVec 8, CodeFetchView.codeWord e0 e1 e2 e3 = words (k + 1) ∧
          NextWordFacts inv (seeReset t) e0 e1 e2 e3) ∧
      (∀ (k : Nat) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
        k + 1 < n → LineCert.Inv I hI (real := real) inv words Site Regs k s →
        UserCycle real inv s t → Start real inv t c acc (words (k + 1)) sF →
        (seeReset t).regs.PSTATE.BTYPE = 0#2 → Site (k + 1) (seeReset t)) ∧
      (∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) →
        LineCert.Inv I hI (real := real) inv words Site Regs k s → UserCycle real inv s t →
        t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Regs (k + 1) t.regs.gpr) ∧
      (∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) →
        LineCert.Inv I hI (real := real) inv words Site Regs (n - 1) s →
        UserCycle real inv s t → t.regs._PC = ret ∧ Fin t) ∧
      (∀ k u t, k < n → u.regs._PC = base + BitVec.ofNat 64 (4 * k) →
        LineCert.Inv I hI (real := real) inv words Site Regs k u → UserCycle real inv u t →
        QuietPend u.regs → QuietPend t.regs) ∧
      ∃ (H : Nat → State → Prop) (HFin : State → Prop) (F : Nat → BitVec 64 → Prop),
      (∀ k, MemDep (F k) (H k)) ∧
      (∀ k s t, k + 1 < n → LineCert.Inv I hI (real := real) inv words Site Regs k s → H k s →
        UserCycle real inv s t → H (k + 1) t) ∧
      (∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) →
        LineCert.Inv I hI (real := real) inv words Site Regs (n - 1) s → H (n - 1) s →
        UserCycle real inv s t → HFin t) ∧
      ∃ (s : State), s.regs._PC = base ∧
        LineCert.Inv I hI (real := real) inv words Site Regs 0 s ∧ H 0 s ∧ QuietPend s.regs) :=
  fun {real} _ _ => ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts
    ⟨arch_S3Interrupt, step_S3SyncEnd, @@INV,
      @@CW, siteL real, regsL, step_StepFacts, 2,
      by decide, 0x80#64, 0x88#64, finL, houtL, armL, nrL,
      fun k hk => by obtain rfl : k = 0 := by omega
                     exact hav0,
      fun k hk => by obtain rfl : k = 0 := by omega
                     decide +kernel,
      nextL, siteNextL, regsStepL, lastL, keepL,
      heapH, heapFin, heapF, memDep_heapH, heapStepL, heapFinL, s0, pc_s0, invL0, heapH_s0,
      quiet0⟩⟩

/-- **D2189 joint witness of `LineCert.hstep_of_ldp`**: word 0's LDP at `stK true` and a user
cycle, with the memory-only slot predicate (`@VA@` holds `@V@`) on the low footprint `{slot}`. -/
theorem w_hstep_of_ldp : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (
      ∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32) (Site : Nat → State → Prop),
      IsaWitness.Std.ArchFacts.CfgAtControlLocal ∧ IsaWitness.Std.Cycle.s4_fetchInstr_stmt ∧
      IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.PrimNoSee ∧
      IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.CanonSeeClean
        (IsaWitness.Forms.Export.Inventory.canon I hI) ∧
      (∀ (f : Form) (W : FormWitness f), IsaWitness.Forms.Export.Inventory.canon I hI f = some W →
        ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe) ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts ∧
      IsaWitness.ModelIface.Step.StepFacts ∧ IsaWitness.ModelIface.Step.S3Undef.Facts ∧
      ∃ (F : BitVec 64 → Prop) (P : State → Prop), MemOnly F P ∧
        (∀ va, F va → va.getLsbD 55 = false) ∧
      ∃ (k : Nat) (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) (lo hi : BitVec 64)
        (s t : State),
        classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form ∧
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.encode x = words k ∧ x.sf = 1#1 ∧
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.ovLDP x = false ∧ x.Rn.toNat ≠ 31 ∧
        x.Rt.toNat ≠ 31 ∧ x.Rt2.toNat ≠ 31 ∧
        (∀ u, Site k u → LineCert.siteLdp (words k) x lo hi u) ∧
        (∀ u, Site k u → IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint u) ∧
        FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid (words k) ∧
        Ready I hI (real := real) inv words Site k (seeReset s) ∧ UserCycle real inv s t ∧
        P s) :=
  fun {real} _ _ =>
    let ⟨t, hc⟩ := cyc0 (real := real)
    ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts
      ⟨@@INV,
        @@CW, siteR, cclF, s4F, pnsF,
        IsaWitness.Release.Export.CanonDraws.canon_seeClean I0 hI0,
        IsaWitness.Release.Export.CanonDraws.canon_drawsSafe I0 hI0 real,
        (haveI := step_StepFacts; inferInstance), step_StepFacts, step_S3Undef,
        heapF 0, heapH 0, memOnly_heapH 0, low_heapF 0, 0, x0F, 0, 0, s0, t,
        by decide +kernel, by decide +kernel, by decide, by decide +kernel, by decide, by decide,
        by decide, fun _ h => h.1, fun _ h => h.2, hav0R, invR0.2, hc, heapH_s0⟩⟩
end ClosedH2
'''
# @@INV / @@CW: short tokens in this source (C6), expanded before emit sees the template
OPEN0 = ("s0 pc_s0 seeReset_s0 x0F site1 regs1 fin1 hout84 quiet0 view0 va0 cclF s4F pnsF x1F cb "
         "word0 word1 next0 chip_s0 os_s0 run_s0 cfgScope_s0 emu_s0 userP_s0 ls64_s0 btype_s0 "
         "btn_s0").split()
opn = OPEN0 + [n for n in S3USED if n not in OPEN0]
lines, cur = [], ""
for n in opn:   # C6: the open list over lines of at most 100 characters
    if len(cur) + 1 + len(n) > 96 - (52 if not lines else 0):
        lines.append(cur); cur = n
    else:
        cur = (cur + " " + n) if cur else n
lines.append(cur)
t["heapW"] = t["heapW"].replace("@@S3OPEN", "\n  ".join(lines)).replace("@@S3COPY", S3COPY)
t["heapW"] = t["heapW"].replace(
    "@@INV", "IsaWitness.Release.Export.L6Retry.fullInventory").replace(
    "@@CW", "IsaWitness.Release.Export.LtbWitness.cardWord")
json.dump(t, open(P, "w"), indent=0)
