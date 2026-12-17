/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.L6.L3A.W11.Ram
public import IsaWitness.Release.L6.L3A.W11.Debug
public import IsaWitness.Release.Export.SvebViewKeep
import IsaWitness.Release.Export.SveV1.Step
/-!
# IsaWitness.Release.Export.W1Seal

The seal witness's first state (contract W1, surge): `stP` is W11's witness (`W11.st`) with a
code page holding the seal prefix `SVC #0; MOVZ X0, #4; MOVZ X1, #0; SVC #0` at VA 0, PC 0, and
the first call's arguments: `X8 = 167` (`prctl`), `X0 = 38` (`PR_SET_NO_NEW_PRIVS`), `X1 = 1`.
The table pages are W11's, so W11's chip, kernel-maintained, debug-off and memory-backing
proofs are re-run here as `LtbSealWitnessSys` re-runs them at `stS`: each register fact is
decided on `stP.regs` and each memory fact uses `byteP_tables`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace IsaWitness.Release.Export.W1Seal
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.L6.L3A IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions

/-- The seal prefix's words: `SVC #0`, `MOVZ X0, #4`, `MOVZ X1, #0`, `SVC #0`. -/
def codeW (i : Nat) : BitVec 32 :=
  if i = 0 then 0xd4000001#32 else if i = 1 then 0xd2800080#32
  else if i = 2 then 0xd2800001#32 else if i = 3 then 0xd4000001#32 else 0#32

/-- The code page's bytes: the words little-endian at `0..15`, else zero. -/
def pageByte (o : Nat) : BitVec 8 :=
  if o < 16 then (codeW (o / 4)).extractLsb' (o % 4 * 8) 8 else 0

/-- Physical memory: W11's table pages; the code page holds the seal prefix. -/
def byteP (x : Nat) : BitVec 8 := if x / 4096 = 32 then pageByte (x % 4096) else W11.byte x

/-- The first seal state: W11 with the seal page, PC 0, `X8 = 167`, `X0 = 38`, `X1 = 1`. -/
def stP : State :=
  { W11.st with
    regs := { W11.st.regs with
      _PC := 0#64
      gpr := ((W11.st.regs.gpr.set 8 167#64).set 0 38#64).set 1 1#64 }
    mem := W11.ram.foldl (fun m x => m.insert x (byteP x)) ∅ }

private theorem lookup_aux (x : Nat) (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)) :
    (l.foldl (fun a j => a.insert j (byteP j)) m).get? x =
      if x ∈ l then some (byteP x) else m.get? x := by
  revert m
  induction l with
  | nil => intro m; simp
  | cons a l ih =>
    intro m
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases h : a = x
    · subst a; simp [Std.ExtHashMap.get?_eq_getElem?]
    · simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, h, Ne.symm h]

theorem lookup (x : Nat) :
    stP.mem.get? x = if x ∈ W11.ram then some (byteP x) else none := by
  unfold stP
  dsimp only
  rw [lookup_aux, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]

theorem mem : memOf stP = byteP := by
  funext x
  change stP.mem.getD x 0 = _
  simp only [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, lookup]
  split
  · rfl
  · rename_i h
    rw [W11.in_ram] at h
    change 0#8 = byteP x
    have h32 : ¬ x / 4096 = 32 := by omega
    simp only [byteP, h32, ite_false]
    unfold W11.byte W11.word
    split
    · repeat' first | split | omega | simp
    · rfl

theorem backed (x : Nat) (h : x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000)) :
    BackedRam stP x := by
  refine ⟨?_, ?_⟩
  · rw [lookup, ite_eq_left ((W11.in_ram x).mpr h)]; rfl
  · unfold isMMIO
    have hx : x >>> 16 = 0 ∨ x >>> 16 = 2 := by rw [Nat.shiftRight_eq_div_pow]; omega
    rcases hx with hx | hx <;> rw [hx] <;> decide

/-- The table pages are W11's: below the code page the two memories agree. -/
theorem byteP_tables (x : Nat) (h : x < 0x20000) : byteP x = W11.byte x := by
  have h32 : ¬ x / 4096 = 32 := by omega
  simp only [byteP, h32, ite_false]

theorem pc : stP.regs._PC = 0#64 := by decide +kernel
theorem el : stP.regs.PSTATE.EL = 0#2 := by decide +kernel
theorem il : stP.regs.PSTATE.IL = 0#1 := by decide +kernel

private def chainOk (m : PhysMem) (c : Translate.Cfg) : Bool :=
  (match c.tgx with | .TGx_4KB => true | _ => false) && c.iaBits == 48 && c.tableBase0 == 0 &&
  (readDesc m c.ee 0).toNat.testBit 0 && (readDesc m c.ee 0).toNat.testBit 1 &&
    c.nextTable (readDesc m c.ee 0).toNat == 0x1000 &&
  (readDesc m c.ee 0x1000).toNat.testBit 0 && (readDesc m c.ee 0x1000).toNat.testBit 1 &&
    c.nextTable (readDesc m c.ee 0x1000).toNat == 0x2000 &&
  (readDesc m c.ee 0x2000).toNat.testBit 0 && (readDesc m c.ee 0x2000).toNat.testBit 1 &&
    c.nextTable (readDesc m c.ee 0x2000).toNat == 0x3000 &&
  c.leafBase 3 (readDesc m c.ee 0x3000).toNat == 0x20000 &&
    !(readDesc m c.ee 0x3000).toNat.testBit 52

private theorem readDesc_zero (m : PhysMem) (ee : Bool) (a : Nat) (h : ∀ i < 8, m (a + i) = 0#8) :
    readDesc m ee a = 0#64 := by
  have h0 : m a = 0#8 := by simpa using h 0 (by decide)
  unfold readDesc
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Nat.add_zero, h0, h 1 (by decide), h 2 (by decide),
    h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]
  cases ee <;> rfl

private def works (c : Cfg) : Bool :=
  chainOk byteP c && !(c.el0Perms {} (readDesc byteP c.ee 0x3000).toNat).w

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem both :
    (cfgAt stP 0#64).any works = true ∧
    (cfgAt stP 0xFFFF000000000000#64).any works = true := by decide +kernel

private theorem half (va : BitVec 64) : (cfgAt stP va).any works = true := by
  rcases halves stP va with h | h <;> rw [h]
  · exact both.1
  · exact both.2

theorem layout (va : BitVec 64) (c : Cfg) (hc : cfgAt stP va = some c) :
    ChainLayout c (memOf stP) W11.tbM W11.tbM 0x20000 := by
  have ok := half va
  rw [hc] at ok
  have hc := (Bool.and_eq_true_iff.mp (show works c = true from ok)).1
  rw [mem]
  simp only [chainOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc] at hc
  obtain ⟨g, ia, b0, t00, t01, n0, t10, t11, n1, t20, t21, n2, lf, nc⟩ := hc
  refine chainLayout_iff.2 ⟨?_, ia, (by rw [b0]; rfl), ?_, ?_, ?_, ?_, ⟨lf, nc⟩, (by decide)⟩
  · revert g; cases c.tgx <;> intro g <;> first | rfl | cases g
  · intro l hl; simp only [W11.tbM]; omega
  · intro l hl; simp only [W11.tbM]; omega
  · intro l hl a h1 h2 h3 hne
    have hz : readDesc byteP c.ee a = 0#64 := by
      apply readDesc_zero
      intro i hi
      rw [byteP_tables _ (by unfold W11.tbM at *; omega)]
      unfold W11.byte
      rw [ite_eq_right (by unfold W11.tbM at *; omega)]
      rfl
    rw [hz]; decide
  · intro l hl
    have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨t00, t01, n0⟩
    · exact ⟨t10, t11, n1⟩
    · exact ⟨t20, t21, n2⟩

theorem noWrite (va : BitVec 64) : el0WritePA? stP va = none := by
  refine readOnly layout ?_ va
  intro v c h
  have ok := half v
  rw [h] at ok
  rw [mem]
  change (c.el0Perms {} (readDesc byteP c.ee 0x3000).toNat).w = false
  simpa only [Bool.not_eq_true'] using
    (Bool.and_eq_true_iff.mp (show works c = true from ok)).2

theorem total (va : BitVec 64) : (cfgAt stP va).isSome := by
  have h := half va
  cases e : cfgAt stP va <;> simp [e] at h ⊢

set_option maxRecDepth 20000 in
theorem dataBacked : DataMemoryBacked stP := by
  refine dataMemoryBacked_of_chain stP W11.tbM W11.tbM 0x20000 ?_ ?_ ?_ (by decide) ?_ ?_
    (by decide) ?_ ?_
  · exact total
  · exact fun va c h => .inr (layout va c h)
  · intro l hl; unfold W11.tbM; omega
  · intro l hl i hi; apply backed; unfold W11.tbM; omega
  · intro i hi; apply backed; omega
  · intro l hl; unfold W11.tbM; omega
  · intro k; rfl

section Regs
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.S3DcVa

theorem mair : MairEncodingsWellFormed stP.regs := by
  have h : ∀ i : Fin 8, MairByteOk stP.regs (IsaWitness.Std.mairByte (Register.MAIR_EL1.get
      stP.regs) i.val) ∧
      MairByteOk stP.regs (IsaWitness.Std.mairByte (Register.MAIR_EL2.get stP.regs) i.val) ∧
      MairByteOk stP.regs (IsaWitness.Std.mairByte (Register.MAIR_EL3.get stP.regs) i.val) := by
    unfold MairByteOk
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

theorem census : CensusReady stP.regs := by
  have h : DebugResourcesWellFormed stP.regs ∧ PmuCountersWellFormed stP.regs ∧
      PAMaxWellFormed stP.regs ∧ ZeroBlockWellFormed stP.regs ∧ BrbeRecordsWellFormed stP.regs ∧
      RmeDependencies stP.regs ∧ Res0WalkWellFormed stP.regs ∧ GptConfigWellFormed stP.regs ∧
      RealmEL2 stP.regs := by
    unfold DebugResourcesWellFormed DebugCountOk ZeroBlockWellFormed BrbeRecordsWellFormed
      RmeDependencies Res0WalkWellFormed GptConfigWellFormed RealmEL2
    decide +kernel
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  exact ⟨a,b,c,d,e,f,g,mair,i,j⟩

theorem chip : ChipPremises stP := by
  have h : ImplementationParametersWellFormed stP.regs ∧ SecurityEncodingValid stP.regs ∧
    CycleInterruptEntryConfig stP.regs ∧ NonSecureCycle stP.regs ∧
    ( featureAt stP.regs .FEAT_GCS = false →
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get stP.regs) = 0#1) ∧
    ( featureAt stP.regs .FEAT_LS64_V = true ∨ featureAt stP.regs .FEAT_LS64_ACCDATA = true →
    featureAt stP.regs .FEAT_LS64 = true) ∧
    ( featureAt stP.regs .FEAT_MTE_STORE_ONLY = false) ∧
    ( featureAt stP.regs .FEAT_MTE4 = true → featureAt stP.regs .FEAT_PAuth2 = true) ∧
    (
    (featureAt stP.regs .FEAT_SME = false →
      _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get stP.regs) = 0#1) ∧
    (featureAt stP.regs .FEAT_S1PIE = false → featureAt stP.regs .FEAT_S1POE = false →
      _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get stP.regs) = 0#1)) := by
    unfold CycleInterruptEntryConfig Exception.EntryLivenessConfig noAArch32Above
      ImplementationParametersWellFormed ValidImplementedVectorLength SecurityEncodingValid
      NonSecureCycle
    decide +kernel
  obtain ⟨imp, sec, interrupt, ns, g, l, m, p, tr⟩ := h
  exact ⟨interrupt.1.1, interrupt.1.2.2.1, imp, sec, census, interrupt, ns, g, l, m, p, tr⟩

theorem software : KernelMaintainedCfg stP.regs := by
  have atoms : ∀ a ∈ kernelMaintainedCfgAtoms, a.holds stP.regs = true := by decide +kernel
  refine ⟨atoms, .inr ?_, mair, ?_⟩
  · decide +kernel
  · unfold EL0E0pd1 EL0E0pd1Of; decide +kernel

theorem off : Debug.Off stP := by
  haveI := SveV1.stepSupplier
  have user : Debug.UserCtx stP :=
    ⟨rfl, rfl, chip.noAArch32Above, chip.securityEncoding, chip.aa64el0, census.pmuCounters⟩
  refine ⟨?_, ⟨⟨2#32, ?_, rfl, rfl, .inr rfl⟩, ?_, ?_⟩,
    speOff_of_regs user chip.nonSecure software, rfl,
    brbeOff_of_regs user chip.nonSecure software⟩
  · decide +kernel
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDSCR.get t.regs) 30 29
      (BitVec.slice (Register.MDCCSR_EL0.get t.regs) 29 2)) t = _
    rw [h.1]
    congr 1
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDECCR.get t.regs) 31 0
      (BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32)) t = _
    rw [h.1]
    congr 1
  · decide +kernel

theorem memOk : Mem.Store.MemPremises stP := ⟨rfl, rfl, rfl⟩

theorem cfgScope : CfgScope stP := by unfold CfgScope; decide +kernel

theorem maintained : OsMaintainedPremises stP := by
  refine ⟨software, off, ?_, ⟨?_, ?_⟩, ⟨chip.intCfg.1, chip.intCfg.2.2.1, ?_⟩,
    memOk, ?_, rfl, dataBacked⟩
  all_goals first | rfl | decide +kernel

end Regs

/-! ## D2049 joint witnesses (rwcheck C17) for the hypothesis-bearing facts above -/

/-- `backed`'s hypothesis holds (at PA 0). -/
theorem backed_w : ∃ x : Nat, x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000) := ⟨0, .inl (by decide)⟩

/-- `byteP_tables`'s hypothesis holds (at PA 0). -/
theorem byteP_tables_w : ∃ x : Nat, x < 0x20000 := ⟨0, by decide⟩

/-- `layout`'s hypothesis holds: every VA has a configuration (`total`), e.g. VA 0. -/
theorem layout_w : ∃ (va : BitVec 64) (c : Cfg), cfgAt stP va = some c :=
  ⟨0#64, Option.isSome_iff_exists.mp (total 0#64)⟩

end IsaWitness.Release.Export.W1Seal
