/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreLocal
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Tail
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Memory.Internal.StoreLocal
public import IsaWitness.Arch.Interface.UserTranslation

/-! A valid AF or dirty-bit update cannot introduce translation
residuals. The permission, device and dirty-update tests are stable,
and an update of the visited leaf never requires setting AF again. -/
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hTranslateInternalL2TopAddr :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
variable [hTranslateInternalL2TopFull :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
variable [hTranslateInternalL2TopFrame :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
variable [hTranslateInternalWpDet :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
variable [hTranslateInternalL2Loop :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
variable [hTranslateInternalL2Pre :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
variable [hTranslateInternalL2AFDB :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
variable [hTranslateInternalL2Igp :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
variable [hTranslateInternalL2S1Top :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
variable [hTranslateInternalL2Tail :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
variable [hFetchFetchTransport :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
variable [hFetchFetchControl :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
variable [hFetchFetchWord :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

theorem noResidual_after_updates (c : Cfg) (m : PhysMem) (us : List LeafUpdate) (hv : ValidUpdates m
    c us)
    (acc : Access) (va : BitVec 64) (clean : (translate c m acc va).residuals = []) :
    (translate c (applyUs c.ee m us) acc va).residuals = [] := by
  obtain ⟨herr, hok⟩ := walk_after_updates c m us hv va us m (fun _ h => h) (fun x _ => .inl rfl)
    (fun _ _ h => h) (fun r lv a d t h => ⟨d, h, .inl rfl⟩)
  change (∀ r e, _ → c.walkFrom (applyUs c.ee m us) va 4 c.startLevel c.tableBase0 {} = _) at herr
  change (∀ r lv a d t, _ → ∃ d', c.walkFrom (applyUs c.ee m us) va 4 c.startLevel c.tableBase0 {} =
      _ ∧ _) at hok
  rcases translate_cases c m acc va with hc | ⟨hc, r, k, l, hw⟩ | ⟨hc, r, lv, a, d, t, hw⟩
  · rw [translate_noleaf c _ acc va hc]
  · rw [translate_walkErr c _ acc va hc (herr r (k, l) hw)]
  · obtain ⟨d', hw', hd'⟩ := hok r lv a d t hw
    rcases hd' with rfl | ⟨u, hu, hua, hdu⟩
    · have ht : translate c (applyUs c.ee m us) acc va = translate c m acc va := by
        unfold translate; rw [hw', hw]
      rw [ht]; exact clean
    · -- the leaf's own descriptor carries an update of `us`
      have hrd := walkFrom_leaf_read c m va 4 _ _ _ lv a d t (by rw [hw])
      rw [hw] at hrd
      have hd : u.old = d := by rw [(hv.1 u hu).2.1, hua, ← hrd.2]
      obtain ⟨db, hdb, hnew⟩ := valid_new hv hu
      rw [hd] at hnew hdb
      subst hdu
      rw [hnew] at hw'
      have hfl := updVal_flagsOnly d c.ha db
      have h7 : c.dbmWritable d.toNat = true ∨ (updVal d c.ha db).toNat.testBit 7 = d.toNat.testBit
          7 := by
        cases db
        · exact .inr (updVal_bit7 d c.ha)
        · exact .inl (hdb rfl)
      have hat := hfl.attrs (c := c) acc
      have hp := hfl.el0Perms h7 t
      have hdbm : c.dbmWritable (updVal d c.ha db).toNat = c.dbmWritable d.toNat := by
        unfold Cfg.dbmWritable; rw [hfl 51 (by omega) (by omega)]
      obtain ⟨al, pf, idv, afw, dbw, hal, hpf, hidv, -, hdbw, he⟩ := translate_ok_shape c m acc va
          hc hw
      obtain ⟨al', pf', idv', afw', dbw', hal', hpf', hidv', haf', hdbw', he'⟩ :=
        translate_ok_shape c _ acc va hc hw'
      simp only [hat, hp] at hal' hpf' hidv'
      rw [hdbm, ← hdbw] at hdbw'
      obtain rfl : al' = al := hal'.trans hal.symm
      obtain rfl : pf' = pf := hpf'.trans hpf.symm
      obtain rfl : idv' = idv := hidv'.trans hidv.symm
      subst hdbw'
      have settled : afw' = false := by
        rw [haf', testBit_toNat_eq, updVal_getLsbD]
        cases c.ha <;> simp
      rw [he] at clean
      rw [he', settled]
      simp only [List.append_eq_nil_iff] at clean
      simp only [List.append_eq_nil_iff, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨clean.1.1,trivial⟩,clean.2⟩

end IsaWitness.Std.Mem.Store
end
