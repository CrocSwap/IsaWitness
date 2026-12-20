/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.OrigS
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.TranslateOrigins
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.OriginHelpers
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.PageOrigin

@[expose] public noncomputable section
/-!
# D2758: `OEL0S` (`OriginsSupply ∧ OEL0`) and `OriginInScope` → `SupplyScope*` bridges

Zero `ModelIface` internal/export imports: imports only `ModelIface.Arch.Interface.OriginsSupply`
(transitively through `TranslateOrigins`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.Translate
open IsaWitness.Std.Cycle
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread
open IsaWitness.Std.MemModel.Bridge.WalkDisj
open IsaWitness.ModelIface.Arch.Interface.OriginsSupply

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
set_option autoImplicit false

/-- `OEL0` bundled with the `OriginsSupply` proof obligation (instantiated in `Release`). -/
def OEL0S : OPred := fun s m u => OriginsSupply ∧ OEL0 s m u

theorem oel0S_imp_oel0 : OImp OEL0S OEL0 := fun _ _ _ h => h.2

theorem oel0S_imp_tt : OImp OEL0S OTT := fun s m u h => oimp_ET s m u h.2

theorem ors_oel0S : ORS OEL0S OEL0S := fun s m u t h hregs => ⟨h.1, ors_EE s m u t h.2 hregs⟩

theorem orig_oel0_of_oel0S (hSup : OriginsSupply) {α : Type} {p : M α}
    (hp : Orig OEL0S OEL0S p) : Orig OEL0 OEL0 p :=
  ⟨hp.1, fun s m u hu hside => by
    have h := hp.2 s m u ⟨hSup, hu⟩ hside
    exact ⟨h.1, fun a t ht => (h.2.1 a t ht).2, h.2.2⟩⟩


theorem orig_oel0S_of_supply' {α : Type} {p : M α} (hmr : MemReify p)
    (hp : OriginsSupply → Orig OEL0 OEL0 p) : Orig OEL0S OEL0S p :=
  ⟨hmr, fun s m u hu hside => by
    have h := (hp hu.1).2 s m u hu.2 hside
    exact ⟨h.1, fun a t ht => ⟨hu.1, h.2.1 a t ht⟩, h.2.2⟩⟩

theorem origS_oel0S_of_supply {α : Type} {p : M α} (hmr : MemReify p)
    (hp : OriginsSupply → Orig OEL0 OEL0 p) (hn : NoSEE p) :
    OrigS OEL0S OEL0S OEL0S p :=
  origS_of_nosee (orig_oel0S_of_supply' hmr hp) hn

theorem origS_of_oel0_supply {α : Type} {p : M α}
    (hOrig : Orig OEL0S OEL0S p) (hn : NoSEE p) :
    OrigS OEL0S OEL0S OEL0S p :=
  origS_of_nosee hOrig hn

theorem supplyTranslateKind_of_origin {k : AccessType} (h : OriginTranslateKind k) :
    SupplyTranslateKind k := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem originTranslateKind_of_supply {k : AccessType} (h : SupplyTranslateKind k) :
    OriginTranslateKind k := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem supplyScopeV2_of_originInScope {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} (I : OriginInScope s va acc c) : SupplyScopeV2 s va acc c :=
  ⟨{ cfg := I.cfg, el0 := I.el0, nonsecure := I.nonsecure,
     kind := supplyTranslateKind_of_origin I.kind,
     plain := ⟨I.plain.1, I.plain.2.2.2.1, I.plain.2.2.2.2.1, I.plain.2.2.2.2.2⟩,
     s1on := I.s1on, execEL0 := I.execEL0, aarch64 := I.aarch64,
     aa64el0 := I.aa64el0, noA32 := I.noA32, curSS := I.curSS,
     noSPE := I.noSPE, debugQuiet := I.debugQuiet, descMem := I.descMem },
   I.plain.2.1, I.plain.2.2.1⟩

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
