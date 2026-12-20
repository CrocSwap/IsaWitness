/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.DcLeaves
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.SveNfLeaves

@[expose] public noncomputable section
/-!
# D2758: `OSee OEL0S OEL0S` for `AArch64_TranslateAddress` (`accInScopeNFB` & `accDcB`)

Under `OEL0S s m u` and `Side`, `AArch64_TranslateAddress` always returns `.ok ad t` (never `.error`),
so `OSee OEL0S OEL0S` holds vacuously for both `accInScopeNFB` and `accDcB`.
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

/-- `AArch64_TranslateAddress` satisfies `OrigS OEL0S OEL0S OEL0S` for `accInScopeNFB`
(all `GPR`/`IFETCH`/`ASIMD`/`SVE`, including SVE `LDNF1`/`LDFF1`). -/
theorem origS_translateAddress_nf (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : Bool) (size : Int) (hacc : accInScopeNFB acc = true) :
    OrigS OEL0S OEL0S OEL0S (AArch64_TranslateAddress va acc aligned size) := by
  refine ⟨orig_oel0S_of_supply' (translateAddress_sideSync va acc aligned size).1
    (fun hSup => orig_translateAddress_nf hSup.2.1 va acc aligned size hacc), ?_⟩
  intro s m u hu hside e t herr _
  obtain ⟨hel, hns, hk, hplain⟩ := accInScopeNF_of_b hacc
  obtain ⟨hSup, hctrl, hdis, hregs, hinv⟩ := hu
  obtain ⟨c, hc⟩ := hctrl.cfgAll va
  have I := inScopeV2NF_of_oel0 ⟨hctrl, hdis, hregs, hinv⟩ hc hel hns hk hplain
  obtain ⟨ad, t_ref, _, hsync, _, _, _, _, _⟩ :=
    translateAddress_nf_side_origins hSup.2.1 (s := s) I hside
  rw [hsync] at herr
  cases herr

/-- `AArch64_TranslateAddress` satisfies `OrigS OEL0S OEL0S OEL0S` for aligned `DC`/`IC`/`DCZero`
(`accDcB`). -/
theorem origS_translateAddress_dc (va : BitVec 64) (acc : AccessDescriptor) (size : Int)
    (hacc : accDcB acc = true) :
    OrigS OEL0S OEL0S OEL0S (AArch64_TranslateAddress va acc true size) := by
  refine ⟨orig_oel0S_of_supply' (translateAddress_sideSync va acc true size).1
    (fun hSup => orig_translateAddress_dc hSup.2.2.2.1 va acc size hacc), ?_⟩
  intro s m u hu hside e t herr _
  obtain ⟨hel, hns, hk, hplain⟩ := dcKind_of_b hacc
  obtain ⟨hSup, hctrl, hdis, hregs, hinv⟩ := hu
  obtain ⟨c, hc⟩ := hctrl.cfgAll va
  have hDc := dcScope_of_oel0 ⟨hctrl, hdis, hregs, hinv⟩ hc hel hns hk hplain
  obtain ⟨ad, t_ref, _, _, _, hsync, _, _, _, _, _, _, _, _⟩ :=
    translateAddress_dc_side_origins hSup.2.2.2.1 (s := s) hDc hplain.2.2.2.2.1 hside
  rw [hsync] at herr
  cases herr

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
