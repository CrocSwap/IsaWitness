/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.SveEqualPrefix
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Forms.Sve.St1bBr Forms.Sve Forms.Sve.Bytes SimdLength

open Leak
set_option maxHeartbeats 1200000

theorem gb10_st1bBr_mask_bound {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (x : Fields) (encoded : encode x = w) :
    let m := pValue (pg x) 16 s.regs
    let enabled := (List.range' 0 (lanes x 128)).filter fun i : Nat => Mask.active m (width x) i
    let addr := address (Bytes.base x.rn s.regs,offset x.rm s.regs)
    let rows := dataVATraceV3 (eventDelta s final)
    rows.length ≤ enabled.length ∧
      rows = (enabled.take rows.length).map (fun i : Nat => (some (addr (Int.ofNat i)).toNat,1,true)) := by
  subst w
  obtain ⟨done,⟨tail,cut⟩,trace,_⟩ := gb10_st1bBr_equal_prefix H matched host wb aligned view hit ok
    H matched host wb aligned view ok rfl rfl
  dsimp only
  rw [← cut,trace,List.length_map,List.take_left,List.length_append]
  exact ⟨Nat.le_add_right _ _,rfl⟩

end IsaWitness.Chip.GB10
end
