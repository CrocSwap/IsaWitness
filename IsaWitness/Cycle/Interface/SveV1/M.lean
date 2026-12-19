/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.SveV1.M
public import IsaWitness.Cycle.Interface.SveV1.C
public import IsaWitness.Cycle.Interface.UserMemFetch
public import IsaWitness.UserView.Interface.SveV1.V

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
open IsaWitness.Chip IsaWitness.Chip.GB10
open Cycle UserView
set_option autoImplicit false

abbrev VATrace := List Event → List (Option Nat × Nat × Bool)

/-- Successful memory-transfer entry premises shared by LD1B and ST1B. -/
structure TransferStart (k : DeltaKey) (s : State) (w : BitVec 32) : Prop where
  fetch : ∃ c acc, FetchHyp s c acc
  matched : MatchesChipFull gb10 s.regs
  aligned : s.regs._PC.toNat % 4 = 0
  view : fetchWord? s s.regs._PC = some w
  host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20
  wb : Leak.WBMap s
  hit : w &&& k.desc.mask = k.desc.value

/-- BR uses the integer offset. BI scales the signed imm4 by the number of elements.
The base is immaterial when the active list is empty. Rm=31 is rejected by BR decode. -/
def planOf (s : State) (w : BitVec 32) (store immediate : Bool) : BytePlan :=
  let rn := (w.extractLsb' 5 5).toNat
  let rm := (w.extractLsb' 16 5).toNat
  let ptr := if rn == 31 then s.regs.SP_EL0 else (s.regs.gpr[rn]?).getD 0
  let size := if store then w.extractLsb' 21 2 else 0#2
  let vl := (SimdLength.lengthAt s.regs).toNat
  let n := vl / (8 * 2 ^ size.toNat)
  let off := if immediate then BitVec.ofInt 64 ((w.extractLsb' 16 4).toInt * n)
    else (s.regs.gpr[rm]?).getD 0
  let pg := (w.extractLsb' 10 3).toNat
  ⟨ptr + off, vl, size.toFin, (s.regs._P[pg]?).getD 0⟩

def BytePlan.rows (p : BytePlan) (store : Bool) (ids : List Nat) :
    List (Option Nat × Nat × Bool) :=
  ids.map fun i => (some (p.va i).toNat, 1, store)

/-- Exact logged suffix. The real V3 projection is supplied by the Step consumer. -/
def Observed (trace : VATrace) (s final : State) (p : BytePlan)
    (store : Bool) (ids : List Nat) : Prop :=
  ∃ δ, final.events.toList = s.events.toList ++ δ ∧ trace δ = p.rows store ids

end IsaWitness.Std.SveV1
