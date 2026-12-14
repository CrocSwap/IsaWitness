/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Table.Data
public import IsaWitness.Base.Interface.Classify
public import IsaWitness.Cycle.Interface.S3.CensusDefs
public import IsaWitness.Cycle.Interface.Outcome

/-! Shared definitions for `Forms.Table.CensusData` (D879). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Table.CensusData
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

@[expose] public section

def ptKinds : List RaiseKind :=
  [.undefined, .see, .exceptionTaken, .unpredictable]

def ls64Kinds : List CallKind :=
  [.load64B, .store64B, .store64BRet]

def censusWritesFpData {f : Form} (d : FormData f) : Footprint :=
  let cw := callWrites d.calls
  let nc := (d.writes.filter (fun l => decide (l ∈ censusLocs))).filter
    (fun l => decide (l ∉ cw))
  (nc ++ cw).insert (.bInt .SEE)

def disjNeB (a b : Loc) : Bool :=
  (a != b) && (LocAlg.overlap a b == false) && (LocAlg.overlap b a == false)

def pairwiseB {α : Type} (r : α → α → Bool) : List α → Bool
  | [] => true
  | a :: xs => xs.all (r a) && pairwiseB r xs

noncomputable def checkFp (f : Form) : Bool :=
  match Export.data f with
  | none => true
  | some d => pairwiseB disjNeB (censusWritesFpData d)

end

end IsaWitness.Forms.Table.CensusData
