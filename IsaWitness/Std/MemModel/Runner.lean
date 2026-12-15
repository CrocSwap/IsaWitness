/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Check

/-!
# Executable Validation Runner for V1/V2 (`herd7` Differential Harness)

Reads candidate executions parsed from `herd7 -through all -show all -showevents all`
on stdin, evaluates the proven `Check.checkConsistent` decision procedure, and
outputs `RES <id> <true|false>` for each candidate.

No `sorry`, no `native_decide`; calls the exact `Check.checkConsistent` function
proved equivalent to `Cat.Consistent` by `Check.checkConsistent_iff`.
-/
namespace IsaWitness.Std.MemModel.Runner

set_option autoImplicit false
@[expose] public section

private def parseKind (s : String) : EventKind :=
  match s with
  | "R" => .read
  | "W" => .write
  | "Rreg" => .regRead
  | "Wreg" => .regWrite
  | "DMBFull" => .barrier .dmbFull
  | "DMBLd" => .barrier .dmbLd
  | "DMBSt" => .barrier .dmbSt
  | "DSBFull" => .barrier .dsbFull
  | "DSBLd" => .barrier .dsbLd
  | "DSBSt" => .barrier .dsbSt
  | "ISB" => .barrier .isb
  | "B" => .branch
  | "DcCvau" => .dcCvau
  | "Ic" => .ic
  | "Tlbi" => .tlbi
  | "ExcEntry" => .excEntry
  | "ExcRet" => .excRet
  | "Fault" => .fault
  | _ => .branch

private def parseBool (s : String) : Bool := s == "1"

private def parseOptNat (s : String) : Option Nat :=
  if s == "-" then none else s.toNat?

private def parseOptAddr (s : String) : Option Addr :=
  if s == "-" then none else s.toNat?.map (fun n => BitVec.ofNat 64 n)

private def mkMat (n : Nat) (edges : Array (Nat × Nat)) : BRel n :=
  let init : Array (Array Bool) := Array.replicate n (Array.replicate n false)
  let mat := edges.foldl (fun acc (u, v) =>
    if hu : u < acc.size then
      let row := acc[u]'hu
      if hv : v < row.size then
        acc.set u (row.set v true hv) hu
      else acc
    else acc) init
  BRel.ofFn (fun i j =>
    if hi : i.val < mat.size then
      let row := mat[i.val]'hi
      if hj : j.val < row.size then row[j.val]'hj else false
    else false)

private def evalCandidate (mixed : Bool) (n : Nat) (evs : Array Event)
    (po rf co rmw amo lxsx sm iicoData iicoCtrl iicoOrder : Array (Nat × Nat)) : Bool :=
  let defaultEv : Event := { kind := .branch, isExplicit := false }
  let ex : FinExec n :=
    { ev := fun i => evs.getD i.val defaultEv
    , po := mkMat n po
    , rf := mkMat n rf
    , co := mkMat n co
    , rmw := mkMat n rmw
    , amo := mkMat n amo
    , lxsx := mkMat n lxsx
    , sm := mkMat n sm
    , iicoData := mkMat n iicoData
    , iicoCtrl := mkMat n iicoCtrl
    , iicoOrder := mkMat n iicoOrder
    }
  let v := if mixed then Variant.gb10EL0Mixed else Variant.gb10EL0
  Check.checkConsistent v ex

end
end IsaWitness.Std.MemModel.Runner

open IsaWitness.Std.MemModel
open IsaWitness.Std.MemModel.Runner

public def main : IO Unit := do
  let stdin ← IO.getStdin
  let content ← stdin.readToEnd
  let lines := content.splitOn "\n"
  let mut curId : String := ""
  let mut curN : Nat := 0
  let mut curMixed : Bool := false
  let mut evs : Array Event := #[]
  let mut po : Array (Nat × Nat) := #[]
  let mut rf : Array (Nat × Nat) := #[]
  let mut co : Array (Nat × Nat) := #[]
  let mut rmw : Array (Nat × Nat) := #[]
  let mut amo : Array (Nat × Nat) := #[]
  let mut lxsx : Array (Nat × Nat) := #[]
  let mut sm : Array (Nat × Nat) := #[]
  let mut iicoData : Array (Nat × Nat) := #[]
  let mut iicoCtrl : Array (Nat × Nat) := #[]
  let mut iicoOrder : Array (Nat × Nat) := #[]
  for raw in lines do
    let line := raw.trimAscii.toString
    if line.isEmpty then continue
    let parts := line.splitOn " "
    match parts with
    | ["EXEC", cid, nStr, mixStr] =>
        curId := cid
        curN := nStr.toNat!
        curMixed := mixStr == "1"
        evs := Array.replicate curN { kind := .branch, isExplicit := false }
        po := #[]; rf := #[]; co := #[]; rmw := #[]; amo := #[]
        lxsx := #[]; sm := #[]; iicoData := #[]; iicoCtrl := #[]; iicoOrder := #[]
    | ["EV", idxS, kS, expS, acqS, qS, relS, xS, amoS, noretS, tagS, initS, svcS, bccS, addrS,
        dataS, tidS, locS, szS, regS, valS, instS] =>
        let idx := idxS.toNat!
        let ev : Event :=
          { kind := parseKind kS
          , isExplicit := parseBool expS
          , isAcquire := parseBool acqS
          , isAcquirePC := parseBool qS
          , isRelease := parseBool relS
          , isExclusive := parseBool xS
          , isAtomic := parseBool amoS
          , isNoRet := parseBool noretS
          , isTag := parseBool tagS
          , isInit := parseBool initS
          , isSvc := parseBool svcS
          , isBcc := parseBool bccS
          , isAddrSrc := parseBool addrS
          , isDataSrc := parseBool dataS
          , tid := parseOptNat tidS
          , loc := parseOptAddr locS
          , size := szS.toNat!
          , reg := parseOptNat regS
          , val := BitVec.ofNat 64 valS.toNat!
          , instId := instS.toNat!
          }
        if h : idx < evs.size then
          evs := evs.set idx ev h
    | ["REL", rname, uS, vS] =>
        let p := (uS.toNat!, vS.toNat!)
        match rname with
        | "po" => po := po.push p
        | "rf" => rf := rf.push p
        | "co" => co := co.push p
        | "rmw" => rmw := rmw.push p
        | "amo" => amo := amo.push p
        | "lxsx" => lxsx := lxsx.push p
        | "sm" => sm := sm.push p
        | "iico_data" => iicoData := iicoData.push p
        | "iico_ctrl" => iicoCtrl := iicoCtrl.push p
        | "iico_order" => iicoOrder := iicoOrder.push p
        | _ => pure ()
    | ["END"] =>
        let ok := evalCandidate curMixed curN evs po rf co rmw amo lxsx sm iicoData iicoCtrl
            iicoOrder
        IO.println s!"RES {curId} {ok}"
    | _ => pure ()
