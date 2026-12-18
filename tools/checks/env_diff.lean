/- SPDX-License-Identifier: Apache-2.0 -/
import Lean
open Lean
/-!
# `env_diff.lean` (Doug D2467 P2)

Zero-build `.olean` interface & trust snapshotter for `tools/checks/release_changelog.py`.
Loads requested modules from `LEAN_PATH` via `importModules` and emits deterministic TSV rows:
  DECL  \t module \t name \t kind \t type_hash \t val_hash \t axioms \t type_str
  AXIOM \t name   (for every non-std3 axiom anywhere in the loaded environment)
-/

private def hex64 (v : UInt64) : String :=
  let hex := Nat.toDigits 16 v.toNat
  String.ofList (List.replicate (16 - hex.length) '0' ++ hex)

private def kindOf (ci : ConstantInfo) : String :=
  match ci with
  | .thmInfo _    => "theorem"
  | .defnInfo _   => "def"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _  => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _   => "ctor"
  | .recInfo _    => "recursor"
  | .quotInfo _   => "quot"

private def isPublicDecl (n : Name) : Bool :=
  !n.isInternal && !isPrivateName n &&
  match n with
  | .str _ s =>
      s != "match_1" && !s.startsWith "match_" &&
      !s.startsWith "proof_" && !s.startsWith "eq_" &&
      s != "sizeOf_spec" && s != "inj" && s != "injEq" && s != "noConfusion" &&
      s != "noConfusionType" && s != "below" && s != "brecOn" && s != "binductionOn"
  | _ => true

private def cleanLine (s : String) : String :=
  (s.replace "\t" " ").replace "\n" " "

private def std3 : List Name := [`propext, `Classical.choice, `Quot.sound]

private def directDeps (env : Environment) (c : Name) : Array Name × Bool :=
  match env.find? c with
  | some (.axiomInfo _)  => (#[], true)
  | some (.defnInfo v)   => (v.type.getUsedConstants ++ v.value.getUsedConstants, false)
  | some (.thmInfo v)    => (v.type.getUsedConstants ++ v.value.getUsedConstants, false)
  | some (.opaqueInfo v) => (v.type.getUsedConstants ++ v.value.getUsedConstants, false)
  | some (.ctorInfo v)   => (v.type.getUsedConstants.push v.induct, false)
  | some (.inductInfo v) => (v.type.getUsedConstants, false)
  | some (.recInfo v)    => (v.type.getUsedConstants, false)
  | _                    => (#[], false)

private def mergeAx (a b : Array Name) : Array Name :=
  b.foldl (init := a) fun acc x => if acc.contains x then acc else acc.push x

private partial def collectMemo (env : Environment) (n : Name) :
    StateM (Std.HashMap Name (Array Name)) (Array Name) := do
  if let some res := (← get).get? n then
    return res
  modify (·.insert n #[])
  let (deps, isAx) := directDeps env n
  let res ← if isAx then
      pure #[n]
    else do
      let mut acc : Array Name := #[]
      for c in deps do
        let sub ← collectMemo env c
        acc := mergeAx acc sub
      pure acc
  modify (·.insert n res)
  return res

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
      IO.eprintln "usage: env_diff.lean <out.tsv> <mod1> [mod2 ...]"
      return 2
  | outPath :: modArgs =>
      initSearchPath (← findSysroot)
      let mods := modArgs.map fun s => (s.splitOn ".").foldl Name.mkStr .anonymous
      let imports := mods.map fun m => ({ module := m : Import })
      let env ← importModules imports.toArray {} (trustLevel := 0) (loadExts := false)
      let mut lines : Array String := #["row\tmodule\tname\tkind\ttype_hash\tval_hash\taxioms\ttype_str"]
      let mut missing : Array String := #[]
      let mut axCache : Std.HashMap Name (Array Name) := {}
      for (modStr, modName) in modArgs.zip mods do
        match env.getModuleIdx? modName with
        | none =>
            missing := missing.push modStr
        | some idx =>
            let mdata := env.header.moduleData[idx.toNat]!
            for cinfo in mdata.constants do
              let n := cinfo.name
              if isPublicDecl n then
                let k := kindOf cinfo
                let th := hex64 cinfo.type.hash
                let vh :=
                  if k == "def" || k == "opaque" then
                    match cinfo.value? with
                    | some v => hex64 v.hash
                    | none   => "-"
                  else "-"
                let (axArr, axCache') := (collectMemo env n).run axCache
                axCache := axCache'
                let names := (axArr.toList.map toString).mergeSort (· < ·)
                let ax := if names.isEmpty then "-" else String.intercalate "," names
                let tshort :=
                  if cinfo.type.approxDepth < 40 then
                    let tdisp := cleanLine (toString cinfo.type)
                    if tdisp.length > 240 then (tdisp.take 240).toString ++ "..." else tdisp
                  else "<expr>"
                lines := lines.push s!"DECL\t{modStr}\t{n}\t{k}\t{th}\t{vh}\t{ax}\t{tshort}"
      if !missing.isEmpty then
        IO.eprintln s!"env_diff: ERROR missing module(s) in env: {String.intercalate ", " missing.toList}"
        return 1
      let mut nonStd : Array String := #[]
      for mdata in env.header.moduleData do
        for ci in mdata.constants do
          match ci with
          | .axiomInfo _ =>
              if !std3.contains ci.name then
                nonStd := nonStd.push (toString ci.name)
          | _ => pure ()
      for axName in nonStd.toList.mergeSort (· < ·) do
        lines := lines.push s!"AXIOM\t-\t{axName}\taxiom\t-\t-\t-\t-"
      IO.FS.writeFile outPath (String.intercalate "\n" lines.toList ++ "\n")
      return 0
