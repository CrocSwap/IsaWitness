/- SPDX-License-Identifier: Apache-2.0 -/
import Lean
open Lean
/-!
# `env_diff.lean` (Doug D2467 P2)

Zero-build `.olean` interface & trust snapshotter for `tools/checks/release_changelog.py`.
Loads requested modules from `LEAN_PATH` via `importModules` and emits deterministic TSV rows:
  DECL  \t module \t name \t kind \t type_fnv64 \t val_fnv64 \t axioms \t type_str
  AXIOM \t name   (for every non-std3 axiom anywhere in the loaded environment)

NOTE (L4): FNV-1a 64 hashes over printed `Expr` are for non-adversarial change detection only,
not cryptographic integrity values.
L3: any requested module missing from `env` exits non-zero (fail-closed).
M3: every public declaration emits its sorted transitive axiom set via `Lean.CollectAxioms.collect`,
and every non-std3 axiom in the loaded environment is emitted explicitly.
-/

private def fnv64 (s : String) : String :=
  let bytes := s.toUTF8
  let rec go (i : Nat) (h : UInt64) : UInt64 :=
    if hlt : i < bytes.size then
      let b := bytes[i]'hlt
      let h' := (h ^^^ b.toUInt64) * 1099511628211
      go (i + 1) h'
    else h
  let v := go 0 14695981039346656037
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

private partial def collectDeclAxioms (env : Environment) (root : Name) : String :=
  let rec go (stack : List Name) (seen : NameSet) (axs : List String) : List String :=
    match stack with
    | [] => axs
    | n :: rest =>
        if seen.contains n then go rest seen axs
        else
          let seen' := seen.insert n
          match env.find? n with
          | none => go rest seen' axs
          | some (.axiomInfo _) => go rest seen' (toString n :: axs)
          | some ci =>
              let used := ci.getUsedConstantsAsSet.foldl (init := rest) fun acc c => c :: acc
              go used seen' axs
  let names := (go [root] {} []).mergeSort (· < ·)
  if names.isEmpty then "-" else String.intercalate "," names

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
                let ts := toString cinfo.type
                let th := fnv64 ts
                let vh := match cinfo.value? with
                  | some v => fnv64 (toString v)
                  | none   => "-"
                let ax := collectDeclAxioms env n
                let tdisp := cleanLine ts
                let tshort := if tdisp.length > 240 then (tdisp.take 240).toString ++ "..." else tdisp
                lines := lines.push s!"DECL\t{modStr}\t{n}\t{k}\t{th}\t{vh}\t{ax}\t{tshort}"
      if !missing.isEmpty then
        IO.eprintln s!"env_diff: ERROR missing module(s) in env: {String.intercalate ", " missing.toList}"
        return 1
      -- M3: scan entire loaded environment for any non-std3 axiom (incl. private / non-Export deps)
      let mut nonStd : Array String := #[]
      for (n, ci) in env.constants.map₁.toList do
        match ci with
        | .axiomInfo _ =>
            if !std3.contains n then
              nonStd := nonStd.push (toString n)
        | _ => pure ()
      for axName in nonStd.toList.mergeSort (· < ·) do
        lines := lines.push s!"AXIOM\t-\t{axName}\taxiom\t-\t-\t-\t-"
      IO.FS.writeFile outPath (String.intercalate "\n" lines.toList ++ "\n")
      return 0
