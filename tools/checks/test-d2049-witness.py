#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""18-plant regression suite for tools/checks/d2049_witness.lean (Doug D2189, burn-5-3007 spec)."""

import os
import subprocess
import sys
import tempfile
from pathlib import Path

LEAN = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean")
SCRIPT_DIR = Path(__file__).resolve().parent
CHECKER = SCRIPT_DIR / "d2049_witness.lean"

STANDIN_LEAN = r"""
namespace StandIn

def amb : List Nat := [0, 7]
def readsBad : List Nat := [0, 3]
def readsOk : List Nat := [3, 4]
def Start (s : Nat) : Prop := s = 5

theorem rule (reads : List Nat) (P : List Nat) (s : Nat)
    (hR : ∀ l ∈ reads, l ∈ P) (hamb : ∀ l ∈ P, l ∉ amb) (hs : Start s) : True := trivial

theorem ruleBad (P : List Nat) (s : Nat) (hR : ∀ l ∈ readsBad, l ∈ P)
    (hamb : ∀ l ∈ P, l ∉ amb) (hs : Start s) : True := trivial

theorem ruleOk (P : List Nat) (s : Nat) (hR : ∀ l ∈ readsOk, l ∈ P)
    (hamb : ∀ l ∈ P, l ∉ amb) (hs : Start s) : True := trivial

-- pStartOnly / pStartOnlyOk witness
theorem wit_startOnly : ∃ s : Nat, Start s := ⟨5, rfl⟩

-- pJoint witness
theorem wit_jointOk :
    ∃ (P : List Nat) (s : Nat),
      (∀ l ∈ readsOk, l ∈ P) ∧ (∀ l ∈ P, l ∉ amb) ∧ Start s :=
  ⟨readsOk, 5, fun _ h => h, by decide, rfl⟩

-- pJointBadSorry
theorem wit_badSorry :
    ∃ (P : List Nat) (s : Nat),
      (∀ l ∈ readsBad, l ∈ P) ∧ (∀ l ∈ P, l ∉ amb) ∧ Start s := by
  sorry

-- pJointBadAxiom
axiom fakeAxiom :
    ∃ (P : List Nat) (s : Nat),
      (∀ l ∈ readsBad, l ∈ P) ∧ (∀ l ∈ P, l ∉ amb) ∧ Start s

theorem wit_badAxiom :
    ∃ (P : List Nat) (s : Nat),
      (∀ l ∈ readsBad, l ∈ P) ∧ (∀ l ∈ P, l ∉ amb) ∧ Start s := fakeAxiom

-- pSplit witnesses
theorem wit_split1 : ∃ P : List Nat, ∀ l ∈ readsBad, l ∈ P := ⟨readsBad, fun _ h => h⟩
theorem wit_split2 : ∃ P : List Nat, ∀ l ∈ P, l ∉ amb := ⟨[], fun _ h => by cases h⟩

-- pGenericUncited witness
theorem wit_generic :
    ∃ (reads : List Nat) (P : List Nat) (s : Nat),
      (∀ l ∈ reads, l ∈ P) ∧ (∀ l ∈ P, l ∉ amb) ∧ Start s :=
  ⟨readsOk, readsOk, 5, fun _ h => h, by decide, rfl⟩

-- pStrongerVariant
theorem ruleBadExtra (P : List Nat) (s : Nat) (hR : ∀ l ∈ readsBad, l ∈ P)
    (hamb : ∀ l ∈ P, l ∉ amb) (hs : Start s) (_hx : s = 5) : True := trivial

theorem wit_stronger :
    ∃ (P : List Nat) (s : Nat),
      (∀ l ∈ readsOk, l ∈ P) ∧ (∀ l ∈ P, l ∉ amb) ∧ Start s ∧ s = 5 :=
  ⟨readsOk, 5, fun _ h => h, by decide, rfl, rfl⟩

-- pSectionInclude
section Sec
variable (P : List Nat) (hf : 3 ∈ P)
include hf
theorem ruleSecInc (s : Nat) (hamb : ∀ l ∈ P, l ∉ amb) (hs : Start s) : True := trivial
end Sec

theorem wit_secOmit :
    ∃ (P : List Nat) (s : Nat), (∀ l ∈ P, l ∉ amb) ∧ Start s :=
  ⟨[], 5, (fun _ h => by cases h), rfl⟩

-- pClassArg
class EmptyC : Prop where
  proof : False

class AllowC : Prop where
  ok : True

theorem ruleClassUnlisted [EmptyC] (s : Nat) (hs : Start s) : True := trivial
theorem wit_classUnlisted [EmptyC] : ∃ s : Nat, Start s := ⟨5, rfl⟩

theorem ruleClassAllowed [AllowC] (s : Nat) (hs : Start s) : True := trivial
theorem wit_classAllowed [AllowC] : ∃ s : Nat, Start s := ⟨5, rfl⟩

-- pAutoParam
theorem ruleAuto (s : Nat) (h : 3 ∈ readsOk := by decide) (hs : Start s) : True := trivial
theorem wit_autoOmit : ∃ s : Nat, Start s := ⟨5, rfl⟩

-- pBundle
def BundleOk (P : List Nat) : Prop := (∀ l ∈ readsOk, l ∈ P) ∧ (∀ l ∈ P, l ∉ amb)
theorem ruleBundle (P : List Nat) (h : BundleOk P) : True := trivial
theorem wit_bundleOk : ∃ P : List Nat, (∀ l ∈ readsOk, l ∈ P) ∧ (∀ l ∈ P, l ∉ amb) :=
  ⟨readsOk, fun _ h => h, by decide⟩
theorem wit_bundlePartial : ∃ P : List Nat, ∀ l ∈ readsOk, l ∈ P := ⟨readsOk, fun _ h => h⟩

-- pAlpha
theorem wit_alphaRenamed :
    ∃ (Q : List Nat) (t : Nat),
      (∀ x ∈ readsOk, x ∈ Q) ∧ (∀ y ∈ Q, y ∉ amb) ∧ Start t := wit_jointOk
theorem wit_alphaReorderAnd :
    ∃ (P : List Nat) (s : Nat),
      (∀ l ∈ P, l ∉ amb) ∧ (∀ l ∈ readsOk, l ∈ P) ∧ Start s :=
  ⟨readsOk, 5, by decide, fun _ h => h, rfl⟩
theorem wit_alphaReorderExists :
    ∃ (s : Nat) (P : List Nat),
      (∀ l ∈ readsOk, l ∈ P) ∧ (∀ l ∈ P, l ∉ amb) ∧ Start s :=
  ⟨5, readsOk, fun _ h => h, by decide, rfl⟩

-- pNoHyps
theorem closedOk : 1 + 1 = 2 := rfl
theorem closedForall (n : Nat) : n = n := rfl

-- pPropOnlyFalse
theorem falseHyp (_h : False) : True := trivial

-- L2: user theorem named eq_bar must NOT be skipped
theorem eq_bar (_h : False) : True := trivial

-- M2': heavy defeq that exhausts --max-heartbeats 1
def heavyNat : Nat → Nat
  | 0 => 0
  | n + 1 => heavyNat n + heavyNat n + 1

theorem ruleHeavy (_h : heavyNat 18 = heavyNat 18) : True := trivial
theorem wit_heavy : 262143 = heavyNat 18 := by decide

-- Hoist-closure plants (boss 08:16Z, burn-5 R1-R4)
class FakeReal (α : Type) where
  zero : α
class FakeRealLaws (α : Type) [FakeReal α] : Prop where
  ok : True
class DepOnProp (h : False) : Prop where
  ok : True

-- pRealGenericOk / pRealSpecific
theorem ruleRealGen {real : Type} [FakeReal real] [FakeRealLaws real]
    (s : Nat) (hs : Start s) : True := trivial
theorem wit_realGenOk {real : Type} [FakeReal real] [FakeRealLaws real] :
    ∃ s : Nat, Start s := ⟨5, rfl⟩
instance : FakeReal Nat where zero := 0
instance : FakeRealLaws Nat where ok := trivial
theorem wit_realSpecific : ∃ s : Nat, Start s := ⟨5, rfl⟩

-- pHoistProp (R1): allowlisted class depends on Prop hypothesis h : False -> FAIL
theorem ruleHoistProp (h : False) [DepOnProp h] (s : Nat) (hs : Start s) : True := trivial

-- pHoistOrder (R2): real -> inst -> Laws hoisted as ∀, extra binder depending on real stays ∃
theorem ruleHoistOrder {real : Type} [FakeReal real] [FakeRealLaws real]
    (f : real → Nat) (s : Nat) (hs : Start s ∧ f (FakeReal.zero) = f (FakeReal.zero)) : True := trivial
theorem wit_hoistOrder {real : Type} [FakeReal real] [FakeRealLaws real] :
    ∃ (f : real → Nat) (s : Nat), Start s ∧ f (FakeReal.zero) = f (FakeReal.zero) :=
  ⟨fun _ => 0, 5, rfl, rfl⟩

end StandIn
"""

ALIAS_LEAN = r"""
import StandIn
namespace StandInAlias
export StandIn (ruleBad)
end StandInAlias
"""

# Separate single-claim wrapper modules so each plant is isolated cleanly!
SINGLE_CLAIMS = {
    "M_ruleBad": "import StandIn\nnamespace M_ruleBad\nexport StandIn (ruleBad)\nend M_ruleBad\n",
    "M_ruleOk": "import StandIn\nnamespace M_ruleOk\nexport StandIn (ruleOk)\nend M_ruleOk\n",
    "M_rule": "import StandIn\nnamespace M_rule\nexport StandIn (rule)\nend M_rule\n",
    "M_sec": "import StandIn\nnamespace M_sec\nexport StandIn (ruleSecInc)\nend M_sec\n",
    "M_clsBad": "import StandIn\nnamespace M_clsBad\nexport StandIn (ruleClassUnlisted)\nend M_clsBad\n",
    "M_clsOk": "import StandIn\nnamespace M_clsOk\nexport StandIn (ruleClassAllowed)\nend M_clsOk\n",
    "M_auto": "import StandIn\nnamespace M_auto\nexport StandIn (ruleAuto)\nend M_auto\n",
    "M_bundle": "import StandIn\nnamespace M_bundle\nexport StandIn (ruleBundle)\nend M_bundle\n",
    "M_closed": "import StandIn\nnamespace M_closed\nexport StandIn (closedOk closedForall)\nend M_closed\n",
    "M_false": "import StandIn\nnamespace M_false\nexport StandIn (falseHyp)\nend M_false\n",
    "M_shield": "import StandIn\nnamespace M_shield\nexport StandIn (closedOk ruleBad)\nend M_shield\n",
    "M_eqName": "import StandIn\nnamespace M_eqName\nexport StandIn (eq_bar)\nend M_eqName\n",
    "M_budget": "import StandIn\nnamespace M_budget\nexport StandIn (ruleHeavy ruleOk)\nend M_budget\n",
    "M_nsHost": "import StandIn\nnamespace UnrelatedNs\ntheorem ruleNs (s : Nat) (hs : StandIn.Start s) : True := trivial\nend UnrelatedNs\n",
    "M_realGen": "import StandIn\nnamespace M_realGen\nexport StandIn (ruleRealGen)\nend M_realGen\n",
    "M_hoistProp": "import StandIn\nnamespace M_hoistProp\nexport StandIn (ruleHoistProp)\nend M_hoistProp\n",
    "M_hoistOrder": "import StandIn\nnamespace M_hoistOrder\nexport StandIn (ruleHoistOrder)\nend M_hoistOrder\n",
    "M_sparse": """import StandIn
namespace StandIn
theorem foo._sparseCasesOn_1.else_eq (n : Nat) (h : n = 0) : True := trivial
theorem foo.else_eq (n : Nat) (h : n = 0) : True := trivial
end StandIn
""",
    "M_axCycle": """import StandIn
namespace StandIn
def badCycleNat : Nat := sorry
mutual
  inductive CycA : Type where
    | mk : CycB → CycA
    | leaf : Fin (badCycleNat + 1) → CycA
  inductive CycB : Type where
    | mk : CycA → CycB
end
theorem ruleCycA (n : Nat) (h : n = 0) : True := trivial
theorem ruleCycB (n : Nat) (h : n = 0) : True := trivial
theorem wit_cycA : ∃ n : Nat, n = 0 := by
  have _ : Type := CycA
  exact ⟨0, rfl⟩
theorem wit_cycB : ∃ n : Nat, n = 0 := by
  have _ : Type := CycB
  exact ⟨0, rfl⟩
end StandIn
""",
}


def run_checker(tmp: Path, mods: list[str], reg_text: str, allowlist: str = "",
                baseline_text: str = "", cited_mods: str = "", max_hb: str = "",
                check_all_rows: bool = False, check_keys: str = "", cited_legacy_allow: str = ""):
    reg = tmp / "reg.tsv"
    reg.write_text(reg_text)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(tmp)
    cmd = [LEAN, "--run", str(CHECKER), "--registry", str(reg)]
    if baseline_text:
        base = tmp / "base.tsv"
        base.write_text(baseline_text)
        cmd += ["--baseline", str(base)]
    if cited_mods:
        cmd += ["--cited-mods", cited_mods]
    if cited_legacy_allow:
        cmd += ["--cited-legacy-allow", cited_legacy_allow]
    if allowlist:
        cmd += ["--allowlist", allowlist]
    if max_hb:
        cmd += ["--max-heartbeats", max_hb]
    if check_all_rows:
        cmd += ["--check-all-rows"]
    if check_keys:
        cmd += ["--check-keys", check_keys]
    cmd += mods
    return subprocess.run(cmd, env=env, capture_output=True, text=True)


def main():
    with tempfile.TemporaryDirectory(prefix="d2189-plants-") as td:
        tmp = Path(td)
        env = os.environ.copy()
        env["LEAN_PATH"] = str(tmp)

        # Build StandIn.olean, StandInAlias.olean, and single-claim wrappers
        (tmp / "StandIn.lean").write_text(STANDIN_LEAN)
        r = subprocess.run([LEAN, f"--root={tmp}", "-o", str(tmp / "StandIn.olean"), str(tmp / "StandIn.lean")],
                           env=env, capture_output=True, text=True)
        if r.returncode != 0:
            print("Failed to build StandIn.lean:", r.stdout, r.stderr)
            sys.exit(2)

        (tmp / "StandInAlias.lean").write_text(ALIAS_LEAN)
        r = subprocess.run([LEAN, f"--root={tmp}", "-o", str(tmp / "StandInAlias.olean"), str(tmp / "StandInAlias.lean")],
                           env=env, capture_output=True, text=True)
        if r.returncode != 0:
            print("Failed to build StandInAlias.lean:", r.stdout, r.stderr)
            sys.exit(2)

        for name, src in SINGLE_CLAIMS.items():
            (tmp / f"{name}.lean").write_text(src)
            r = subprocess.run([LEAN, f"--root={tmp}", "-o", str(tmp / f"{name}.olean"), str(tmp / f"{name}.lean")],
                               env=env, capture_output=True, text=True)
            if r.returncode != 0:
                print(f"Failed to build {name}.lean:", r.stdout, r.stderr)
                sys.exit(2)

        # (plant_name, mods, reg_text, allowlist, expect_ok, must_contain)
        tests = [
            ("pStartOnly", ["M_ruleBad"],
             "StandIn.ruleBad\tStandIn.wit_startOnly\tjoint\tstart-only\n", "", False, "not defeq"),
            ("pStartOnlyOk", ["M_ruleOk"],
             "StandIn.ruleOk\tStandIn.wit_startOnly\tjoint\tstart-only\n", "", False, "not defeq"),
            ("pJoint", ["M_ruleOk"],
             "StandIn.ruleOk\tStandIn.wit_jointOk\tjoint\tjoint\n", "", True, "OK\t"),
            ("pJointBadSorry", ["M_ruleBad"],
             "StandIn.ruleBad\tStandIn.wit_badSorry\tjoint\tsorry\n", "", False, "sorryAx"),
            ("pJointBadAxiom", ["M_ruleBad"],
             "StandIn.ruleBad\tStandIn.wit_badAxiom\tjoint\taxiom\n", "", False, "fakeAxiom"),
            ("pSplit", ["M_ruleBad"],
             "StandIn.ruleBad\tStandIn.wit_split1\tjoint\ts1\nStandIn.ruleBad\tStandIn.wit_split2\tjoint\ts2\n",
             "", False, "duplicate registry row"),
            ("pOtherInstance", ["M_rule"],
             "StandIn.rule\tStandIn.wit_generic\tjoint\tg\nStandIn.rule@StandIn.readsBad\tStandIn.wit_jointOk\tcited\tbad\n",
             "", False, "not defeq"),
            ("pOtherInstanceOk", ["M_rule"],
             "StandIn.rule\tStandIn.wit_generic\tjoint\tg\nStandIn.rule@StandIn.readsOk\tStandIn.wit_jointOk\tcited\tok\n",
             "", True, "OK\t"),
            ("pGenericUncited", ["M_rule"],
             "StandIn.rule\tStandIn.wit_generic\tjoint\tg\n", "", True, "INFO\tgeneric\t"),
            ("pStrongerVariant", ["M_ruleBad"],
             "StandIn.ruleBadExtra\tStandIn.wit_stronger\tjoint\tsibling\n", "", False, "no witness registered"),
            ("pExportAlias", ["StandInAlias"],
             "", "", False, "via export alias StandInAlias.ruleBad"),
            ("pSectionInclude", ["M_sec"],
             "StandIn.ruleSecInc\tStandIn.wit_secOmit\tjoint\tomit-hf\n", "", False, "not defeq"),
            ("pClassArgUnlisted", ["M_clsBad"],
             "StandIn.ruleClassUnlisted\tStandIn.wit_classUnlisted\tjoint\tunlisted\n", "", False, "not defeq"),
            ("pClassArgAllowed", ["M_clsOk"],
             "StandIn.ruleClassAllowed\tStandIn.wit_classAllowed\tjoint\tallowed\n",
             "StandIn.AllowC", True, "INFO\tallowlist\tStandIn.ruleClassAllowed\tStandIn.AllowC"),
            ("pAutoParam", ["M_auto"],
             "StandIn.ruleAuto\tStandIn.wit_autoOmit\tjoint\tomit-auto\n", "", False, "not defeq"),
            ("pBundleOk", ["M_bundle"],
             "StandIn.ruleBundle\tStandIn.wit_bundleOk\tjoint\tbundle-ok\n", "", True, "OK\t"),
            ("pBundlePartial", ["M_bundle"],
             "StandIn.ruleBundle\tStandIn.wit_bundlePartial\tjoint\tbundle-part\n", "", False, "not defeq"),
            ("pAlphaRenamed", ["M_ruleOk"],
             "StandIn.ruleOk\tStandIn.wit_alphaRenamed\tjoint\talpha\n", "", True, "OK\t"),
            ("pAlphaReorderAnd", ["M_ruleOk"],
             "StandIn.ruleOk\tStandIn.wit_alphaReorderAnd\tjoint\treorder-and\n", "", False, "not defeq"),
            ("pAlphaReorderExists", ["M_ruleOk"],
             "StandIn.ruleOk\tStandIn.wit_alphaReorderExists\tjoint\treorder-ex\n", "", False, "not defeq"),
            ("pNoHyps", ["M_closed"],
             "", "", True, "closed (no Prop hypotheses)"),
            ("pPropOnlyFalse", ["M_false"],
             "", "", False, "no witness registered"),
            ("pWitnessShield", ["M_shield"],
             "StandIn.closedOk\tStandIn.ruleBad\tjoint\tshield\n", "", False, "closed claim takes no witness row"),
            ("pOpenNoRuling", ["M_ruleBad"],
             "StandIn.ruleBad\t-\topen\ttodo\n", "", False, "requires Doug ruling id"),
            ("pOpenRuled", ["M_ruleBad"],
             "StandIn.ruleBad\t-\topen\tD2189 pre-existing debt\n", "", True, "WARN\tOPEN\t"),
            ("pEqNameNotSkipped", ["M_eqName"],
             "", "", False, "no witness registered"),
        ]

        passed = 0
        failed = 0
        for name, mods, reg_text, allowlist, expect_ok, must_contain in tests:
            res = run_checker(tmp, mods, reg_text, allowlist)
            got_ok = (res.returncode == 0)
            out = res.stdout + res.stderr
            ok = (got_ok == expect_ok) and (must_contain in out)
            status = "PASS" if ok else "FAIL"
            print(f"  [{status}] {name:22s} expect_ok={str(expect_ok):5s} got_ok={str(got_ok):5s}")
            if not ok:
                failed += 1
                print("    OUTPUT:", out.strip())
            else:
                passed += 1

        # Extra tests for M2' (pBudget), LOW (pUnusedRow), and Ratchet (3 cases)
        extra_tests = [
            ("pBudget", ["M_budget"],
             "StandIn.ruleHeavy\tStandIn.wit_heavy\tjoint\theavy\n"
             "StandIn.ruleOk\tStandIn.wit_jointOk\tjoint\tok\n",
             "", "", "", "1", False, ["heartbeat budget exhausted", "OK\tM_budget\tStandIn.ruleOk", "SUMMARY\t"]),
            ("pUnusedRow", ["M_ruleOk"],
             "StandIn.ruleOk\tStandIn.wit_jointOk\tjoint\tok\n"
             "StandIn.typoClaim\tStandIn.wit_jointOk\tjoint\ttypo\n",
             "", "", "", "", True, ["WARN\tUNUSED\tStandIn.typoClaim"]),
            ("pBaselineLegacyOk", ["M_ruleBad"],
             "", "", "StandIn.ruleBad\tM_ruleBad\tlegacy\n", "", "", True, ["WARN\tBASELINE\t", "baseline=1"]),
            ("pRatchetMustRemove", ["M_ruleOk"],
             "StandIn.ruleOk\tStandIn.wit_jointOk\tjoint\tok\n",
             "", "StandIn.ruleOk\tM_ruleOk\tlegacy\n", "", "", False, ["must be removed from baseline"]),
            ("pKnownVacuousCited", ["M_ruleBad"],
             "", "", "StandIn.ruleBad\tM_ruleBad\tknown-vacuous\n", "M_ruleBad", "", False, ["KNOWN-VACUOUS theorem may not be cited"]),
        ]
        for name, mods, reg_text, allowlist, base_text, cited_m, max_hb, expect_ok, must_list in extra_tests:
            res = run_checker(tmp, mods, reg_text, allowlist, base_text, cited_m, max_hb)
            got_ok = (res.returncode == 0)
            out = res.stdout + res.stderr
            ok = (got_ok == expect_ok) and all(m in out for m in must_list)
            status = "PASS" if ok else "FAIL"
            print(f"  [{status}] {name:22s} expect_ok={str(expect_ok):5s} got_ok={str(got_ok):5s}")
            if not ok:
                failed += 1
                print("    OUTPUT:", out.strip())
            else:
                passed += 1

        # T2 follow-up plant: pRegistryOnlyNs (namespace != module, wrong witness, --check-all-rows)
        res = run_checker(tmp, ["M_nsHost"],
                          "UnrelatedNs.ruleNs\tStandIn.wit_badSorry\tjoint\tns-mismatch\n",
                          check_all_rows=True)
        out = res.stdout + res.stderr
        ok = (res.returncode != 0) and ("UnrelatedNs.ruleNs" in out) and ("not defeq" in out)
        print(f"  [{'PASS' if ok else 'FAIL'}] {'pRegistryOnlyNs':22s} expect_ok=False got_ok={str(res.returncode == 0):5s}")
        if ok:
            passed += 1
        else:
            failed += 1
            print("    OUTPUT:", out.strip())

        # Hoist-closure plants (R1-R4)
        hoist_cases = [
            ("pRealGenericOk", ["M_realGen"],
             "StandIn.ruleRealGen\tStandIn.wit_realGenOk\tjoint\treal-indep\n",
             "StandIn.FakeRealLaws", True, ["OK\t", "INFO\thoisted\tStandIn.ruleRealGen\treal,"]),
            ("pRealSpecific", ["M_realGen"],
             "StandIn.ruleRealGen\tStandIn.wit_realSpecific\tjoint\tspecific-real\n",
             "StandIn.FakeRealLaws", False, ["not defeq"]),
            ("pHoistProp", ["M_hoistProp"],
             "", "StandIn.DepOnProp", False, ["depends on hypothesis", "cannot hoist"]),
            ("pHoistOrder", ["M_hoistOrder"],
             "StandIn.ruleHoistOrder\tStandIn.wit_hoistOrder\tjoint\torder\n",
             "StandIn.FakeRealLaws", True, ["OK\t", "INFO\thoisted\tStandIn.ruleHoistOrder\treal,"]),
        ]
        for name, mods, reg_text, alw, expect_ok, must_list in hoist_cases:
            res = run_checker(tmp, mods, reg_text, allowlist=alw)
            out = res.stdout + res.stderr
            ok = ((res.returncode == 0) == expect_ok) and all(m in out for m in must_list)
            print(f"  [{'PASS' if ok else 'FAIL'}] {name:22s} expect_ok={str(expect_ok):5s} got_ok={str(res.returncode == 0):5s}")
            if ok:
                passed += 1
            else:
                failed += 1
                print("    OUTPUT:", out.strip())

        # burn-5 MED: removing allowlisted class causes previously forall-witnessed row to FAIL under --check-all-rows
        res = run_checker(tmp, ["M_realGen"],
                          "StandIn.ruleRealGen\tStandIn.wit_realGenOk\tjoint\treal-indep\n",
                          allowlist="", check_all_rows=True)
        out = res.stdout + res.stderr
        ok = (res.returncode != 0) and ("StandIn.ruleRealGen" in out) and ("FAIL\t" in out)
        print(f"  [{'PASS' if ok else 'FAIL'}] {'pAllowlistShrink':22s} expect_ok=False got_ok={str(res.returncode == 0):5s}")
        if ok:
            passed += 1
        else:
            failed += 1
            print("    OUTPUT:", out.strip())

        # boss: registry row naming unknown/nonexistent claim constant must FAIL at its own land (--check-keys)
        res = run_checker(tmp, ["M_realGen"],
                          "StandIn.nonexistent_claim_xyz\tStandIn.wit_realGenOk\tjoint\tdangling\n",
                          check_keys="StandIn.nonexistent_claim_xyz")
        out = res.stdout + res.stderr
        ok = (res.returncode != 0) and ("StandIn.nonexistent_claim_xyz" in out) and ("claim constant not found" in out)
        print(f"  [{'PASS' if ok else 'FAIL'}] {'pUnknownClaimAtLand':22s} expect_ok=False got_ok={str(res.returncode == 0):5s}")
        if ok:
            passed += 1
        else:
            failed += 1
            print("    OUTPUT:", out.strip())

        # boss: with run-wide axiom cache on, a good std3 row followed by a row reaching sorryAx must still FAIL
        res = run_checker(tmp, ["M_ruleOk", "M_ruleBad"],
                          "StandIn.ruleOk\tStandIn.wit_jointOk\tjoint\tgood-first\n"
                          "StandIn.ruleBad\tStandIn.wit_badSorry\tjoint\tbad-second\n")
        out = res.stdout + res.stderr
        ok = (res.returncode != 0) and ("OK\tM_ruleOk\tStandIn.ruleOk" in out) and ("FAIL\tM_ruleBad\tStandIn.ruleBad" in out) and ("sorryAx" in out)
        print(f"  [{'PASS' if ok else 'FAIL'}] {'pAxCacheBadAfterGood':22s} expect_ok=False got_ok={str(res.returncode == 0):5s}")
        if ok:
            passed += 1
        else:
            failed += 1
            print("    OUTPUT:", out.strip())

        # reviewer-2 MED: mutual-cycle SCC soundness in BOTH orders (A then B, B then A)
        for cname, reg_c in [
            ("pAxCacheCycleAB",
             "StandIn.ruleCycA\tStandIn.wit_cycA\tjoint\tcycA\n"
             "StandIn.ruleCycB\tStandIn.wit_cycB\tjoint\tcycB\n"),
            ("pAxCacheCycleBA",
             "StandIn.ruleCycB\tStandIn.wit_cycB\tjoint\tcycB\n"
             "StandIn.ruleCycA\tStandIn.wit_cycA\tjoint\tcycA\n"),
        ]:
            res = run_checker(tmp, ["M_axCycle"], reg_c)
            out = res.stdout + res.stderr
            ok = (res.returncode != 0
                  and "FAIL\tM_axCycle\tStandIn.ruleCycA" in out
                  and "FAIL\tM_axCycle\tStandIn.ruleCycB" in out
                  and out.count("sorryAx") >= 2)
            print(f"  [{'PASS' if ok else 'FAIL'}] {cname:22s} expect_ok=False got_ok={str(res.returncode == 0):5s}")
            if ok:
                passed += 1
            else:
                failed += 1
                print("    OUTPUT:", out.strip())

        # D2274 hygiene: _sparseCasesOn_<digits>.else_eq skipped, user foo.else_eq NOT skipped
        res = run_checker(tmp, ["M_sparse"], "")
        out = res.stdout + res.stderr
        ok_skip = ("_sparseCasesOn_1.else_eq" not in out)
        ok_keep = (res.returncode != 0 and "FAIL\tM_sparse\tStandIn.foo.else_eq" in out)
        for pname, ok_p in [("pSparseCasesOnSkip", ok_skip), ("pUserElseEqNotSkipped", ok_keep)]:
            print(f"  [{'PASS' if ok_p else 'FAIL'}] {pname:22s} expect_ok={str(pname == 'pSparseCasesOnSkip'):5s} got_ok={str(ok_p if pname == 'pSparseCasesOnSkip' else not ok_p):5s}")
            if ok_p:
                passed += 1
            else:
                failed += 1
                print("    OUTPUT:", out.strip())

        # reviewer-2 MED on isaw 7f5b649c1: tools/d2049-coverage.tsv rows are checked as registry rows
        # on swapped registries (rwcheck.d2049_coverage_passes); a bad coverage row must FAIL.
        import importlib.util
        spec = importlib.util.spec_from_file_location("rwcheck", SCRIPT_DIR / "rwcheck.py")
        rw = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(rw)
        reg_ok = "StandIn.ruleOk\tStandIn.wit_jointOk\tjoint\treg\tsynthesized\n"
        for cname, cov, expect_ok, must in [
            ("covOk", "StandIn.ruleOk\tStandIn.wit_jointOk\tjoint\tcov\tsynthesized\n", True, "OK\t"),
            ("covMissing", "StandIn.ruleOk\tStandIn.wit_missing_xyz\tjoint\tcov\tsynthesized\n",
             False, "not found"),
            ("covWrongClaim", "StandIn.ruleOk\tStandIn.wit_startOnly\tjoint\tcov\tsynthesized\n",
             False, "not defeq"),
        ]:
            errs, passes, claims = rw.d2049_coverage_passes(reg_ok, cov)
            res = run_checker(tmp, ["M_ruleOk"], passes[0], check_keys=",".join(claims))
            out = res.stdout + res.stderr
            got_ok = res.returncode == 0 and not errs
            ok = (got_ok == expect_ok) and (must in out) and len(passes) == 1 and claims == ["StandIn.ruleOk"]
            print(f"  [{'PASS' if ok else 'FAIL'}] {cname:22s} expect_ok={str(expect_ok):5s} got_ok={str(got_ok):5s}")
            if ok:
                passed += 1
            else:
                failed += 1
                print("    OUTPUT:", out.strip())
        for cname, cov, must in [
            ("covNoRegistryRow", "StandIn.ruleZzz\tStandIn.wit_jointOk\tjoint\tcov\tsynthesized\n",
             "claim has no registry row"),
            ("covMalformed", "StandIn.ruleOk\tStandIn.wit_jointOk\tjoint\tcov\n", "malformed row"),
            ("covBadKind", "StandIn.ruleOk\tStandIn.wit_jointOk\tjoint\tcov\thandwritten\n", "malformed row"),
        ]:
            errs, passes, claims = rw.d2049_coverage_passes(reg_ok, cov)
            ok = bool(errs) and must in errs[0] and not passes
            print(f"  [{'PASS' if ok else 'FAIL'}] {cname:22s} expect_ok=False got_ok={str(not errs):5s}")
            if ok:
                passed += 1
            else:
                failed += 1
                print("    ERRS:", errs)
        # two coverage rows for one claim: two passes, each swapping in one row
        errs, passes, claims = rw.d2049_coverage_passes(
            reg_ok, "StandIn.ruleOk\tStandIn.wit_jointOk\tjoint\tc1\tsynthesized\n"
                    "StandIn.ruleOk\tStandIn.wit_startOnly\tjoint\tc2\tsynthesized\n")
        res = [run_checker(tmp, ["M_ruleOk"], p, check_keys="StandIn.ruleOk") for p in passes]
        ok = (not errs and len(passes) == 2 and res[0].returncode == 0 and res[1].returncode != 0
              and "not defeq" in res[1].stdout + res[1].stderr)
        print(f"  [{'PASS' if ok else 'FAIL'}] {'covTwoRowsSecondBad':22s} expect_ok=False got_ok={str(not ok):5s}")
        if ok:
            passed += 1
        else:
            failed += 1

        # D2274(4): cited-exports clause — legacy baseline FAILs in cited modules unless in
        # --cited-legacy-allow; uncited legacy still passes; cited joint witness passes.
        base_leg = "StandIn.ruleOk\tM_ruleOk\tlegacy\n"
        for cname, cmods, callow, reg_t, expect_ok, must in [
            ("pCitedLegacyFail", "M_ruleOk", "", "", False, "cited export may not use legacy baseline"),
            ("pUncitedLegacyStillOk", "", "", "", True, "WARN\tBASELINE\t"),
            ("pCitedLegacySingleAllow", "M_ruleOk", "StandIn.ruleOk", "", True, "WARN\tCITED_LEGACY\t"),
            ("pCitedLegacyOtherStillFail", "M_ruleOk", "StandIn.otherRule", "", False, "cited export may not use legacy baseline"),
            ("pCitedJointWitnessOk", "M_ruleOk", "", "StandIn.ruleOk\tStandIn.wit_jointOk\tjoint\tD2274\n", True, "OK\t"),
        ]:
            btxt = "" if reg_t else base_leg
            res = run_checker(tmp, ["M_ruleOk"], reg_t, baseline_text=btxt,
                              cited_mods=cmods, cited_legacy_allow=callow)
            out = res.stdout + res.stderr
            got_ok = (res.returncode == 0)
            ok = (got_ok == expect_ok) and (must in out)
            print(f"  [{'PASS' if ok else 'FAIL'}] {cname:26s} expect_ok={str(expect_ok):5s} got_ok={str(got_ok):5s}")
            if ok:
                passed += 1
            else:
                failed += 1
                print("    OUTPUT:", out.strip())

        # burn-5 C1(c): adding an untouched module that holds a legacy row to cited-mods
        # triggers rwcheck to scan it (d2049_cited_mods_for_scan) and FAILs C17.
        scan_mods = rw.d2049_cited_mods_for_scan(["tools/d2049-cited-mods.txt"], "M_ruleOk\n", {"M_ruleOk"})
        res_c1 = run_checker(tmp, sorted(scan_mods), "", baseline_text="StandIn.ruleOk\tM_ruleOk\tlegacy\n",
                             cited_mods=",".join(sorted(scan_mods)))
        out_c1 = res_c1.stdout + res_c1.stderr
        ok_c1 = (scan_mods == {"M_ruleOk"} and res_c1.returncode != 0
                 and "cited export may not use legacy baseline" in out_c1
                 and not rw.d2049_cited_mods_for_scan(["README.md"], "M_ruleOk\n", {"M_ruleOk"}))
        print(f"  [{'PASS' if ok_c1 else 'FAIL'}] {'pCitedModsListChange':26s} expect_ok=False got_ok={str(res_c1.returncode == 0):5s}")
        if ok_c1:
            passed += 1
        else:
            failed += 1
            print("    OUTPUT:", out_c1.strip())

        # burn-5 LOW: tools/d2049-cited-legacy.txt is shrink-only (adding a row FAILs; removing passes)
        errs_add = rw.d2049_cited_legacy_check("A.x\n", "A.x\nB.y\n")
        errs_del = rw.d2049_cited_legacy_check("A.x\nB.y\n", "A.x\n")
        ok_shr = (len(errs_add) == 1 and "shrink-only" in errs_add[0] and not errs_del)
        print(f"  [{'PASS' if ok_shr else 'FAIL'}] {'pCitedLegacyShrinkOnly':26s} expect_ok=True  got_ok={str(ok_shr):5s}")
        if ok_shr:
            passed += 1
        else:
            failed += 1
            print("    ERRS:", errs_add, errs_del)

        # reviewer-2 LOW-1 on 605a861d7: a REAL module tree for rwcheck.d2049_coverage_check, with
        # the claims in Umb.Claims under an umbrella Umb, registry witnesses in Umb.Wit and the
        # coverage witness in Umb.Cov. The pass must load Umb.Claims (not the umbrella) and the
        # sibling's registry witness; a good coverage row passes, a wrong-claim one FAILs.
        import collections, shutil, types
        rule = ("(P : List Nat) (s : Nat) (hR : ∀ l ∈ StandIn.readsOk, l ∈ P)\n"
                "    (hamb : ∀ l ∈ P, l ∉ StandIn.amb) (hs : StandIn.Start s) : True := trivial\n")
        wty = (": ∃ (P : List Nat) (s : Nat),\n    (∀ l ∈ StandIn.readsOk, l ∈ P) ∧ (∀ l ∈ P, l ∉ StandIn.amb) ∧"
               " StandIn.Start s :=\n  ⟨StandIn.readsOk, 5, fun _ h => h, by decide, rfl⟩\n")
        umb = {
            "Umb/Claims": "import StandIn\nnamespace Umb\ntheorem ruleC " + rule + "theorem ruleS " + rule
                          + "end Umb\n",
            "Umb": "import Umb.Claims\n",
            "Umb/Wit": "import StandIn\nnamespace Umb.Wit\ntheorem wit_C " + wty + "theorem wit_S " + wty
                       + "end Umb.Wit\n",
            "Umb/Cov": "import StandIn\nnamespace Umb.Cov\ntheorem wit_Ccov " + wty
                       + "theorem wit_bad : ∃ s : Nat, StandIn.Start s := ⟨5, rfl⟩\nend Umb.Cov\n",
        }
        (tmp / "Umb").mkdir(exist_ok=True)
        for m in ("Umb/Claims", "Umb", "Umb/Wit", "Umb/Cov"):
            (tmp / (m + ".lean")).write_text(umb[m])
            r = subprocess.run([LEAN, f"--root={tmp}", "-o", str(tmp / (m + ".olean")), str(tmp / (m + ".lean"))],
                               env=env, capture_output=True, text=True)
            if r.returncode != 0:
                print(f"Failed to build {m}.lean:", r.stdout, r.stderr)
                sys.exit(2)
        utree = types.SimpleNamespace(modules={m.replace("/", "."): types.SimpleNamespace(path=tmp / (m + ".lean"))
                                               for m in umb})
        (tmp / "tools").mkdir(exist_ok=True)
        (tmp / "tools" / "d2049-witnesses.tsv").write_text(
            "Umb.ruleC\tUmb.Wit.wit_C\tjoint\treg\tsynthesized\n"
            "Umb.ruleS\tUmb.Wit.wit_S\tjoint\treg\tsynthesized\n")
        (tmp / "tools" / "d2049-baseline.tsv").write_text("")
        real_run = subprocess.run
        seen = []
        def lean_run(cmd, **kw):   # rwcheck runs `lake env lean ...` in the worktree: the suite's lean here
            if cmd[:3] == ["lake", "env", "lean"]:
                cmd = [LEAN] + cmd[3:]
                seen.append(cmd)
                kw = dict(kw, env=env)
            return real_run(cmd, **kw)
        rw.subprocess = types.SimpleNamespace(run=lean_run, TimeoutExpired=subprocess.TimeoutExpired)
        for cname, cov, expect_ok in [
            ("covUmbrellaOk", "Umb.ruleC\tUmb.Cov.wit_Ccov\tjoint\tcov\tsynthesized\n", True),
            ("covUmbrellaWrong", "Umb.ruleC\tUmb.Cov.wit_bad\tjoint\tcov\tsynthesized\n", False),
        ]:
            (tmp / "tools" / "d2049-coverage.tsv").write_text(cov)
            v2, facts2 = collections.defaultdict(list), {}
            seen.clear()
            rw.d2049_coverage_check(str(tmp), tmp, utree, ["tools/d2049-coverage.tsv"], set(),
                                    tmp / "tools" / "d2049-witnesses.tsv",
                                    tmp / "tools" / "d2049-baseline.tsv",
                                    tmp / "tools" / "d2049-allowlist.txt", v2, facts2)
            got_ok = not v2["C17 d2049-coverage"]
            loaded = seen[0] if seen else []
            sel_ok = "Umb.Claims" in loaded and "Umb.Wit" in loaded and "Umb" not in loaded
            ok = got_ok == expect_ok and sel_ok and (expect_ok or "not defeq" in " ".join(v2["C17 d2049-coverage"]))
            print(f"  [{'PASS' if ok else 'FAIL'}] {cname:22s} expect_ok={str(expect_ok):5s} got_ok={str(got_ok):5s}")
            if ok:
                passed += 1
            else:
                failed += 1
                print("    CMD:", loaded, "\n    VERDICTS:", dict(v2), "\n    FACTS:", facts2)
        rw.subprocess = subprocess


        print(f"\nPlants summary: {passed}/{passed + failed} passed")
        sys.exit(0 if failed == 0 else 1)


if __name__ == "__main__":
    main()
