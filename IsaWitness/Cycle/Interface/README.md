# Cycle/Interface Notes

## SUSPECT-VACUOUS (D1243 / D1244)

C2f rejects comment insertions inside frozen `[F]` declarations (`L6DataTrace.lean`), so these notices are recorded here per D1244:

- `IsaWitness/Cycle/Interface/L6DataTrace.lean` (`NoSveDataEvents`, `L6DataTraceFacts.orderedCut_noSve`):
  `-- SUSPECT-VACUOUS (D1243): identity/all-True; do not use; see NoSveDataEventsV2`
- `IsaWitness/Cycle/Interface/L6Routes.lean` (`L6RoutesFacts.zeroWalk_kept`):
  `-- SUSPECT-VACUOUS (D1243): identity/all-True; do not use; see NoSveDataEventsV2`
