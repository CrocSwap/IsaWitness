module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre3
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre3
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
public meta import Lean

/-! `#sys_gen_t f`: the stock root statement in terminal mode (`okT`), stock driver (decision 142 `wrs`: a terminal
register write needs no `W` membership). -/

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Lean Elab Command Meta in
elab "#sys_gen_t " roots:ident* : command => do
  let hb := min 4000000 ((← IO.getEnv "SYS_GEN_HB").bind String.toNat? |>.getD 400000)
  liftTermElabM <| for n in sysStopList ++ (← sysEnvStop) ++ sysAlwaysInline do
    addMarker `failS n
    addMarker `failW n
  for r in roots do
    let n := r.getId
    let t0 ← IO.monoMsNow
    let ok ← liftTermElabM do
      let mut tried : List (Name × Nat) := []
      let mut res := false
      for _ in [0:40] do
        let a ← sysAttemptSafe n 1 `okT hb
        logLine s!"{n}\tm1\t{if a.1 then "OK" else "--"}\t{(← IO.monoMsNow) - t0}\t{a.2.2.2}"
        if a.1 then res := true; break
        let fresh := a.2.1.filter (fun m => !tried.contains m)
        if fresh.isEmpty then break
        for (g, gm) in fresh do
          tried := (g, gm) :: tried
          discard <| sysEnsure g gm hb [n]
      pure res
    logInfo m!"#sys_gen_t {n}: {if ok then "T" else "FAIL"} ({(← IO.monoMsNow) - t0} ms)"

end IsaWitness.Std.Cycle.Proof.SysGen
