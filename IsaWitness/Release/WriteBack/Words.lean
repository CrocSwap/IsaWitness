/- SPDX-License-Identifier: Apache-2.0 -/
module
@[expose] public section
namespace IsaWitness.Release.WriteBack
set_option autoImplicit false

/-- DDI 0487 N.a C6.2.51–54 and 324–339. The size field distinguishes
CASB, CASH and CAS W/X. For RCW, bit 30 selects S and bit 31 is zero.
The acquire bit is free. Pair compares require even Rs and Rt, while
other pair operations reject register 31 in either position. -/
def decodeRelease (w : Nat) : Option Bool :=
  let size := w >>> 30
  let group := (w >>> 24) &&& 63
  let o2 := w.testBit 23
  let L := w.testBit 22
  let Rs := (w >>> 16) &&& 31
  let o0 := w.testBit 15
  let Rt2 := (w >>> 10) &&& 31
  let Rt := w &&& 31
  let evenPair := Rs % 2 == 0 && Rt % 2 == 0
  let op := (w >>> 12) &&& 15
  let mode := (w >>> 10) &&& 3
  let cas := group == 0b001000 && Rt2 == 31
  let pairClass := group == 0b011001
  let rmw := mode == 0 && (op == 9 || op == 10 || op == 11)
  if size > 3 || !w.testBit 21 then none
  else if cas && o2 then some o0                                      -- CAS, CASB, CASH
  else if cas && size < 2 && evenPair then some o0                    -- CASP
  else if size >= 2 then none
  else if pairClass && op == 0 && mode == 2 then some L               -- RCW(S)CAS
  else if pairClass && op == 0 && mode == 3 && evenPair then some L   -- RCW(S)CASP
  else if group == 0b111000 && rmw then some L                        -- RCW(S)CLR, SWP, SET
  else if pairClass && rmw && Rs != 31 && Rt != 31 then some L       -- RCW(S)CLRP, SWPP, SETP
  else none

end IsaWitness.Release.WriteBack
