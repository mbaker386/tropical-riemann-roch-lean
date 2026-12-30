import Lean
import TropicalRR
open Lean

set_option maxHeartbeats 120000000 in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut count := 0
  for (n, c) in env.constants do
    if let some i := env.getModuleIdxFor? n then
      let m := mods[i.toNat]!
      if m == `TropicalRR || m.toString.startsWith "TropicalRR." then
        count := count + 1
        if c.isUnsafe then throwError "unsafe declaration {n} from {m}"
        for a in (← collectAxioms n) do
          unless [`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "unexpected axiom {a} for {n} from {m}"
  if count == 0 then throwError "no library declarations found"
  IO.println s!"Checked axioms of {count} project declarations."
