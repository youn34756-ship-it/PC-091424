import Lean.Replay
import Lean.CoreM
open Lean
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let some k := args.idxOf? "--" | throw <| IO.userError "separator missing"
  let deps := (args.take k).toArray.map (fun x => ({module := x.toName} : Import))
  let mods := (args.drop (k+1)).toArray.map (fun x => ({module := x.toName} : Import))
  IO.println s!"Checking {mods.size} project modules over {deps.size} direct external imports"
  Lean.withImportModules deps {} fun base => do
    Lean.withImportModules mods {} fun env => do
      let mut news := {}
      let mut count := 0
      for (n,v) in env.constants.map₁ do
        if !base.contains n then
          news := news.insert n v
          count := count + 1
      if count < mods.size then throw <| IO.userError "Incomplete replay"
      discard <| base.toKernelEnv.replay news
      IO.println s!"Kernel replay passed for {count} declarations."
