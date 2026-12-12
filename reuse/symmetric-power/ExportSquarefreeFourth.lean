import LeanExport.Basic
open Lean LeanExport

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `NativeSquarefreeAtConductor}] {}
  let mods := env.header.moduleNames
  let mut common : NameHashSet := {}
  for (n, _) in env.constants do
    if let some i := env.getModuleIdxFor? n then
      let m := mods[i.toNat]!
      unless (`TauCeti).isPrefixOf m || (`PaperLib).isPrefixOf m ||
          m == `NativeSquarefreeFourth || m == `NativeSquarefreeAtConductor do
        common := common.insert n
  let base := common
  M.run env do
    initState env []
    modify fun s => {s with visitedConstants := base}
    dumpMetadata
    dumpConstant `nativeSquarefreeFourthAtConductor
