import LeanChecker

/-!
# Kernel replay for one compiled module

Pass one full module name in PAPERLEAN_REPLAY. The caller can
iterate over the library in separate processes to bound memory.
This file is independent of the proof library.
-/

open Lean

#eval show IO Unit from do
  let some moduleName ← IO.getEnv "PAPERLEAN_REPLAY" |
    IO.println "Use lake env lean --run scripts/ReplayAll.lean to check the library"
    return
  let name := moduleName.toName
  unless (`PaperLean).isPrefixOf name do
    throw (IO.userError "Expected a module in PaperLean")
  replayFromImports name
  IO.println s!"Replayed {name}"
