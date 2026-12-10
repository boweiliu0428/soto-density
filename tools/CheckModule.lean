import LeanChecker

open Lean in
unsafe def checkSelectedModule : IO Unit := do
  let some name ← IO.getEnv "LEAN_VERIFY_MODULE" | throw (IO.userError "Missing module name")
  initSearchPath (← findSysroot)
  replayFromImports name.toName
  IO.println s!"Replaying {name}"

#eval checkSelectedModule
