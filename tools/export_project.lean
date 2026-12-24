import LeanExport.Basic
/-!
Emit the transitive proof closure of every safe project declaration, including
internal names. Choose the roots by module membership, never by namespace.
Machine-readable progress goes to stderr. Only the Lean export goes to stdout.
-/
open Lean LeanExport

def main (args : List String) : IO Unit := do
  let [target] := args | throw <| IO.userError "expected the entry module"
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := target.toName}] {}
  let mut roots := #[]
  let mut mods := 0
  let mut thms := 0
  let mut generated := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mod.toString.startsWith "Torus" do continue
    mods := mods + 1
    for ci in data.constants do
      if ci.isAxiom then throw <| IO.userError s!"Project axiom: {ci.name}"
      let isPartial := match ci with
        | .defnInfo d => d.safety == .partial
        | _ => false
      if ci.isUnsafe || isPartial then
        -- Skip only generated execution helpers. If a checked term refers to
        -- a partial definition the ordinary recursive export will still
        -- include it and NanoDa will refuse the stream.
        unless !ci.isTheorem &&
            ((ci.isUnsafe && ci.name.toString.endsWith ".ctorIdx._impl") ||
             (isPartial && ci.name.toString.endsWith "._unsafe_rec")) do
          throw <| IO.userError s!"Unexpected non-kernel name: {ci.name}"
        IO.eprintln s!"Compiler helper {mod} {ci.name}"
        generated := generated + 1
        continue
      if ci.isTheorem then thms := thms + 1
      roots := roots.push ci.name
  if roots.isEmpty then throw <| IO.userError "no project declarations"
  IO.eprintln s!"Modules {mods}, safe constants {roots.size}, theorem declarations {thms}, helpers {generated}"
  let n ← LeanExport.M.run env do
    initState env []
    dumpMetadata
    for c in roots do
      modify fun st => { st with noMDataExprs := {} }
      dumpConstant c
    let st ← get
    for c in roots do
      unless st.visitedConstants.contains c do
        throw <| IO.userError s!"Missing project name: {c}"
    pure st.visitedConstants.size
  IO.eprintln s!"All {roots.size} safe project declarations visited, {n} including dependencies"
