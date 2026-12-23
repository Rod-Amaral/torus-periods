import Lean
import TorusReview

/-!
Supplementary check after building TorusReview. This file is outside the proof
closure. It neither adds hypotheses to the theorems nor participates in them.
The counts include compiler-generated declarations. Axioms are collected for
each constant in each imported project module, regardless of its namespace.
-/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut constants : Nat := 0
  let mut theorems : Nat := 0
  let mut used : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !mod.toString.startsWith "Torus" then continue
    modules := modules + 1
    let mut localTheorems : Nat := 0
    for ci in data.constants do
      if ci.isAxiom then
        throwError "Unexpected axiom {ci.name} in {mod}"
      if ci.isTheorem then localTheorems := localTheorems + 1
      for ax in ← collectAxioms ci.name do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} used by {ci.name} in {mod}"
        used := used.insert ax
    IO.println s!"{mod} {data.constants.size} {localTheorems}"
    constants := constants + data.constants.size
    theorems := theorems + localTheorems
  unless modules == 5466 do
    throwError "Expected 5466 imported project modules, found {modules}"
  IO.println s!"Modules {modules}, constants {constants}, theorem declarations {theorems}"
  IO.println s!"Axioms {allowed.filter (fun a => used.contains a)}"
