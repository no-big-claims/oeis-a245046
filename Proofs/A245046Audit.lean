import Proofs.A245046
import Lean

open Lean Meta in
run_cmd do
  let env ← getEnv
  let some solInfo := env.find? ``OMA.solution_oeis_a245046
    | throwError "Missing OMA.solution_oeis_a245046"
  let some tgtInfo := env.find? ``OMA.S_oeis_a245046.main
    | throwError "Missing OMA.S_oeis_a245046.main"
  let ok ← Elab.Command.liftTermElabM <| Meta.isDefEq solInfo.type tgtInfo.type
  unless ok do
    throwError "Type mismatch between OMA.solution_oeis_a245046 and OMA.S_oeis_a245046.main"
  for nm in [``OMA.solution_oeis_a245046, ``TwoBand.A245046.finite_non_fib_all,
      ``TwoBand.A245046.finite_non_fib_equal_parity, ``TwoBand.A245046.finite_opposite_parity_all] do
    let axs ← collectAxioms nm
    for ax in axs do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Forbidden axiom {ax} in {nm}"
  logInfo m!"Statement guard: OK (definitionally equal to OMA.S_oeis_a245046.main)"

#print axioms OMA.solution_oeis_a245046
#print axioms TwoBand.A245046.finite_non_fib_all
#print axioms TwoBand.A245046.finite_opposite_parity_all
