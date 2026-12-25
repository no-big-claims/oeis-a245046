import Proofs.A245046OppositeOnly
import Lean

open Lean Meta in
run_cmd do
  let env ← getEnv
  let some solInfo := env.find? ``OMA.solution_oeis_a245046_R1_H1
    | throwError "Missing OMA.solution_oeis_a245046_R1_H1"
  let some _tgtInfo := env.find? ``OMA.R_oeis_a245046_R1.H1
    | throwError "Missing OMA.R_oeis_a245046_R1.H1"
  let ok ← Elab.Command.liftTermElabM <| Meta.isDefEq solInfo.type (mkConst ``OMA.R_oeis_a245046_R1.H1)
  unless ok do
    throwError "Type mismatch against OMA.R_oeis_a245046_R1.H1"
  for nm in [``OMA.solution_oeis_a245046_R1_H1, ``TwoBand.A245046.finite_opposite_parity_all] do
    let axs ← collectAxioms nm
    for ax in axs do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Forbidden axiom {ax} in {nm}"
  logInfo m!"Opposite-only statement guard: OK (zero TwoBand core imports)"

#print axioms OMA.solution_oeis_a245046_R1_H1
#print axioms TwoBand.A245046.finite_opposite_parity_all
