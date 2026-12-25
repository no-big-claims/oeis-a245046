import OMAStatements.S_oeis_a245046
import TwoBand.A245046.OppositeParity

/-!
# Unconditional Proof of OEIS A245046 (`OMA.S_oeis_a245046.main`) & All-`C` Generalization

Directly proves the exact unmodified Left to Solve statement `OMA.S_oeis_a245046.main`
using only `[propext, Classical.choice, Quot.sound]`, without referencing `OMA.S_oeis_a245046.main`.
-/

set_option autoImplicit false

namespace OMA

theorem solution_oeis_a245046 :
    ∀ n : ℕ, 1 ≤ n → (OMA.S_oeis_a245046.solutions n).Finite :=
  TwoBand.A245046.oeis_a245046_main

end OMA
