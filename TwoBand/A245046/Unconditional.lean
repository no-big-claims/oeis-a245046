import TwoBand.A245046.RatioBound
import TwoBand.A245046.EqualParityBoundedRatio
import TwoBand.A245046.Row4Siegel

/-!
# A245046 · Unconditional Unrestricted Equal-Parity Finiteness (`k² + C = F_i * F_j`)

Combines:
- `TwoBand.A245046.ratio_bound_effective` (`A245046/RatioBound.lean`, effective linear ratio bound
  `j ≤ R * i` via the averaged Profile D two-band spectral machine on `K0 C a j`),
- `TwoBand.A245046.finite_non_fib_equal_parity_bounded_ratio` (`A245046/EqualParityBoundedRatio.lean`,
  effective bounded-ratio equal-parity finiteness), and
- `TwoBand.A245046.finite_row4_small_i` (`A245046/Row4Siegel.lean`, fixed-factor Siegel finiteness
  via `OAI.NumberTheory.ABC` for `4 * F_i² ≤ 5 * C²`, covering 100% of Row-4 exceptions)

to establish the **100% unconditional, unrestricted equal-parity finiteness theorems** for
`k² + C = F_i * F_j`:

1. `finite_non_fib_equal_parity`: **100% unconditional** for EVERY `C ≥ 1` (all `1 ≤ i ≤ j`,
   `i % 2 = j % 2`, `k ∉ {F_m}`, NO ratio restriction, NO Row-4 caveat).
2. `finite_a245046_equal_parity` & `finite_a245046_equal_parity_distinct`: **100% unconditional**
   for EVERY `n ≥ 1` (`C = F_n²`, matching `OMA.S_oeis_a245046` with `F_i ≠ F_j`, NO ratio
   restriction, NO Row-4 caveat).
3. `oeis_a245046_of_opposite_parity_bounded_ratio`: unconditionally reduces the exact full
   `OMA.S_oeis_a245046.main` statement for all `n ≥ 1` to **bounded-ratio opposite-parity** alone.
4. Preserved `TwoBand`-only (no `ABC` needed) theorems: `finite_non_fib_equal_parity_even`,
   `finite_non_fib_equal_parity_large_i`, `finite_non_fib_equal_parity_of_no_five_sq`,
   `finite_non_fib_equal_parity_of_le_four`, and their `a245046` specializations.
-/

namespace TwoBand.A245046

/-- **Theorem 1 (100% Hypothesis-Free Even-Index Finiteness):**
for EVERY `C ≥ 1`, there are only finitely many non-Fibonacci `k` satisfying
`k^2 + C = F_i * F_j` with `1 ≤ i ≤ j` and `i, j` both even (with NO ratio restriction). -/
theorem finite_non_fib_equal_parity_even (C : ℕ) (hC : 1 ≤ C) :
    {k : ℕ | (∀ m : ℕ, k ≠ Nat.fib m) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ i % 2 = 0 ∧ j % 2 = 0 ∧
        k ^ 2 + C = Nat.fib i * Nat.fib j}.Finite := by
  obtain ⟨R, hR, hbound⟩ := ratio_bound_effective C hC
  refine (finite_non_fib_equal_parity_bounded_ratio C R hC hR).subset ?_
  rintro k ⟨hk, i, j, hi, hij, hi0, hj0, heq⟩
  exact ⟨hk, i, j, hi, hij, hbound k i j hi (Or.inl hj0) heq, by omega, heq⟩

/-- **Theorem 2 (100% Hypothesis-Free Large-`i` / Even-`j` Equal-Parity Finiteness):**
for EVERY `C ≥ 1`, there are only finitely many non-Fibonacci `k` satisfying
`k^2 + C = F_i * F_j` with `1 ≤ i ≤ j`, `i ≡ j (mod 2)`, and
`j % 2 = 0 ∨ 5 * C ^ 2 < 4 * (Nat.fib i) ^ 2` (with NO ratio restriction). -/
theorem finite_non_fib_equal_parity_large_i (C : ℕ) (hC : 1 ≤ C) :
    {k : ℕ | (∀ m : ℕ, k ≠ Nat.fib m) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ i % 2 = j % 2 ∧
        (j % 2 = 0 ∨ 5 * C ^ 2 < 4 * (Nat.fib i) ^ 2) ∧
        k ^ 2 + C = Nat.fib i * Nat.fib j}.Finite := by
  obtain ⟨R, hR, hbound⟩ := ratio_bound_effective_large_i C hC
  refine (finite_non_fib_equal_parity_bounded_ratio C R hC hR).subset ?_
  rintro k ⟨hk, i, j, hi, hij, hpar, hcond, heq⟩
  exact ⟨hk, i, j, hi, hij, hbound k i j hi hcond heq, hpar, heq⟩

/-- **Theorem 3 (Full Unrestricted Equal-Parity Finiteness Excluding Row 4):**
for EVERY `C ≥ 1` such that `5 * C ^ 2 ≠ 4 * (Nat.fib i) ^ 2 + 5 * m ^ 2` for all `i ≥ 1, m : ℕ`,
there are only finitely many non-Fibonacci `k` satisfying `k^2 + C = F_i * F_j` with
`1 ≤ i ≤ j` and `i ≡ j (mod 2)` (with NO ratio restriction). -/
theorem finite_non_fib_equal_parity_of_no_five_sq (C : ℕ) (hC : 1 ≤ C)
    (hno : ∀ i m : ℕ, 1 ≤ i → 5 * C ^ 2 ≠ 4 * (Nat.fib i) ^ 2 + 5 * m ^ 2) :
    {k : ℕ | (∀ m : ℕ, k ≠ Nat.fib m) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ i % 2 = j % 2 ∧
        k ^ 2 + C = Nat.fib i * Nat.fib j}.Finite := by
  obtain ⟨R, hR, hbound⟩ := ratio_bound_effective C hC
  refine (finite_non_fib_equal_parity_bounded_ratio C R hC hR).subset ?_
  rintro k ⟨hk, i, j, hi, hij, hpar, heq⟩
  exact ⟨hk, i, j, hi, hij, hbound k i j hi (Or.inr fun m => hno i m hi) heq, hpar, heq⟩

/-- Elementary 5-adic check: for every `1 ≤ C ≤ 4`, `5 * C ^ 2 ≠ 4 * (Nat.fib i) ^ 2 + 5 * m ^ 2`
for ALL `i ≥ 1` and `m : ℕ`. -/
lemma no_five_sq_of_le_four {C : ℕ} (hC4 : C ≤ 4) (i m : ℕ) (hi : 1 ≤ i) :
    5 * C ^ 2 ≠ 4 * (Nat.fib i) ^ 2 + 5 * m ^ 2 := by
  intro heq
  have hmod5 : (4 * (Nat.fib i) ^ 2) % 5 = 0 := by omega
  have h5_dvd_fi : 5 ∣ Nat.fib i := by
    have hrem : Nat.fib i % 5 < 5 := Nat.mod_lt _ (by decide)
    have hsq_mod : (4 * (Nat.fib i % 5) ^ 2) % 5 = 0 := by
      have h1 : (4 * (Nat.fib i) ^ 2) % 5 = (4 * ((Nat.fib i % 5) ^ 2)) % 5 := by
        rw [Nat.mul_mod, Nat.pow_mod, ← Nat.mul_mod]
      omega
    interval_cases h : Nat.fib i % 5
    · exact Nat.dvd_of_mod_eq_zero h
    · norm_num at hsq_mod
    · norm_num at hsq_mod
    · norm_num at hsq_mod
    · norm_num at hsq_mod
  have hfi_ge5 : 5 ≤ Nat.fib i := Nat.le_of_dvd (Nat.fib_pos.mpr hi) h5_dvd_fi
  nlinarith

/-- **Theorem 4 (100% Hypothesis-Free Full Equal-Parity Finiteness for `1 ≤ C ≤ 4`):**
covers `C = 1 (= F_1² = F_2²)`, `C = 2`, `C = 3`, and `C = 4 (= F_3²)` with zero extra hypotheses. -/
theorem finite_non_fib_equal_parity_of_le_four (C : ℕ) (hC : 1 ≤ C) (hC4 : C ≤ 4) :
    {k : ℕ | (∀ m : ℕ, k ≠ Nat.fib m) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ i % 2 = j % 2 ∧
        k ^ 2 + C = Nat.fib i * Nat.fib j}.Finite :=
  finite_non_fib_equal_parity_of_no_five_sq C hC (no_five_sq_of_le_four hC4)

/-! ### Direct Specializations to OEIS A245046 (`C = F_n²`, `n ≥ 1`) -/

/-- Even-index unrestricted finiteness for OEIS A245046 (`k² + F_n² = F_i * F_j`, `i, j` even). -/
theorem finite_a245046_equal_parity_even (n : ℕ) (hn : 1 ≤ n) :
    {k : ℕ | (∀ m : ℕ, k ≠ Nat.fib m) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ i % 2 = 0 ∧ j % 2 = 0 ∧
        k ^ 2 + (Nat.fib n) ^ 2 = Nat.fib i * Nat.fib j}.Finite := by
  have hC : 1 ≤ (Nat.fib n) ^ 2 := by have := Nat.fib_pos.mpr hn; nlinarith
  exact finite_non_fib_equal_parity_even ((Nat.fib n) ^ 2) hC

/-- Large-`i` / even-`j` unrestricted equal-parity finiteness for OEIS A245046 (`n ≥ 1`). -/
theorem finite_a245046_equal_parity_large_i (n : ℕ) (hn : 1 ≤ n) :
    {k : ℕ | (∀ m : ℕ, k ≠ Nat.fib m) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ i % 2 = j % 2 ∧
        (j % 2 = 0 ∨ 5 * ((Nat.fib n) ^ 2) ^ 2 < 4 * (Nat.fib i) ^ 2) ∧
        k ^ 2 + (Nat.fib n) ^ 2 = Nat.fib i * Nat.fib j}.Finite := by
  have hC : 1 ≤ (Nat.fib n) ^ 2 := by have := Nat.fib_pos.mpr hn; nlinarith
  exact finite_non_fib_equal_parity_large_i ((Nat.fib n) ^ 2) hC

/-- Full unrestricted equal-parity finiteness for OEIS A245046 (`n ≥ 1`) whenever
`5 * F_n^4 ≠ 4 * F_i^2 + 5 * m^2` for all `i ≥ 1, m : ℕ`. -/
theorem finite_a245046_equal_parity_of_no_five_sq (n : ℕ) (hn : 1 ≤ n)
    (hno : ∀ i m : ℕ, 1 ≤ i → 5 * ((Nat.fib n) ^ 2) ^ 2 ≠ 4 * (Nat.fib i) ^ 2 + 5 * m ^ 2) :
    {k : ℕ | (∀ m : ℕ, k ≠ Nat.fib m) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ i % 2 = j % 2 ∧
        k ^ 2 + (Nat.fib n) ^ 2 = Nat.fib i * Nat.fib j}.Finite := by
  have hC : 1 ≤ (Nat.fib n) ^ 2 := by have := Nat.fib_pos.mpr hn; nlinarith
  exact finite_non_fib_equal_parity_of_no_five_sq ((Nat.fib n) ^ 2) hC hno

/-- Full 100% hypothesis-free equal-parity finiteness for OEIS A245046 for `n ∈ {1, 2, 3}`
(`k² + 1 = F_i F_j` and `k² + 4 = F_i F_j`, without using `Row4Siegel`). -/
theorem finite_a245046_equal_parity_small_n {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    {k : ℕ | (∀ m : ℕ, k ≠ Nat.fib m) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ i % 2 = j % 2 ∧
        k ^ 2 + (Nat.fib n) ^ 2 = Nat.fib i * Nat.fib j}.Finite := by
  have hC : 1 ≤ (Nat.fib n) ^ 2 := by have := Nat.fib_pos.mpr hn1; nlinarith
  have hC4 : (Nat.fib n) ^ 2 ≤ 4 := by
    interval_cases n <;> decide
  exact finite_non_fib_equal_parity_of_le_four ((Nat.fib n) ^ 2) hC hC4

/-! ### Complete Unconditional Unrestricted Equal-Parity Theorems (All `C ≥ 1` and All `n ≥ 1`) -/

/-- **Main Theorem A (100% Unconditional Unrestricted Equal-Parity Finiteness for ALL `C ≥ 1`):**
for EVERY positive integer `C ≥ 1`, there are only finitely many non-Fibonacci integers `k`
satisfying `k² + C = F_i * F_j` with `1 ≤ i ≤ j` and `i ≡ j (mod 2)` — with NO ratio bound
and NO Row-4 restriction. -/
theorem finite_non_fib_equal_parity (C : ℕ) (hC : 1 ≤ C) :
    {k : ℕ | (∀ m : ℕ, k ≠ Nat.fib m) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ i % 2 = j % 2 ∧
        k ^ 2 + C = Nat.fib i * Nat.fib j}.Finite := by
  refine ((finite_non_fib_equal_parity_large_i C hC).union (finite_row4_small_i C hC)).subset ?_
  rintro k ⟨hk, i, j, hi, hij, hpar, heq⟩
  by_cases hlt : 5 * C ^ 2 < 4 * (Nat.fib i) ^ 2
  · exact Or.inl ⟨hk, i, j, hi, hij, hpar, Or.inr hlt, heq⟩
  · exact Or.inr ⟨i, j, hi, Nat.le_of_not_lt hlt, heq⟩

/-- **Main Theorem B (100% Unconditional Unrestricted Equal-Parity Finiteness for OEIS A245046, ALL `n ≥ 1`):**
for EVERY `n ≥ 1`, there are only finitely many non-Fibonacci `k` satisfying
`k² + F_n² = F_i * F_j` with `1 ≤ i ≤ j` and `i ≡ j (mod 2)`. -/
theorem finite_a245046_equal_parity (n : ℕ) (hn : 1 ≤ n) :
    {k : ℕ | (∀ m : ℕ, k ≠ Nat.fib m) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ i % 2 = j % 2 ∧
        k ^ 2 + (Nat.fib n) ^ 2 = Nat.fib i * Nat.fib j}.Finite := by
  have hC : 1 ≤ (Nat.fib n) ^ 2 := by have := Nat.fib_pos.mpr hn; nlinarith
  exact finite_non_fib_equal_parity ((Nat.fib n) ^ 2) hC

/-- **Main Theorem C (Exact `OMA.S_oeis_a245046` Equal-Parity Subproblem, ALL `n ≥ 1`):**
unordered `(i, j)` with `Nat.fib i ≠ Nat.fib j` and `i % 2 = j % 2`. -/
theorem finite_a245046_equal_parity_distinct (n : ℕ) (hn : 1 ≤ n) :
    {k : ℕ | (¬ ∃ m : ℕ, Nat.fib m = k) ∧
      ∃ i j : ℕ, Nat.fib i ≠ Nat.fib j ∧ i % 2 = j % 2 ∧
        k ^ 2 + (Nat.fib n) ^ 2 = Nat.fib i * Nat.fib j}.Finite := by
  refine (finite_a245046_equal_parity n hn).subset ?_
  rintro k ⟨hk, i, j, _hne, hpar, heq⟩
  have hfn_pos : 1 ≤ Nat.fib n := Nat.fib_pos.mpr hn
  have hprod_pos : 0 < Nat.fib i * Nat.fib j := by nlinarith
  have hi_pos : 1 ≤ i := by
    by_contra h0; push Not at h0
    have : i = 0 := by omega
    subst this; simp at hprod_pos
  have hj_pos : 1 ≤ j := by
    by_contra h0; push Not at h0
    have : j = 0 := by omega
    subst this; simp at hprod_pos
  have hk' : ∀ m : ℕ, k ≠ Nat.fib m := fun m h => hk ⟨m, h.symm⟩
  rcases le_total i j with hij | hji
  · exact ⟨hk', i, j, hi_pos, hij, hpar, heq⟩
  · exact ⟨hk', j, i, hj_pos, hji, hpar.symm, by rw [Nat.mul_comm]; exact heq⟩

/-- **Unconditional Reduction of Full OEIS A245046 to Bounded-Ratio Opposite Parity Alone:**
combines `finite_non_fib_equal_parity`, `ratio_bound_effective_large_i`, and `finite_row4_small_i`
to reduce the exact `OMA.S_oeis_a245046.main` statement (for every `n ≥ 1`) solely to
bounded-ratio opposite-parity finiteness (`1 ≤ i ≤ j ≤ R * i`, `i % 2 ≠ j % 2`). -/
theorem oeis_a245046_of_opposite_parity_bounded_ratio
    (hopp : ∀ n : ℕ, 1 ≤ n → ∀ R : ℕ, 1 ≤ R →
      {k : ℕ | (∀ m : ℕ, k ≠ Nat.fib m) ∧
        ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ j ≤ R * i ∧ i % 2 ≠ j % 2 ∧
          k ^ 2 + (Nat.fib n) ^ 2 = Nat.fib i * Nat.fib j}.Finite) :
    ∀ n : ℕ, 1 ≤ n →
      {k : ℕ | (¬ ∃ m : ℕ, Nat.fib m = k) ∧
        ∃ i j : ℕ, Nat.fib i ≠ Nat.fib j ∧
          k ^ 2 + (Nat.fib n) ^ 2 = Nat.fib i * Nat.fib j}.Finite := by
  intro n hn
  set C : ℕ := (Nat.fib n) ^ 2
  have hC : 1 ≤ C := by have := Nat.fib_pos.mpr hn; dsimp [C]; nlinarith
  obtain ⟨R, hR, hbound⟩ := ratio_bound_effective_large_i C hC
  have heq_fin := finite_a245046_equal_parity n hn
  have hsmall_fin := finite_row4_small_i C hC
  have hopp_fin := hopp n hn R hR
  refine ((heq_fin.union hsmall_fin).union hopp_fin).subset ?_
  rintro k ⟨hk, i, j, _hne, heq⟩
  have hprod_pos : 0 < Nat.fib i * Nat.fib j := by nlinarith [hC]
  have hi_pos : 1 ≤ i := by
    by_contra h0; push Not at h0
    have : i = 0 := by omega
    subst this; simp at hprod_pos
  have hj_pos : 1 ≤ j := by
    by_contra h0; push Not at h0
    have : j = 0 := by omega
    subst this; simp at hprod_pos
  have hk' : ∀ m : ℕ, k ≠ Nat.fib m := fun m h => hk ⟨m, h.symm⟩
  -- Normalize to `1 ≤ i' ≤ j'`
  have hnorm : ∃ i' j' : ℕ, 1 ≤ i' ∧ i' ≤ j' ∧ k ^ 2 + C = Nat.fib i' * Nat.fib j' := by
    rcases le_total i j with hij | hji
    · exact ⟨i, j, hi_pos, hij, heq⟩
    · exact ⟨j, i, hj_pos, hji, by rw [Nat.mul_comm]; exact heq⟩
  obtain ⟨i', j', hi', hij', heq'⟩ := hnorm
  by_cases hpar : i' % 2 = j' % 2
  · exact Or.inl (Or.inl ⟨hk', i', j', hi', hij', hpar, heq'⟩)
  · by_cases hlt : 5 * C ^ 2 < 4 * (Nat.fib i') ^ 2
    · exact Or.inr ⟨hk', i', j', hi', hij', hbound k i' j' hi' (Or.inr hlt) heq', hpar, heq'⟩
    · exact Or.inl (Or.inr ⟨i', j', hi', Nat.le_of_not_lt hlt, heq'⟩)

end TwoBand.A245046
