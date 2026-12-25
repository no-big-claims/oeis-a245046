import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equal-parity bounded-ratio finiteness for `k^2 + C = F_i F_j`

This formalization proves the elementary effective finiteness theorem for non-Fibonacci
solutions `k` of `k^2 + C = F_i * F_j` with `1 ≤ i ≤ j ≤ R * i` (and variants with additive
slack `j ≤ R * i + J₀` and lower bound `I₀ ≤ i`) and `i ≡ j (mod 2)` for arbitrary fixed
positive `C ≥ 1` and `R ≥ 1`.

It also defines the OEIS A245046 solution set `TwoBand.A245046.solutions` and provides a clean
modular bridge (`oeis_a245046_of_ratio_and_opposite`) when combined with a ratio bound
`RatioBound` and the opposite-parity bounded-ratio hypothesis `OppositeParityBoundedRatio`.
-/

namespace TwoBand.A245046

/-- Non-Fibonacci solutions `k` of `k^2 + F_n^2 = F_i * F_j` (OEIS A245046). -/
def solutions (n : ℕ) : Set ℕ :=
  {k : ℕ | (∀ m : ℕ, k ≠ Nat.fib m) ∧
    ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ k ^ 2 + (Nat.fib n) ^ 2 = Nat.fib i * Nat.fib j}

section GoldenAndLucas

private noncomputable abbrev phi : ℝ := Real.goldenRatio
private noncomputable abbrev psi : ℝ := Real.goldenConj

private lemma sqrt5_pos : (0 : ℝ) < Real.sqrt 5 :=
  Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt5_ne_zero : Real.sqrt 5 ≠ 0 :=
  sqrt5_pos.ne'

private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

private lemma irrational_sqrt5 : Irrational (Real.sqrt 5) := by
  rw [irrational_sqrt_ofNat_iff]
  rintro ⟨a, ha⟩
  have hle : a ≤ 2 := by nlinarith
  interval_cases a <;> omega

private lemma phi_pos : 0 < phi := Real.goldenRatio_pos

private lemma phi_ne_zero : phi ≠ 0 := phi_pos.ne'

private lemma one_lt_phi : 1 < phi := Real.one_lt_goldenRatio

private lemma two_lt_phi_sq : (2 : ℝ) < phi ^ 2 := by
  rw [Real.goldenRatio_sq]
  linarith [one_lt_phi]

private lemma four_lt_phi_pow_four : (4 : ℝ) < phi ^ 4 := by
  have h := two_lt_phi_sq
  have hsq : phi ^ 4 = (phi ^ 2) ^ 2 := by ring
  rw [hsq]
  nlinarith

private lemma psi_eq_neg_inv_phi : psi = -phi⁻¹ := by
  apply mul_left_cancel₀ phi_ne_zero
  calc
    phi * psi = -1 := Real.goldenRatio_mul_goldenConj
    _ = phi * (-phi⁻¹) := by rw [mul_neg, mul_inv_cancel₀ phi_ne_zero]

private lemma psi_pow_eq (n : ℕ) : psi ^ n = (-1 : ℝ) ^ n * phi ^ (-(n : ℤ)) := by
  rw [psi_eq_neg_inv_phi, neg_eq_neg_one_mul, mul_pow, zpow_neg, zpow_natCast, inv_pow]

private lemma phi_zpow_neg_eq (n : ℕ) : phi ^ (-(n : ℤ)) = (-1 : ℝ) ^ n * psi ^ n := by
  rw [psi_pow_eq, ← mul_assoc, ← mul_pow]
  simp

private lemma sqrt5_mul_fib (n : ℕ) :
    Real.sqrt 5 * (Nat.fib n : ℝ) = phi ^ n - psi ^ n := by
  rw [Real.coe_fib_eq]
  exact mul_div_cancel₀ _ sqrt5_ne_zero

private lemma phi_zpow_mono {a b : ℤ} (hab : a ≤ b) : phi ^ a ≤ phi ^ b :=
  zpow_le_zpow_right₀ one_lt_phi.le hab

private lemma phi_zpow_strictMono {a b : ℤ} (hab : a < b) : phi ^ a < phi ^ b :=
  zpow_lt_zpow_right₀ one_lt_phi hab

private lemma phi_zpow_neg_two_le_half (i : ℕ) (hi : 1 ≤ i) :
    phi ^ (-(2 * (i : ℤ))) ≤ 1 / 2 := by
  have hle : -(2 * (i : ℤ)) ≤ -2 := by omega
  calc
    phi ^ (-(2 * (i : ℤ))) ≤ phi ^ (-2 : ℤ) := phi_zpow_mono hle
    _ = (phi ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
    _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) two_lt_phi_sq.le
    _ = 1 / 2 := by norm_num

private lemma bernoulli_phi (n : ℕ) : 1 + (phi - 1) * (n : ℝ) ≤ phi ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 < phi - 1 := by linarith [one_lt_phi]
    have h2 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    calc
      1 + (phi - 1) * ((n + 1 : ℕ) : ℝ)
          = (1 + (phi - 1) * (n : ℝ)) + (phi - 1) := by push_cast; ring
      _ ≤ (1 + (phi - 1) * (n : ℝ)) * phi := by
          have : 0 ≤ (phi - 1) ^ 2 * (n : ℝ) := by positivity
          nlinarith
      _ ≤ phi ^ n * phi := mul_le_mul_of_nonneg_right ih phi_pos.le
      _ = phi ^ (n + 1) := by rw [pow_succ]

private lemma exists_nat_lt_phi_pow (M : ℝ) : ∃ N : ℕ, M < phi ^ N := by
  have h1 : 0 < phi - 1 := by linarith [one_lt_phi]
  obtain ⟨N, hN⟩ := exists_nat_gt (M / (phi - 1))
  refine ⟨N, ?_⟩
  have h2 : M < (N : ℝ) * (phi - 1) := (div_lt_iff₀ h1).mp hN
  linarith [bernoulli_phi N]

private def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

private lemma lucas_pos : ∀ n : ℕ, 0 < lucas n
  | 0 => by simp [lucas]
  | 1 => by simp [lucas]
  | n + 2 => by
    have h1 := lucas_pos (n + 1)
    have h2 := lucas_pos n
    simp [lucas]
    omega

private lemma psi_pow_lucas : ∀ n : ℕ,
    psi ^ n = ((lucas n : ℝ) - (Nat.fib n : ℝ) * Real.sqrt 5) / 2
  | 0 => by simp [lucas, Nat.fib_zero]
  | 1 => by simp [lucas, Nat.fib_one, psi, Real.goldenConj]
  | n + 2 => by
    have ih1 := psi_pow_lucas (n + 1)
    have ih2 := psi_pow_lucas n
    have hsq : psi ^ (n + 2) = psi ^ (n + 1) + psi ^ n := by
      have h := Real.goldenConj_sq
      change psi ^ 2 = psi + 1 at h
      calc
        psi ^ (n + 2) = psi ^ n * psi ^ 2 := by rw [pow_add]
        _ = psi ^ n * (psi + 1) := by rw [h]
        _ = psi ^ (n + 1) + psi ^ n := by rw [pow_succ]; ring
    rw [hsq, ih1, ih2, lucas, Nat.fib_add_two]
    push_cast
    ring

private lemma int_ne_rat_mul_phi_zpow_div_sqrt5 (q : ℚ) (hq : q ≠ 0) (m : ℕ) (n : ℤ) :
    (n : ℝ) ≠ (q : ℝ) * phi ^ (-(m : ℤ)) / Real.sqrt 5 := by
  intro h
  have h1 : (n : ℝ) * Real.sqrt 5 = (q : ℝ) * phi ^ (-(m : ℤ)) := by
    have := congrArg (· * Real.sqrt 5) h
    rwa [div_mul_cancel₀ _ sqrt5_ne_zero] at this
  rw [phi_zpow_neg_eq m, psi_pow_lucas m] at h1
  let A : ℚ := 2 * (n : ℚ) + q * (-1 : ℚ) ^ m * (Nat.fib m : ℚ)
  let B : ℚ := q * (-1 : ℚ) ^ m * (lucas m : ℚ)
  have hAB : (A : ℝ) * Real.sqrt 5 = (B : ℝ) := by
    dsimp only [A, B]
    push_cast
    linarith
  have hBne : B ≠ 0 := by
    dsimp only [B]
    have hl : (lucas m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (lucas_pos m).ne'
    have hpow : (-1 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    exact mul_ne_zero (mul_ne_zero hq hpow) hl
  by_cases hA : A = 0
  · rw [hA, Rat.cast_zero, zero_mul] at hAB
    exact hBne (Rat.cast_eq_zero.mp hAB.symm)
  · have hsqrt : ((B / A : ℚ) : ℝ) = Real.sqrt 5 := by
      rw [Rat.cast_div]
      have hAr : (A : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hA
      exact (div_eq_iff hAr).mpr (by linarith)
    exact irrational_sqrt5 ⟨B / A, hsqrt⟩

private lemma phi_sq_ne_rat (q : ℚ) : phi ^ 2 ≠ (q : ℝ) := by
  intro h
  have h1 : phi ^ 2 = (3 + Real.sqrt 5) / 2 := by
    rw [Real.goldenRatio_sq]
    change (1 + Real.sqrt 5) / 2 + 1 = (3 + Real.sqrt 5) / 2
    ring
  have hsqrt : (((2 * q - 3 : ℚ)) : ℝ) = Real.sqrt 5 := by
    push_cast
    linarith
  exact irrational_sqrt5 ⟨2 * q - 3, hsqrt⟩

private lemma exists_pos_le_abs_int_sub (x : ℝ) (hx : ∀ n : ℤ, (n : ℝ) ≠ x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℤ, δ ≤ |(n : ℝ) - x| := by
  let k : ℤ := ⌊x⌋
  let f : ℝ := x - (k : ℝ)
  have hk_le : (k : ℝ) ≤ x := Int.floor_le x
  have hk_lt : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  have hne : (k : ℝ) ≠ x := hx k
  have hf_pos : 0 < f := sub_pos.mpr (lt_of_le_of_ne hk_le hne)
  have h1f_pos : 0 < 1 - f := by dsimp [f]; linarith
  refine ⟨min f (1 - f), lt_min hf_pos h1f_pos, fun n => ?_⟩
  rcases le_or_gt n k with hnk | hkn
  · have hnr : (n : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hnk
    have hdiff : f ≤ x - (n : ℝ) := by dsimp [f]; linarith
    have habs : x - (n : ℝ) ≤ |(n : ℝ) - x| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact le_trans (min_le_left _ _) (le_trans hdiff habs)
  · have hkn1 : k + 1 ≤ n := Int.add_one_le_iff.mpr hkn
    have hnr : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn1
    have hdiff : 1 - f ≤ (n : ℝ) - x := by dsimp [f]; linarith
    exact le_trans (min_le_right _ _) (le_trans hdiff (le_abs_self _))

private lemma exists_pos_le_abs_int_sub_family (T : ℕ) (g : ℕ → ℝ)
    (hg : ∀ m ≤ T, ∀ n : ℤ, (n : ℝ) ≠ g m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m ≤ T, ∀ n : ℤ, δ ≤ |(n : ℝ) - g m| := by
  induction T with
  | zero =>
    obtain ⟨δ, hδ, h⟩ := exists_pos_le_abs_int_sub (g 0) (hg 0 le_rfl)
    exact ⟨δ, hδ, fun m hm => by obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm; exact h⟩
  | succ T ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih (fun m hm => hg m (Nat.le_succ_of_le hm))
    obtain ⟨δ₂, hδ₂, h₂⟩ := exists_pos_le_abs_int_sub (g (T + 1)) (hg (T + 1) le_rfl)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun m hm n => ?_⟩
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · exact le_trans (min_le_right _ _) (h₂ n)
    · exact le_trans (min_le_left _ _) (h₁ m (Nat.lt_succ_iff.mp hlt) n)

end GoldenAndLucas

section SmallRatio

/-- Catalan's identity for Fibonacci numbers: `F_i F_{i + 2d} - F_{i + d}^2 = -(-1)^i F_d^2`. -/
private lemma fib_catalan_identity (i d : ℕ) :
    (Nat.fib i : ℤ) * (Nat.fib (i + 2 * d) : ℤ) - (Nat.fib (i + d) : ℤ) ^ 2 =
      -(-1 : ℤ) ^ i * (Nat.fib d : ℤ) ^ 2 := by
  have hR : ((Nat.fib i : ℝ) * (Nat.fib (i + 2 * d) : ℝ) - (Nat.fib (i + d) : ℝ) ^ 2) =
      -(-1 : ℝ) ^ i * (Nat.fib d : ℝ) ^ 2 := by
    have hmul : 5 * ((Nat.fib i : ℝ) * (Nat.fib (i + 2 * d) : ℝ) - (Nat.fib (i + d) : ℝ) ^ 2) =
        5 * (-(-1 : ℝ) ^ i * (Nat.fib d : ℝ) ^ 2) := by
      have hLHS : 5 * ((Nat.fib i : ℝ) * (Nat.fib (i + 2 * d) : ℝ) - (Nat.fib (i + d) : ℝ) ^ 2) =
          (Real.sqrt 5 * (Nat.fib i : ℝ)) * (Real.sqrt 5 * (Nat.fib (i + 2 * d) : ℝ)) -
            (Real.sqrt 5 * (Nat.fib (i + d) : ℝ)) ^ 2 := by
        linear_combination -((Nat.fib i : ℝ) * (Nat.fib (i + 2 * d) : ℝ) -
          (Nat.fib (i + d) : ℝ) ^ 2) * sqrt5_sq
      have hRHS : 5 * (-(-1 : ℝ) ^ i * (Nat.fib d : ℝ) ^ 2) =
          -(-1 : ℝ) ^ i * (Real.sqrt 5 * (Nat.fib d : ℝ)) ^ 2 := by
        linear_combination -(-(-1 : ℝ) ^ i * (Nat.fib d : ℝ) ^ 2) * sqrt5_sq
      rw [hLHS, hRHS, sqrt5_mul_fib, sqrt5_mul_fib, sqrt5_mul_fib, sqrt5_mul_fib]
      have hphi1 : phi ^ (i + 2 * d) = phi ^ i * phi ^ d * phi ^ d := by
        rw [pow_add, two_mul, pow_add]; ring
      have hpsi1 : psi ^ (i + 2 * d) = psi ^ i * psi ^ d * psi ^ d := by
        rw [pow_add, two_mul, pow_add]; ring
      have hphi2 : phi ^ (i + d) = phi ^ i * phi ^ d := pow_add phi i d
      have hpsi2 : psi ^ (i + d) = psi ^ i * psi ^ d := pow_add psi i d
      have hprod : (phi * psi) ^ i = (-1 : ℝ) ^ i := by
        rw [Real.goldenRatio_mul_goldenConj]
      rw [hphi1, hpsi1, hphi2, hpsi2, ← hprod, mul_pow]
      ring
    linarith
  exact_mod_cast hR

private lemma fib_sq_le_fib_two_mul : ∀ d : ℕ, Nat.fib d ^ 2 ≤ Nat.fib (2 * d)
  | 0 => by simp
  | m + 1 => by
    have hidx : 2 * (m + 1) = (m + 1) + m + 1 := by omega
    rw [hidx, Nat.fib_add (m + 1) m]
    have hmono : Nat.fib (m + 1) ≤ Nat.fib (m + 2) := Nat.fib_mono (Nat.le_succ _)
    calc
      Nat.fib (m + 1) ^ 2 = Nat.fib (m + 1) * Nat.fib (m + 1) := sq _
      _ ≤ Nat.fib (m + 2) * Nat.fib (m + 1) := Nat.mul_le_mul_right _ hmono
      _ ≤ Nat.fib (m + 1) * Nat.fib m + Nat.fib (m + 2) * Nat.fib (m + 1) := Nat.le_add_left _ _

private lemma two_mul_sub_one_le_abs_sq_sub_sq {a b : ℕ} (hab : a ≠ b) :
    2 * (b : ℤ) - 1 ≤ |(a : ℤ) ^ 2 - (b : ℤ) ^ 2| := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hle : (a : ℤ) ≤ (b : ℤ) - 1 := by omega
    have ha0 : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg a
    have hsq : (a : ℤ) ^ 2 ≤ ((b : ℤ) - 1) ^ 2 := by nlinarith
    have hdiff : 2 * (b : ℤ) - 1 ≤ (b : ℤ) ^ 2 - (a : ℤ) ^ 2 := by nlinarith
    have habs : (b : ℤ) ^ 2 - (a : ℤ) ^ 2 ≤ |(a : ℤ) ^ 2 - (b : ℤ) ^ 2| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact le_trans hdiff habs
  · have hle : (b : ℤ) + 1 ≤ (a : ℤ) := by omega
    have hb0 : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
    have hsq : ((b : ℤ) + 1) ^ 2 ≤ (a : ℤ) ^ 2 := by nlinarith
    have hdiff : 2 * (b : ℤ) - 1 ≤ (a : ℤ) ^ 2 - (b : ℤ) ^ 2 := by nlinarith
    exact le_trans hdiff (le_abs_self _)

private lemma equal_parity_small_ratio_bound (C k i j : ℕ)
    (hk : ∀ m : ℕ, k ≠ Nat.fib m)
    (hij : i ≤ j) (hsmall : j ≤ 3 * i) (hpar : i % 2 = j % 2)
    (heq : k ^ 2 + C = Nat.fib i * Nat.fib j) :
    k ≤ (C + 1) ^ 2 + (C + 1) + C := by
  let h : ℕ := (i + j) / 2
  let d : ℕ := h - i
  have h2h : 2 * h = i + j := by dsimp [h]; omega
  have hid : i + d = h := by dsimp [d]; omega
  have hi2d : i + 2 * d = j := by dsimp [d]; omega
  have h2dh : 2 * d ≤ h := by dsimp [d]; omega
  have hcat := fib_catalan_identity i d
  rw [hid, hi2d] at hcat
  have heqZ : (k : ℤ) ^ 2 + (C : ℤ) = (Nat.fib i : ℤ) * (Nat.fib j : ℤ) := by
    exact_mod_cast heq
  have hdiff : (k : ℤ) ^ 2 - (Nat.fib h : ℤ) ^ 2 =
      -(-1 : ℤ) ^ i * (Nat.fib d : ℤ) ^ 2 - (C : ℤ) := by
    linarith
  have hfd_le : Nat.fib d ^ 2 ≤ Nat.fib h :=
    le_trans (fib_sq_le_fib_two_mul d) (Nat.fib_mono h2dh)
  have hfd_leZ : (Nat.fib d : ℤ) ^ 2 ≤ (Nat.fib h : ℤ) := by exact_mod_cast hfd_le
  have habs_upper : |(k : ℤ) ^ 2 - (Nat.fib h : ℤ) ^ 2| ≤ (Nat.fib h : ℤ) + (C : ℤ) := by
    rw [hdiff]
    have h1 : |-(-1 : ℤ) ^ i * (Nat.fib d : ℤ) ^ 2| = (Nat.fib d : ℤ) ^ 2 := by
      rw [abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (sq_nonneg _)]
    have h2 : |(C : ℤ)| = (C : ℤ) := abs_of_nonneg (Int.natCast_nonneg C)
    calc
      |-(-1 : ℤ) ^ i * (Nat.fib d : ℤ) ^ 2 - (C : ℤ)|
          ≤ |-(-1 : ℤ) ^ i * (Nat.fib d : ℤ) ^ 2| + |(C : ℤ)| := abs_sub _ _
      _ = (Nat.fib d : ℤ) ^ 2 + (C : ℤ) := by rw [h1, h2]
      _ ≤ (Nat.fib h : ℤ) + (C : ℤ) := by linarith
  have habs_lower : 2 * (Nat.fib h : ℤ) - 1 ≤ |(k : ℤ) ^ 2 - (Nat.fib h : ℤ) ^ 2| :=
    two_mul_sub_one_le_abs_sq_sub_sq (hk h)
  have hfh_le : (Nat.fib h : ℤ) ≤ (C : ℤ) + 1 := by linarith
  have hk2_sub : (k : ℤ) ^ 2 - (Nat.fib h : ℤ) ^ 2 ≤ (Nat.fib h : ℤ) + (C : ℤ) :=
    le_trans (le_abs_self _) habs_upper
  have hfh0 : (0 : ℤ) ≤ (Nat.fib h : ℤ) := Int.natCast_nonneg _
  have hk2_leZ : (k : ℤ) ^ 2 ≤ ((C : ℤ) + 1) ^ 2 + ((C : ℤ) + 1) + (C : ℤ) := by nlinarith
  have hk_le_sq : (k : ℤ) ≤ (k : ℤ) ^ 2 := by
    have : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    nlinarith
  have hk_leZ : (k : ℤ) ≤ ((C : ℤ) + 1) ^ 2 + ((C : ℤ) + 1) + (C : ℤ) := by linarith
  exact_mod_cast hk_leZ

end SmallRatio

section TaylorSqrt

/-- Coefficients of `√(1 - z) = ∑ c_m z^m`, expressed via Catalan numbers. -/
private def c : ℕ → ℚ
  | 0 => 1
  | m + 1 => -(catalan m : ℚ) / (2 * 4 ^ m)

private lemma catalan_recurrence (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have h1 := succ_mul_catalan_eq_centralBinom (n + 1)
  have h2 := Nat.succ_mul_centralBinom_succ n
  have h3 := succ_mul_catalan_eq_centralBinom n
  have hmul : (n + 1) * ((n + 2) * catalan (n + 1)) =
      (n + 1) * (2 * (2 * n + 1) * catalan n) := by
    calc
      (n + 1) * ((n + 2) * catalan (n + 1))
          = (n + 1) * (n + 1).centralBinom := by rw [h1]
      _ = 2 * (2 * n + 1) * n.centralBinom := h2
      _ = 2 * (2 * n + 1) * ((n + 1) * catalan n) := by rw [h3]
      _ = (n + 1) * (2 * (2 * n + 1) * catalan n) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hmul

private lemma catalan_pos : ∀ n : ℕ, 0 < catalan n
  | 0 => by simp
  | n + 1 => by
    have ih := catalan_pos n
    have hrec := catalan_recurrence n
    have hpos : 0 < (n + 2) * catalan (n + 1) := by rw [hrec]; positivity
    exact Nat.pos_of_mul_pos_left hpos

private lemma c_succ_eq : ∀ m : ℕ,
    c (m + 1) = c m * (2 * (m : ℚ) - 1) / (2 * (m : ℚ) + 2)
  | 0 => by simp [c]
  | n + 1 => by
    have hrecQ : ((n + 2 : ℚ)) * (catalan (n + 1) : ℚ) =
        2 * (2 * (n : ℚ) + 1) * (catalan n : ℚ) := by
      exact_mod_cast catalan_recurrence n
    simp only [c, pow_succ]
    push_cast
    have h4 : (4 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hn2 : 2 * ((n : ℚ) + 1) + 2 ≠ 0 := by positivity
    field_simp [h4, hn2]
    linear_combination -2 * hrecQ

private lemma c_neg {m : ℕ} (hm : 1 ≤ m) : c m < 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [c]
  have hcat : (0 : ℚ) < (catalan n : ℚ) := Nat.cast_pos.mpr (catalan_pos n)
  have hden : (0 : ℚ) < 2 * 4 ^ n := by positivity
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hcat) hden

private lemma c_ne_zero (m : ℕ) : c m ≠ 0 := by
  rcases m with _ | n
  · simp [c]
  · exact (c_neg (Nat.succ_pos n)).ne

private lemma abs_c_le_half : ∀ {m : ℕ}, 1 ≤ m → |c m| ≤ 1 / 2
  | 0, hm => by omega
  | 1, _ => by simp [c]; norm_num
  | m + 2, _ => by
    have ih := abs_c_le_half (m := m + 1) (by omega)
    rw [c_succ_eq (m + 1), abs_div, abs_mul]
    have hnum_nonneg : (0 : ℚ) ≤ 2 * ((m + 1 : ℕ) : ℚ) - 1 := by push_cast; linarith
    have hden_pos : (0 : ℚ) < 2 * ((m + 1 : ℕ) : ℚ) + 2 := by push_cast; positivity
    have hfrac : |2 * ((m + 1 : ℕ) : ℚ) - 1| / |2 * ((m + 1 : ℕ) : ℚ) + 2| ≤ 1 := by
      rw [abs_of_nonneg hnum_nonneg, abs_of_pos hden_pos, div_le_one hden_pos]
      linarith
    calc
      |c (m + 1)| * |2 * ((m + 1 : ℕ) : ℚ) - 1| / |2 * ((m + 1 : ℕ) : ℚ) + 2|
          = |c (m + 1)| * (|2 * ((m + 1 : ℕ) : ℚ) - 1| / |2 * ((m + 1 : ℕ) : ℚ) + 2|) := by ring
      _ ≤ |c (m + 1)| * 1 := mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)
      _ = |c (m + 1)| := mul_one _
      _ ≤ 1 / 2 := ih

private lemma abs_c_le_one (m : ℕ) : |c m| ≤ 1 := by
  rcases m with _ | n
  · simp [c]
  · linarith [abs_c_le_half (m := n + 1) (Nat.succ_pos n)]

private lemma c_ratio_eq {r : ℕ} (hr : 1 ≤ r) :
    c r / c (r + 1) = (2 * (r : ℚ) + 2) / (2 * (r : ℚ) - 1) := by
  have hcr : c r ≠ 0 := c_ne_zero r
  have hnum : 2 * (r : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
    linarith
  have hden : 2 * (r : ℚ) + 2 ≠ 0 := by positivity
  rw [c_succ_eq r]
  field_simp [hcr, hnum, hden]

private lemma clear_denom_c (r m : ℕ) (hm : m ≤ r) :
    ∃ a : ℤ, ((2 * 4 ^ r : ℕ) : ℚ) * c m = (a : ℚ) := by
  rcases m with _ | u
  · refine ⟨(2 * 4 ^ r : ℕ), ?_⟩
    simp [c]
  · refine ⟨-((4 ^ (r - u) * catalan u : ℕ) : ℤ), ?_⟩
    have hu : u ≤ r := by omega
    have hpow : (4 : ℚ) ^ r = (4 : ℚ) ^ u * (4 : ℚ) ^ (r - u) := by
      rw [← pow_add, Nat.add_sub_of_le hu]
    have h4u : (4 : ℚ) ^ u ≠ 0 := pow_ne_zero u (by norm_num)
    simp only [c]
    push_cast
    rw [hpow]
    field_simp [h4u]

private lemma c_conv : ∀ n : ℕ,
    ∑ k ∈ Finset.range (n + 1), c k * c (n - k) =
      if n = 0 then 1 else if n = 1 then -1 else 0
  | 0 => by simp [c]
  | 1 => by simp [Finset.sum_range_succ, c]
  | m + 2 => by
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      Nat.reduceEqDiff]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_self, Nat.sub_zero, c, mul_one, one_mul]
    have hinner :
        ∑ j ∈ Finset.range (m + 1),
            (-(catalan j : ℚ) / (2 * 4 ^ j)) * c (m + 2 - (j + 1)) =
          (∑ j ∈ Finset.range (m + 1), (catalan j * catalan (m - j) : ℚ)) / (4 * 4 ^ m) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : m + 2 - (j + 1) = (m - j) + 1 := by omega
      rw [hsub]
      simp only [c]
      have hpow : (4 : ℚ) ^ j * (4 : ℚ) ^ (m - j) = (4 : ℚ) ^ m := by
        rw [← pow_add, Nat.add_sub_of_le hjle]
      have h4j : (4 : ℚ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      have h4mj : (4 : ℚ) ^ (m - j) ≠ 0 := pow_ne_zero (m - j) (by norm_num)
      have h4m : (4 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      field_simp [h4j, h4mj, h4m]
      rw [← hpow]
      ring
    have hcat_sum :
        ∑ j ∈ Finset.range (m + 1), (catalan j * catalan (m - j) : ℚ) =
          (catalan (m + 1) : ℚ) := by
      have hN : ∑ j ∈ Finset.range (m + 1), catalan j * catalan (m - j) = catalan (m + 1) := by
        rw [catalan_succ m, Fin.sum_univ_eq_sum_range (fun j => catalan j * catalan (m - j))]
      exact_mod_cast hN
    have hinner' :
        ∑ j ∈ Finset.range (m + 1), c (j + 1) * c (m + 2 - (j + 1)) =
          (catalan (m + 1) : ℚ) / (4 * 4 ^ m) := by
      simpa only [c] using hinner.trans (by rw [hcat_sum])
    have hgoal :
        (∑ j ∈ Finset.range (m + 1), c (j + 1) * c (m + 2 - (j + 1))) +
          (-(catalan (m + 1) : ℚ) / (2 * 4 ^ (m + 1))) +
          (-(catalan (m + 1) : ℚ) / (2 * 4 ^ (m + 1))) = 0 := by
      rw [hinner', pow_succ]
      have h4m : (4 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      field_simp [h4m]
      ring
    simpa only [c] using hgoal

private def polyP (n : ℕ) (z : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), (c m : ℝ) * z ^ m

private lemma polyP_sq_sub_one_sub (n : ℕ) (hn : 1 ≤ n) (z : ℝ) :
    polyP n z ^ 2 - (1 - z) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => n + 1 ≤ p.1 + p.2),
        (c p.1 : ℝ) * (c p.2 : ℝ) * z ^ (p.1 + p.2) := by
  let S := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  have hsq : polyP n z ^ 2 = ∑ p ∈ S, (c p.1 : ℝ) * (c p.2 : ℝ) * z ^ (p.1 + p.2) := by
    rw [sq, polyP, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pow_add]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun p => n + 1 ≤ p.1 + p.2)
    (fun p => (c p.1 : ℝ) * (c p.2 : ℝ) * z ^ (p.1 + p.2))
  have hlow :
      ∑ p ∈ S.filter (fun p => ¬ n + 1 ≤ p.1 + p.2),
          (c p.1 : ℝ) * (c p.2 : ℝ) * z ^ (p.1 + p.2) = 1 - z := by
    let T := (Finset.range (n + 1)).sigma (fun k => Finset.range (k + 1))
    have hbij :
        ∑ x ∈ T, (c x.2 : ℝ) * (c (x.1 - x.2) : ℝ) * z ^ (x.2 + (x.1 - x.2)) =
          ∑ p ∈ S.filter (fun p => ¬ n + 1 ≤ p.1 + p.2),
            (c p.1 : ℝ) * (c p.2 : ℝ) * z ^ (p.1 + p.2) := by
      refine Finset.sum_bij (fun x _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [T, Finset.mem_sigma, Finset.mem_range] at hx
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [T, Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
        have h1 : x₁.2 = x₂.2 := congrArg Prod.fst heq
        have h2 : x₁.1 - x₁.2 = x₂.1 - x₂.2 := congrArg Prod.snd heq
        have hk : x₁.1 = x₂.1 := by omega
        cases x₁; cases x₂
        simp only at hk h1
        subst hk; subst h1; rfl
      · intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
        · simp only [T, Finset.mem_sigma, Finset.mem_range]
          omega
        · ext <;> simp
      · intro x _
        rfl
    rw [← hbij]
    rw [Finset.sum_sigma]
    have hconv_sum :
        ∑ k ∈ Finset.range (n + 1),
            ∑ a ∈ Finset.range (k + 1), (c a : ℝ) * (c (k - a) : ℝ) * z ^ (a + (k - a)) =
          ∑ k ∈ Finset.range (n + 1),
            (if k = 0 then (1 : ℝ) else if k = 1 then -1 else 0) * z ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hterm :
          ∑ a ∈ Finset.range (k + 1), (c a : ℝ) * (c (k - a) : ℝ) * z ^ (a + (k - a)) =
            (∑ a ∈ Finset.range (k + 1), (c a : ℝ) * (c (k - a) : ℝ)) * z ^ k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hale : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [Nat.add_sub_of_le hale]
      rw [hterm]
      have hck : (∑ a ∈ Finset.range (k + 1), (c a : ℝ) * (c (k - a) : ℝ)) =
          if k = 0 then (1 : ℝ) else if k = 1 then -1 else 0 := by
        have hq := congrArg (Rat.cast (K := ℝ)) (c_conv k)
        simpa only [Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast (K := ℝ)),
          Rat.cast_one, Rat.cast_neg, Rat.cast_zero] using hq
      rw [hck]
    rw [hconv_sum]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl]
    have hsum_tail : ∀ t : ℕ,
        ∑ k ∈ Finset.range (t + 2),
            (if k = 0 then (1 : ℝ) else if k = 1 then -1 else 0) * z ^ k = 1 - z := by
      intro t
      induction t with
      | zero =>
        simp [Finset.sum_range_succ]
        ring
      | succ t iht =>
        rw [Finset.sum_range_succ, iht]
        simp
    exact hsum_tail m
  linarith

private lemma abs_polyP_sq_sub_one_sub_le (n : ℕ) (hn : 1 ≤ n) {z : ℝ} (hz : |z| ≤ 1) :
    |polyP n z ^ 2 - (1 - z)| ≤ ((n + 1 : ℝ) ^ 2) * |z| ^ (n + 1) := by
  rw [polyP_sq_sub_one_sub n hn z]
  let F := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => n + 1 ≤ p.1 + p.2)
  calc
    |∑ p ∈ F, (c p.1 : ℝ) * (c p.2 : ℝ) * z ^ (p.1 + p.2)|
        ≤ ∑ p ∈ F, |(c p.1 : ℝ) * (c p.2 : ℝ) * z ^ (p.1 + p.2)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ F, |z| ^ (n + 1) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_le : n + 1 ≤ p.1 + p.2 := (Finset.mem_filter.mp hp).2
        have hc1 : |(c p.1 : ℝ)| ≤ 1 := by exact_mod_cast abs_c_le_one p.1
        have hc2 : |(c p.2 : ℝ)| ≤ 1 := by exact_mod_cast abs_c_le_one p.2
        have hzpow : |z| ^ (p.1 + p.2) ≤ |z| ^ (n + 1) :=
          pow_le_pow_of_le_one (abs_nonneg z) hz hp_le
        rw [abs_mul, abs_mul, abs_pow]
        have hmul : |(c p.1 : ℝ)| * |(c p.2 : ℝ)| ≤ 1 := by nlinarith [abs_nonneg (c p.1 : ℝ)]
        calc
          |(c p.1 : ℝ)| * |(c p.2 : ℝ)| * |z| ^ (p.1 + p.2)
              ≤ 1 * |z| ^ (p.1 + p.2) := mul_le_mul_of_nonneg_right hmul (by positivity)
          _ = |z| ^ (p.1 + p.2) := one_mul _
          _ ≤ |z| ^ (n + 1) := hzpow
    _ = (F.card : ℝ) * |z| ^ (n + 1) := by simp
    _ ≤ ((n + 1 : ℝ) ^ 2) * |z| ^ (n + 1) := by
        have hcard : F.card ≤ (n + 1) ^ 2 := by
          calc
            F.card ≤ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).card :=
              Finset.card_filter_le _ _
            _ = (n + 1) ^ 2 := by simp [sq]
        have hcardR : (F.card : ℝ) ≤ ((n + 1 : ℝ) ^ 2) := by exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcardR (by positivity)

private lemma geom_half_sum_le (n : ℕ) :
    ∑ m ∈ Finset.range n, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) ≤ 1 / 2 := by
  have heq : ∀ k : ℕ,
      ∑ m ∈ Finset.range k, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) =
        1 / 2 - (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [heq n]
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
  linarith

private lemma half_le_polyP (n : ℕ) {z : ℝ} (hz : |z| ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ polyP n z := by
  rw [polyP, Finset.sum_range_succ']
  have hc0 : (c 0 : ℝ) * z ^ 0 = 1 := by simp [c]
  rw [hc0]
  have htail :
      |∑ m ∈ Finset.range n, (c (m + 1) : ℝ) * z ^ (m + 1)| ≤ 1 / 2 := by
    calc
      |∑ m ∈ Finset.range n, (c (m + 1) : ℝ) * z ^ (m + 1)|
          ≤ ∑ m ∈ Finset.range n, |(c (m + 1) : ℝ) * z ^ (m + 1)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range n, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [abs_mul, abs_pow]
          have hc : |(c (m + 1) : ℝ)| ≤ 1 / 2 := by
            have hq := Rat.cast_le (K := ℝ).mpr (abs_c_le_half (m := m + 1) (Nat.succ_pos m))
            simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hq
          have hzp : |z| ^ (m + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
            pow_le_pow_left₀ (abs_nonneg z) hz (m + 1)
          exact mul_le_mul hc hzp (by positivity) (by norm_num)
      _ ≤ 1 / 2 := geom_half_sum_le n
  linarith [neg_abs_le (∑ m ∈ Finset.range n, (c (m + 1) : ℝ) * z ^ (m + 1))]

private lemma abs_sqrt_sub_polyP_le (n : ℕ) (hn : 1 ≤ n) {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |Real.sqrt (1 - z) - polyP n z| ≤ ((n + 1 : ℝ) ^ 2) * |z| ^ (n + 1) := by
  have h1z : (1 / 2 : ℝ) ≤ 1 - z := by linarith [le_abs_self z]
  have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (1 - z) := by
    have h4 : (1 / 2 : ℝ) ^ 2 ≤ 1 - z := by linarith
    calc
      (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 - z) := Real.sqrt_le_sqrt h4
  have hpoly : (1 / 2 : ℝ) ≤ polyP n z := half_le_polyP n hz
  have hsum : (1 : ℝ) ≤ Real.sqrt (1 - z) + polyP n z := by linarith
  have hsq : Real.sqrt (1 - z) ^ 2 = 1 - z := Real.sq_sqrt (by linarith)
  have hmul : |Real.sqrt (1 - z) - polyP n z| * (Real.sqrt (1 - z) + polyP n z) =
      |polyP n z ^ 2 - (1 - z)| := by
    rw [← abs_of_pos (by linarith : (0 : ℝ) < Real.sqrt (1 - z) + polyP n z), ← abs_mul]
    rw [abs_sub_comm (polyP n z ^ 2)]
    congr 1
    nlinarith [hsq]
  have hz1 : |z| ≤ 1 := by linarith
  calc
    |Real.sqrt (1 - z) - polyP n z|
        ≤ |Real.sqrt (1 - z) - polyP n z| * (Real.sqrt (1 - z) + polyP n z) :=
          le_mul_of_one_le_right (abs_nonneg _) hsum
    _ = |polyP n z ^ 2 - (1 - z)| := hmul
    _ ≤ ((n + 1 : ℝ) ^ 2) * |z| ^ (n + 1) := abs_polyP_sq_sub_one_sub_le n hn hz1

end TaylorSqrt

section LargeRatio

private def approxB (r pi i h : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (r + 1), (c m : ℝ) * ((-1 : ℝ) ^ pi) ^ m * (Nat.fib (h - 2 * m * i) : ℝ)

private lemma neg_one_pow_eq_of_mod_two {n p : ℕ} (h : n % 2 = p) :
    (-1 : ℝ) ^ n = (-1 : ℝ) ^ p := by
  have hdiv : n = 2 * (n / 2) + p := by omega
  rw [hdiv, pow_add, pow_mul]
  norm_num

private lemma sqrt5_mul_k_sub_approx (C k i j h pi : ℕ)
    (hi : 1 ≤ i) (hgt : 3 * i < j) (hpar : i % 2 = j % 2) (hpi : i % 2 = pi)
    (h2h : 2 * h = i + j) (heq : k ^ 2 + C = Nat.fib i * Nat.fib j) :
    |Real.sqrt 5 * (k : ℝ) -
        phi ^ h * Real.sqrt (1 - (-1 : ℝ) ^ pi * phi ^ (-(2 * (i : ℤ))))| ≤
      (10 * (C : ℝ) + 4) * phi ^ (-(2 * (i : ℤ))) := by
  let s : ℝ := (-1 : ℝ) ^ pi
  let z : ℝ := s * phi ^ (-(2 * (i : ℤ)))
  have hs_i : (-1 : ℝ) ^ i = s := neg_one_pow_eq_of_mod_two hpi
  have hs_j : (-1 : ℝ) ^ j = s := neg_one_pow_eq_of_mod_two (hpar.symm.trans hpi)
  have hs_abs : |s| = 1 := by
    dsimp [s]
    rw [abs_pow, abs_neg, abs_one, one_pow]
  have hs_sq : s * s = 1 := by
    dsimp [s]
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have h2ih : 2 * i < h := by omega
  have h5k2 : 5 * (k : ℝ) ^ 2 =
      phi ^ (2 * h) * (1 - z) - s * phi ^ ((2 * (i : ℤ)) - (2 * (h : ℤ))) +
        phi ^ (-(2 * (h : ℤ))) - 5 * (C : ℝ) := by
    have heqR : (k : ℝ) ^ 2 + (C : ℝ) = (Nat.fib i : ℝ) * (Nat.fib j : ℝ) := by
      exact_mod_cast heq
    have h5prod : 5 * ((Nat.fib i : ℝ) * (Nat.fib j : ℝ)) =
        (phi ^ i - psi ^ i) * (phi ^ j - psi ^ j) := by
      calc
        5 * ((Nat.fib i : ℝ) * (Nat.fib j : ℝ))
            = (Real.sqrt 5 * (Nat.fib i : ℝ)) * (Real.sqrt 5 * (Nat.fib j : ℝ)) := by
              linear_combination -((Nat.fib i : ℝ) * (Nat.fib j : ℝ)) * sqrt5_sq
        _ = (phi ^ i - psi ^ i) * (phi ^ j - psi ^ j) := by
            rw [sqrt5_mul_fib, sqrt5_mul_fib]
    have hterm1 : phi ^ i * phi ^ j = phi ^ (2 * h) := by
      rw [← pow_add, h2h]
    have hterm2 : psi ^ i * phi ^ j = phi ^ (2 * h) * z := by
      rw [psi_pow_eq i, hs_i]
      dsimp [z]
      have hexp : -(i : ℤ) + (j : ℤ) = (2 * (h : ℤ)) + -(2 * (i : ℤ)) := by omega
      calc
        s * phi ^ (-(i : ℤ)) * phi ^ j
            = s * (phi ^ (-(i : ℤ)) * phi ^ (j : ℤ)) := by rw [zpow_natCast]; ring
        _ = s * phi ^ (-(i : ℤ) + (j : ℤ)) := by rw [← zpow_add₀ phi_ne_zero]
        _ = s * phi ^ ((2 * (h : ℤ)) + -(2 * (i : ℤ))) := by rw [hexp]
        _ = s * (phi ^ (2 * (h : ℤ)) * phi ^ (-(2 * (i : ℤ)))) := by rw [zpow_add₀ phi_ne_zero]
        _ = phi ^ (2 * h) * (s * phi ^ (-(2 * (i : ℤ)))) := by
            rw [show (2 * (h : ℤ)) = ((2 * h : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]; ring
    have hterm3 : phi ^ i * psi ^ j = s * phi ^ ((2 * (i : ℤ)) - (2 * (h : ℤ))) := by
      rw [psi_pow_eq j, hs_j]
      have hexp : (i : ℤ) + -(j : ℤ) = (2 * (i : ℤ)) - (2 * (h : ℤ)) := by omega
      calc
        phi ^ i * (s * phi ^ (-(j : ℤ)))
            = s * (phi ^ (i : ℤ) * phi ^ (-(j : ℤ))) := by rw [zpow_natCast]; ring
        _ = s * phi ^ ((i : ℤ) + -(j : ℤ)) := by rw [← zpow_add₀ phi_ne_zero]
        _ = s * phi ^ ((2 * (i : ℤ)) - (2 * (h : ℤ))) := by rw [hexp]
    have hterm4 : psi ^ i * psi ^ j = phi ^ (-(2 * (h : ℤ))) := by
      rw [psi_pow_eq i, psi_pow_eq j, hs_i, hs_j]
      have hexp : -(i : ℤ) + -(j : ℤ) = -(2 * (h : ℤ)) := by omega
      calc
        s * phi ^ (-(i : ℤ)) * (s * phi ^ (-(j : ℤ)))
            = (s * s) * (phi ^ (-(i : ℤ)) * phi ^ (-(j : ℤ))) := by ring
        _ = 1 * phi ^ (-(i : ℤ) + -(j : ℤ)) := by rw [hs_sq, ← zpow_add₀ phi_ne_zero]
        _ = phi ^ (-(2 * (h : ℤ))) := by rw [one_mul, hexp]
    have hexpand : (phi ^ i - psi ^ i) * (phi ^ j - psi ^ j) =
        phi ^ i * phi ^ j - psi ^ i * phi ^ j - phi ^ i * psi ^ j + psi ^ i * psi ^ j := by
      ring
    rw [hexpand, hterm1, hterm2, hterm3, hterm4] at h5prod
    linarith
  have hsq_diff : |5 * (k : ℝ) ^ 2 - phi ^ (2 * h) * (1 - z)| ≤ 5 * (C : ℝ) + 2 := by
    have heq_diff : 5 * (k : ℝ) ^ 2 - phi ^ (2 * h) * (1 - z) =
        (-s * phi ^ ((2 * (i : ℤ)) - (2 * (h : ℤ))) + phi ^ (-(2 * (h : ℤ)))) - 5 * (C : ℝ) := by
      linarith
    rw [heq_diff]
    have hle1 : phi ^ ((2 * (i : ℤ)) - (2 * (h : ℤ))) ≤ 1 := by
      simpa using phi_zpow_mono (a := (2 * (i : ℤ)) - (2 * (h : ℤ))) (b := 0) (by omega)
    have hle2 : phi ^ (-(2 * (h : ℤ))) ≤ 1 := by
      simpa using phi_zpow_mono (a := -(2 * (h : ℤ))) (b := 0) (by omega)
    have hpos1 : 0 < phi ^ ((2 * (i : ℤ)) - (2 * (h : ℤ))) := zpow_pos phi_pos _
    have hpos2 : 0 < phi ^ (-(2 * (h : ℤ))) := zpow_pos phi_pos _
    calc
      |(-s * phi ^ ((2 * (i : ℤ)) - (2 * (h : ℤ))) + phi ^ (-(2 * (h : ℤ)))) - 5 * (C : ℝ)|
          ≤ |-s * phi ^ ((2 * (i : ℤ)) - (2 * (h : ℤ))) + phi ^ (-(2 * (h : ℤ)))| +
              |5 * (C : ℝ)| := abs_sub _ _
      _ ≤ |-s * phi ^ ((2 * (i : ℤ)) - (2 * (h : ℤ)))| + |phi ^ (-(2 * (h : ℤ)))| +
            5 * (C : ℝ) := by
          have hC0 : |5 * (C : ℝ)| = 5 * (C : ℝ) := abs_of_nonneg (by positivity)
          linarith [abs_add_le (-s * phi ^ ((2 * (i : ℤ)) - (2 * (h : ℤ))))
            (phi ^ (-(2 * (h : ℤ))))]
      _ = 1 * phi ^ ((2 * (i : ℤ)) - (2 * (h : ℤ))) + phi ^ (-(2 * (h : ℤ))) + 5 * (C : ℝ) := by
          rw [abs_mul, abs_neg, hs_abs, abs_of_pos hpos1, abs_of_pos hpos2]
      _ ≤ 5 * (C : ℝ) + 2 := by linarith
  have hz_abs : |z| ≤ 1 / 2 := by
    dsimp [z]
    rw [abs_mul, hs_abs, one_mul, abs_of_pos (zpow_pos phi_pos _)]
    exact phi_zpow_neg_two_le_half i hi
  have h1z : (1 / 2 : ℝ) ≤ 1 - z := by linarith [le_abs_self z]
  have hsqrt_lb : (1 / 2 : ℝ) ≤ Real.sqrt (1 - z) := by
    have h4 : (1 / 2 : ℝ) ^ 2 ≤ 1 - z := by linarith
    calc
      (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 - z) := Real.sqrt_le_sqrt h4
  have hden_lb : (1 / 2 : ℝ) * phi ^ h ≤
      Real.sqrt 5 * (k : ℝ) + phi ^ h * Real.sqrt (1 - z) := by
    have h1 : (0 : ℝ) ≤ Real.sqrt 5 * (k : ℝ) := by positivity
    have h2 : (1 / 2 : ℝ) * phi ^ h ≤ phi ^ h * Real.sqrt (1 - z) := by
      have := mul_le_mul_of_nonneg_left hsqrt_lb (pow_nonneg phi_pos.le h)
      linarith
    linarith
  have hden_pos : 0 < Real.sqrt 5 * (k : ℝ) + phi ^ h * Real.sqrt (1 - z) := by
    have : 0 < (1 / 2 : ℝ) * phi ^ h := by positivity
    linarith
  have hprod : |Real.sqrt 5 * (k : ℝ) - phi ^ h * Real.sqrt (1 - z)| *
      (Real.sqrt 5 * (k : ℝ) + phi ^ h * Real.sqrt (1 - z)) =
      |5 * (k : ℝ) ^ 2 - phi ^ (2 * h) * (1 - z)| := by
    rw [← abs_of_pos hden_pos, ← abs_mul]
    congr 1
    have h5 : Real.sqrt 5 ^ 2 = 5 := sqrt5_sq
    have hsqz : Real.sqrt (1 - z) ^ 2 = 1 - z := Real.sq_sqrt (by linarith)
    have hphi2h : (phi ^ h) ^ 2 = phi ^ (2 * h) := by rw [← pow_mul, mul_comm]
    nlinarith [h5, hsqz, hphi2h]
  have hstep1 : |Real.sqrt 5 * (k : ℝ) - phi ^ h * Real.sqrt (1 - z)| ≤
      (10 * (C : ℝ) + 4) * phi ^ (-(h : ℤ)) := by
    have h1 : |Real.sqrt 5 * (k : ℝ) - phi ^ h * Real.sqrt (1 - z)| * ((1 / 2 : ℝ) * phi ^ h) ≤
        5 * (C : ℝ) + 2 := by
      calc
        |Real.sqrt 5 * (k : ℝ) - phi ^ h * Real.sqrt (1 - z)| * ((1 / 2 : ℝ) * phi ^ h)
            ≤ |Real.sqrt 5 * (k : ℝ) - phi ^ h * Real.sqrt (1 - z)| *
                (Real.sqrt 5 * (k : ℝ) + phi ^ h * Real.sqrt (1 - z)) :=
              mul_le_mul_of_nonneg_left hden_lb (abs_nonneg _)
        _ = |5 * (k : ℝ) ^ 2 - phi ^ (2 * h) * (1 - z)| := hprod
        _ ≤ 5 * (C : ℝ) + 2 := hsq_diff
    have hphih_pos : 0 < phi ^ h := pow_pos phi_pos h
    rw [zpow_neg, zpow_natCast]
    have h2 : |Real.sqrt 5 * (k : ℝ) - phi ^ h * Real.sqrt (1 - z)| ≤
        (5 * (C : ℝ) + 2) / ((1 / 2 : ℝ) * phi ^ h) :=
      (le_div_iff₀ (by positivity)).mpr h1
    have h3 : (5 * (C : ℝ) + 2) / ((1 / 2 : ℝ) * phi ^ h) =
        (10 * (C : ℝ) + 4) * (phi ^ h)⁻¹ := by
      field_simp [hphih_pos.ne']
      ring
    linarith
  have hmono : phi ^ (-(h : ℤ)) ≤ phi ^ (-(2 * (i : ℤ))) :=
    phi_zpow_mono (by omega)
  exact le_trans hstep1 (mul_le_mul_of_nonneg_left hmono (by positivity))

private lemma sqrt5_mul_approxB_eq (r pi pt i h t : ℕ)
    (hh : h = 2 * r * i + t) (hpt : t % 2 = pt) :
    Real.sqrt 5 * approxB r pi i h =
      phi ^ h * polyP r ((-1 : ℝ) ^ pi * phi ^ (-(2 * (i : ℤ)))) -
        (c r : ℝ) * ((-1 : ℝ) ^ pi) ^ r * (-1 : ℝ) ^ pt * phi ^ (-(t : ℤ)) -
        ∑ m ∈ Finset.range r,
          (c m : ℝ) * ((-1 : ℝ) ^ pi) ^ m * (-1 : ℝ) ^ pt *
            phi ^ (-((h - 2 * m * i : ℕ) : ℤ)) := by
  let s : ℝ := (-1 : ℝ) ^ pi
  let τ : ℝ := (-1 : ℝ) ^ pt
  let z : ℝ := s * phi ^ (-(2 * (i : ℤ)))
  have h1 : Real.sqrt 5 * approxB r pi i h =
      ∑ m ∈ Finset.range (r + 1),
        (c m : ℝ) * s ^ m * (phi ^ (h - 2 * m * i) - psi ^ (h - 2 * m * i)) := by
    dsimp [approxB, s]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← sqrt5_mul_fib]
    ring
  rw [h1]
  have hsplit :
      (∑ m ∈ Finset.range (r + 1),
          (c m : ℝ) * s ^ m * (phi ^ (h - 2 * m * i) - psi ^ (h - 2 * m * i))) =
        (∑ m ∈ Finset.range (r + 1), (c m : ℝ) * s ^ m * phi ^ (h - 2 * m * i)) -
        (∑ m ∈ Finset.range (r + 1), (c m : ℝ) * s ^ m * psi ^ (h - 2 * m * i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hsplit]
  have hfirst :
      ∑ m ∈ Finset.range (r + 1), (c m : ℝ) * s ^ m * phi ^ (h - 2 * m * i) =
        phi ^ h * polyP r z := by
    rw [polyP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hle : 2 * m * i ≤ h := by
      have : 2 * m * i ≤ 2 * r * i := by nlinarith
      omega
    have hexp : ((h - 2 * m * i : ℕ) : ℤ) = (h : ℤ) + -(2 * (i : ℤ)) * (m : ℤ) := by
      rw [Nat.cast_sub hle]
      push_cast
      ring
    dsimp [z]
    rw [mul_pow, ← zpow_natCast phi (h - 2 * m * i), hexp, zpow_add₀ phi_ne_zero,
      zpow_natCast, zpow_mul, zpow_natCast]
    ring
  have hsecond :
      ∑ m ∈ Finset.range (r + 1), (c m : ℝ) * s ^ m * psi ^ (h - 2 * m * i) =
        (∑ m ∈ Finset.range r,
            (c m : ℝ) * s ^ m * τ * phi ^ (-((h - 2 * m * i : ℕ) : ℤ))) +
          (c r : ℝ) * s ^ r * τ * phi ^ (-(t : ℤ)) := by
    have hcongr :
        ∑ m ∈ Finset.range (r + 1), (c m : ℝ) * s ^ m * psi ^ (h - 2 * m * i) =
          ∑ m ∈ Finset.range (r + 1),
            (c m : ℝ) * s ^ m * τ * phi ^ (-((h - 2 * m * i : ℕ) : ℤ)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hmod : (h - 2 * m * i) % 2 = pt := by
        have hmul_eq : 2 * r * i = 2 * m * i + 2 * ((r - m) * i) := by
          have hr_eq : r = m + (r - m) := (Nat.add_sub_of_le hmr).symm
          nlinarith
        have hsub_eq : h - 2 * m * i = 2 * ((r - m) * i) + t := by omega
        rw [hsub_eq]
        omega
      rw [psi_pow_eq, neg_one_pow_eq_of_mod_two hmod]
      dsimp [τ]
      ring
    rw [hcongr, Finset.sum_range_succ]
    have hsub : h - 2 * r * i = t := by omega
    rw [hsub]
  rw [hfirst, hsecond]
  dsimp [s, τ, z]
  ring

private lemma main_approx_equal_parity (C r pi pt k i j h t : ℕ)
    (hi : 1 ≤ i) (hgt : 3 * i < j) (hpar : i % 2 = j % 2) (hpi : i % 2 = pi)
    (h2h : 2 * h = i + j) (hh : h = 2 * r * i + t) (ht : t < 2 * i) (hpt : t % 2 = pt)
    (heq : k ^ 2 + C = Nat.fib i * Nat.fib j) :
    |Real.sqrt 5 * ((k : ℝ) - approxB r pi i h) -
        ((c r : ℝ) * ((-1 : ℝ) ^ pi) ^ r * (-1 : ℝ) ^ pt * phi ^ (-(t : ℤ)) +
         (c (r + 1) : ℝ) * ((-1 : ℝ) ^ pi) ^ (r + 1) * phi ^ ((t : ℤ) - (2 * (i : ℤ))))| ≤
      ((10 * (C : ℝ) + 4) + ((r + 2 : ℝ) ^ 2) + (r : ℝ)) * phi ^ (-(2 * (i : ℤ))) := by
  let s : ℝ := (-1 : ℝ) ^ pi
  let τ : ℝ := (-1 : ℝ) ^ pt
  let z : ℝ := s * phi ^ (-(2 * (i : ℤ)))
  have hs_abs : |s| = 1 := by dsimp [s]; rw [abs_pow, abs_neg, abs_one, one_pow]
  have hτ_abs : |τ| = 1 := by dsimp [τ]; rw [abs_pow, abs_neg, abs_one, one_pow]
  have hz_abs_eq : |z| = phi ^ (-(2 * (i : ℤ))) := by
    dsimp [z]
    rw [abs_mul, hs_abs, one_mul, abs_of_pos (zpow_pos phi_pos _)]
  have hz_half : |z| ≤ 1 / 2 := by
    rw [hz_abs_eq]
    exact phi_zpow_neg_two_le_half i hi
  have hpoly_step : polyP (r + 1) z = polyP r z + (c (r + 1) : ℝ) * z ^ (r + 1) := by
    simp [polyP, Finset.sum_range_succ]
  have hnext_term :
      phi ^ h * ((c (r + 1) : ℝ) * z ^ (r + 1)) =
        (c (r + 1) : ℝ) * s ^ (r + 1) * phi ^ ((t : ℤ) - (2 * (i : ℤ))) := by
    have hexp : (h : ℤ) + -(2 * (i : ℤ)) * ((r + 1 : ℕ) : ℤ) = (t : ℤ) - (2 * (i : ℤ)) := by
      have hhZ : (h : ℤ) = 2 * (r : ℤ) * (i : ℤ) + (t : ℤ) := by exact_mod_cast hh
      push_cast
      linarith
    dsimp [z]
    rw [mul_pow, ← zpow_natCast phi h, ← zpow_natCast (phi ^ (-(2 * (i : ℤ)))) (r + 1),
      ← zpow_mul]
    calc
      phi ^ (h : ℤ) * ((c (r + 1) : ℝ) * (s ^ (r + 1) * phi ^ (-(2 * (i : ℤ)) * ((r + 1 : ℕ) : ℤ))))
          = (c (r + 1) : ℝ) * s ^ (r + 1) *
              (phi ^ (h : ℤ) * phi ^ (-(2 * (i : ℤ)) * ((r + 1 : ℕ) : ℤ))) := by ring
      _ = (c (r + 1) : ℝ) * s ^ (r + 1) * phi ^ ((h : ℤ) + -(2 * (i : ℤ)) * ((r + 1 : ℕ) : ℤ)) := by
          rw [← zpow_add₀ phi_ne_zero]
      _ = (c (r + 1) : ℝ) * s ^ (r + 1) * phi ^ ((t : ℤ) - (2 * (i : ℤ))) := by rw [hexp]
  have hident :
      Real.sqrt 5 * ((k : ℝ) - approxB r pi i h) -
        ((c r : ℝ) * s ^ r * τ * phi ^ (-(t : ℤ)) +
         (c (r + 1) : ℝ) * s ^ (r + 1) * phi ^ ((t : ℤ) - (2 * (i : ℤ)))) =
      (Real.sqrt 5 * (k : ℝ) - phi ^ h * Real.sqrt (1 - z)) +
        phi ^ h * (Real.sqrt (1 - z) - polyP (r + 1) z) +
        ∑ m ∈ Finset.range r,
          (c m : ℝ) * s ^ m * τ * phi ^ (-((h - 2 * m * i : ℕ) : ℤ)) := by
    have hB := sqrt5_mul_approxB_eq r pi pt i h t hh hpt
    change Real.sqrt 5 * approxB r pi i h =
      phi ^ h * polyP r z - (c r : ℝ) * s ^ r * τ * phi ^ (-(t : ℤ)) -
        ∑ m ∈ Finset.range r,
          (c m : ℝ) * s ^ m * τ * phi ^ (-((h - 2 * m * i : ℕ) : ℤ)) at hB
    rw [mul_sub, hB, hpoly_step]
    linarith [hnext_term]
  rw [show Real.sqrt 5 * ((k : ℝ) - approxB r pi i h) -
        ((c r : ℝ) * ((-1 : ℝ) ^ pi) ^ r * (-1 : ℝ) ^ pt * phi ^ (-(t : ℤ)) +
         (c (r + 1) : ℝ) * ((-1 : ℝ) ^ pi) ^ (r + 1) * phi ^ ((t : ℤ) - (2 * (i : ℤ)))) =
        (Real.sqrt 5 * (k : ℝ) - phi ^ h * Real.sqrt (1 - z)) +
          phi ^ h * (Real.sqrt (1 - z) - polyP (r + 1) z) +
          ∑ m ∈ Finset.range r,
            (c m : ℝ) * s ^ m * τ * phi ^ (-((h - 2 * m * i : ℕ) : ℤ)) from hident]
  have hterm1 : |Real.sqrt 5 * (k : ℝ) - phi ^ h * Real.sqrt (1 - z)| ≤
      (10 * (C : ℝ) + 4) * phi ^ (-(2 * (i : ℤ))) :=
    sqrt5_mul_k_sub_approx C k i j h pi hi hgt hpar hpi h2h heq
  have hterm2 : |phi ^ h * (Real.sqrt (1 - z) - polyP (r + 1) z)| ≤
      ((r + 2 : ℝ) ^ 2) * phi ^ (-(2 * (i : ℤ))) := by
    rw [abs_mul, abs_of_pos (pow_pos phi_pos h)]
    have htay := abs_sqrt_sub_polyP_le (r + 1) (Nat.succ_pos r) hz_half
    have hpow_z : phi ^ h * |z| ^ (r + 2) ≤ phi ^ (-(2 * (i : ℤ))) := by
      rw [hz_abs_eq, ← zpow_natCast phi h, ← zpow_natCast (phi ^ (-(2 * (i : ℤ)))) (r + 2),
        ← zpow_mul, ← zpow_add₀ phi_ne_zero]
      have hexp : (h : ℤ) + -(2 * (i : ℤ)) * ((r + 2 : ℕ) : ℤ) ≤ -(2 * (i : ℤ)) := by
        have hhZ : (h : ℤ) = 2 * (r : ℤ) * (i : ℤ) + (t : ℤ) := by exact_mod_cast hh
        have htZ : (t : ℤ) < 2 * (i : ℤ) := by exact_mod_cast ht
        push_cast
        linarith
      exact phi_zpow_mono hexp
    have hcast : (((r + 1 : ℕ) : ℝ) + 1) = (r + 2 : ℝ) := by push_cast; ring
    rw [hcast] at htay
    calc
      phi ^ h * |Real.sqrt (1 - z) - polyP (r + 1) z|
          ≤ phi ^ h * (((r + 2 : ℝ) ^ 2) * |z| ^ (r + 2)) :=
            mul_le_mul_of_nonneg_left htay (pow_nonneg phi_pos.le h)
      _ = ((r + 2 : ℝ) ^ 2) * (phi ^ h * |z| ^ (r + 2)) := by ring
      _ ≤ ((r + 2 : ℝ) ^ 2) * phi ^ (-(2 * (i : ℤ))) :=
          mul_le_mul_of_nonneg_left hpow_z (by positivity)
  have hterm3 :
      |∑ m ∈ Finset.range r,
          (c m : ℝ) * s ^ m * τ * phi ^ (-((h - 2 * m * i : ℕ) : ℤ))| ≤
        (r : ℝ) * phi ^ (-(2 * (i : ℤ))) := by
    calc
      |∑ m ∈ Finset.range r,
          (c m : ℝ) * s ^ m * τ * phi ^ (-((h - 2 * m * i : ℕ) : ℤ))|
          ≤ ∑ m ∈ Finset.range r,
              |(c m : ℝ) * s ^ m * τ * phi ^ (-((h - 2 * m * i : ℕ) : ℤ))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.range r, phi ^ (-(2 * (i : ℤ))) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmr : m + 1 ≤ r := Finset.mem_range.mp hm
          have hsub_ge : 2 * i ≤ h - 2 * m * i := by
            have hle_ri : 2 * m * i + 2 * i ≤ 2 * r * i := by nlinarith
            omega
          have hmono : phi ^ (-((h - 2 * m * i : ℕ) : ℤ)) ≤ phi ^ (-(2 * (i : ℤ))) :=
            phi_zpow_mono (by omega)
          have hc : |(c m : ℝ)| ≤ 1 := by exact_mod_cast abs_c_le_one m
          rw [abs_mul, abs_mul, abs_mul, abs_pow, hs_abs, one_pow, mul_one, hτ_abs, mul_one,
            abs_of_pos (zpow_pos phi_pos _)]
          calc
            |(c m : ℝ)| * phi ^ (-((h - 2 * m * i : ℕ) : ℤ))
                ≤ 1 * phi ^ (-((h - 2 * m * i : ℕ) : ℤ)) :=
                  mul_le_mul_of_nonneg_right hc (zpow_pos phi_pos _).le
            _ = phi ^ (-((h - 2 * m * i : ℕ) : ℤ)) := one_mul _
            _ ≤ phi ^ (-(2 * (i : ℤ))) := hmono
      _ = (r : ℝ) * phi ^ (-(2 * (i : ℤ))) := by simp
  have htri1 := abs_add_le
    ((Real.sqrt 5 * (k : ℝ) - phi ^ h * Real.sqrt (1 - z)) +
      phi ^ h * (Real.sqrt (1 - z) - polyP (r + 1) z))
    (∑ m ∈ Finset.range r, (c m : ℝ) * s ^ m * τ * phi ^ (-((h - 2 * m * i : ℕ) : ℤ)))
  have htri2 := abs_add_le
    (Real.sqrt 5 * (k : ℝ) - phi ^ h * Real.sqrt (1 - z))
    (phi ^ h * (Real.sqrt (1 - z) - polyP (r + 1) z))
  linarith

private lemma exists_int_clear_denom_B (r pi k i h : ℕ) :
    ∃ N : ℤ, ((2 * 4 ^ r : ℕ) : ℝ) * ((k : ℝ) - approxB r pi i h) = (N : ℝ) := by
  have hB : ∃ M : ℤ, ((2 * 4 ^ r : ℕ) : ℝ) * approxB r pi i h = (M : ℝ) := by
    dsimp [approxB]
    rw [Finset.mul_sum]
    have hterm : ∀ m ∈ Finset.range (r + 1),
        ∃ a : ℤ, ((2 * 4 ^ r : ℕ) : ℝ) *
          ((c m : ℝ) * ((-1 : ℝ) ^ pi) ^ m * (Nat.fib (h - 2 * m * i) : ℝ)) = (a : ℝ) := by
      intro m hm
      obtain ⟨a, ha⟩ := clear_denom_c r m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      refine ⟨a * ((-1 : ℤ) ^ pi) ^ m * (Nat.fib (h - 2 * m * i) : ℤ), ?_⟩
      have haR : ((2 * 4 ^ r : ℕ) : ℝ) * (c m : ℝ) = (a : ℝ) := by
        have := congrArg (Rat.cast (K := ℝ)) ha
        simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] using this
      calc
        ((2 * 4 ^ r : ℕ) : ℝ) * ((c m : ℝ) * ((-1 : ℝ) ^ pi) ^ m * (Nat.fib (h - 2 * m * i) : ℝ))
            = (((2 * 4 ^ r : ℕ) : ℝ) * (c m : ℝ)) *
                ((-1 : ℝ) ^ pi) ^ m * (Nat.fib (h - 2 * m * i) : ℝ) := by ring
        _ = (a : ℝ) * ((-1 : ℝ) ^ pi) ^ m * (Nat.fib (h - 2 * m * i) : ℝ) := by rw [haR]
        _ = ((a * ((-1 : ℤ) ^ pi) ^ m * (Nat.fib (h - 2 * m * i) : ℤ) : ℤ) : ℝ) := by
            push_cast; rfl
    choose f hf using hterm
    refine ⟨∑ m ∈ (Finset.range (r + 1)).attach, f m.1 m.2, ?_⟩
    rw [Int.cast_sum, ← Finset.sum_attach (Finset.range (r + 1))]
    refine Finset.sum_congr rfl fun m _ => hf m.1 m.2
  obtain ⟨M, hM⟩ := hB
  refine ⟨((2 * 4 ^ r : ℕ) : ℤ) * (k : ℤ) - M, ?_⟩
  rw [mul_sub, hM]
  push_cast
  ring

private lemma lower_bound_two_term_sum (r pi pt : ℕ) (hr : 1 ≤ r) :
    let α : ℚ := c r * ((-1 : ℚ) ^ pi) ^ r * (-1 : ℚ) ^ pt
    let β : ℚ := c (r + 1) * ((-1 : ℚ) ^ pi) ^ (r + 1)
    ∃ γ : ℝ, 0 < γ ∧ ∀ w : ℤ, γ ≤ |(α : ℝ) * phi ^ (-w) + (β : ℝ) * phi ^ w| := by
  intro α β
  have hcr_neg : (c r : ℝ) < 0 := by exact_mod_cast c_neg hr
  have hcr1_neg : (c (r + 1) : ℝ) < 0 := by exact_mod_cast c_neg (Nat.succ_pos r)
  have hα_abs : |(α : ℝ)| = -(c r : ℝ) := by
    dsimp [α]
    push_cast
    simp [abs_mul, abs_pow, abs_of_neg hcr_neg]
  have hβ_abs : |(β : ℝ)| = -(c (r + 1) : ℝ) := by
    dsimp [β]
    push_cast
    simp [abs_mul, abs_pow, abs_of_neg hcr1_neg]
  have hα_pos : 0 < |(α : ℝ)| := by linarith [hα_abs, hcr_neg]
  have hβ_pos : 0 < |(β : ℝ)| := by linarith [hβ_abs, hcr1_neg]
  have hratio : |(α : ℝ)| / |(β : ℝ)| = (2 * (r : ℝ) + 2) / (2 * (r : ℝ) - 1) := by
    rw [hα_abs, hβ_abs, neg_div_neg_eq]
    have hq := congrArg (Rat.cast (K := ℝ)) (c_ratio_eq hr)
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_ofNat, Rat.cast_one] using hq
  let g : ℤ → ℝ := fun w => |(β : ℝ)| * phi ^ w - |(α : ℝ)| * phi ^ (-w)
  have hg_mono : ∀ {w₁ w₂ : ℤ}, w₁ ≤ w₂ → g w₁ ≤ g w₂ := by
    intro w₁ w₂ hw
    dsimp [g]
    have h1 : phi ^ w₁ ≤ phi ^ w₂ := phi_zpow_mono hw
    have h2 : phi ^ (-w₂) ≤ phi ^ (-w₁) := phi_zpow_mono (neg_le_neg hw)
    have h3 : |(β : ℝ)| * phi ^ w₁ ≤ |(β : ℝ)| * phi ^ w₂ :=
      mul_le_mul_of_nonneg_left h1 hβ_pos.le
    have h4 : |(α : ℝ)| * phi ^ (-w₂) ≤ |(α : ℝ)| * phi ^ (-w₁) :=
      mul_le_mul_of_nonneg_left h2 hα_pos.le
    linarith
  have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hden_pos : (0 : ℝ) < 2 * (r : ℝ) - 1 := by linarith
  have hg0 : g 0 < 0 := by
    dsimp [g]
    simp only [zpow_zero, mul_one]
    have h1 : (1 : ℝ) < |(α : ℝ)| / |(β : ℝ)| := by
      rw [hratio, one_lt_div hden_pos]
      linarith
    have h2 : |(β : ℝ)| < |(α : ℝ)| := (one_lt_div hβ_pos).mp h1
    linarith
  have hg2 : 0 < g 2 := by
    dsimp [g]
    have hle4 : |(α : ℝ)| / |(β : ℝ)| ≤ 4 := by
      rw [hratio, div_le_iff₀ hden_pos]
      linarith
    have hα_le : |(α : ℝ)| ≤ 4 * |(β : ℝ)| := (div_le_iff₀ hβ_pos).mp hle4
    have hphi2_pos : 0 < phi ^ 2 := pow_pos phi_pos 2
    have hmul : g 2 * phi ^ 2 = |(β : ℝ)| * phi ^ 4 - |(α : ℝ)| := by
      dsimp [g]
      have hz2 : phi ^ (2 : ℤ) = phi ^ 2 := by norm_cast
      have hzm2 : phi ^ (-2 : ℤ) = (phi ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
      rw [hz2, hzm2]
      field_simp [hphi2_pos.ne']
    have hpos_mul : 0 < g 2 * phi ^ 2 := by
      rw [hmul]
      nlinarith [four_lt_phi_pow_four, hβ_pos, hα_le]
    exact pos_of_mul_pos_left hpos_mul hphi2_pos.le
  have hg1 : g 1 ≠ 0 := by
    intro h0
    dsimp [g] at h0
    have hz1 : phi ^ (1 : ℤ) = phi := zpow_one phi
    have hzm1 : phi ^ (-1 : ℤ) = phi⁻¹ := zpow_neg_one phi
    rw [hz1, hzm1] at h0
    have hsq : phi ^ 2 = ((c r / c (r + 1) : ℚ) : ℝ) := by
      rw [Rat.cast_div]
      have hratio_c : |(α : ℝ)| / |(β : ℝ)| = (c r : ℝ) / (c (r + 1) : ℝ) := by
        rw [hα_abs, hβ_abs, neg_div_neg_eq]
      rw [← hratio_c]
      field_simp [phi_ne_zero, hβ_pos.ne']
      have hmul := congrArg (· * phi) h0
      field_simp [phi_ne_zero] at hmul
      linarith
    exact phi_sq_ne_rat (c r / c (r + 1)) hsq
  let γ : ℝ := min |g 0| (min |g 1| |g 2|)
  have hγ_pos : 0 < γ :=
    lt_min (abs_pos.mpr hg0.ne) (lt_min (abs_pos.mpr hg1) (abs_pos.mpr hg2.ne'))
  refine ⟨γ, hγ_pos, fun w => ?_⟩
  have hγ_le_abs : γ ≤ |g w| := by
    by_cases hw0 : w ≤ 0
    · have hle : g w ≤ g 0 := hg_mono hw0
      have hneg : g w < 0 := lt_of_le_of_lt hle hg0
      rw [abs_of_neg hneg]
      have : |g 0| = -g 0 := abs_of_neg hg0
      exact le_trans (min_le_left _ _) (by linarith)
    · by_cases hw1 : w = 1
      · rw [hw1]
        exact le_trans (min_le_right _ _) (min_le_left _ _)
      · have hw2 : 2 ≤ w := by omega
        have hle : g 2 ≤ g w := hg_mono hw2
        have hpos : 0 < g w := lt_of_lt_of_le hg2 hle
        rw [abs_of_pos hpos]
        have : |g 2| = g 2 := abs_of_pos hg2
        exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))
  have hrev : |g w| ≤ |(α : ℝ) * phi ^ (-w) + (β : ℝ) * phi ^ w| := by
    have h1 : |(β : ℝ) * phi ^ w| = |(β : ℝ)| * phi ^ w := by
      rw [abs_mul, abs_of_pos (zpow_pos phi_pos w)]
    have h2 : |(-(α : ℝ) * phi ^ (-w))| = |(α : ℝ)| * phi ^ (-w) := by
      rw [abs_mul, abs_neg, abs_of_pos (zpow_pos phi_pos (-w))]
    calc
      |g w| = abs (|(β : ℝ) * phi ^ w| - |(-(α : ℝ) * phi ^ (-w))|) := by
          dsimp [g]; rw [h1, h2]
      _ ≤ |((β : ℝ) * phi ^ w) - (-(α : ℝ) * phi ^ (-w))| :=
          abs_abs_sub_abs_le_abs_sub _ _
      _ = |(α : ℝ) * phi ^ (-w) + (β : ℝ) * phi ^ w| := by ring_nf
  exact le_trans hγ_le_abs hrev

private lemma exists_bound_i_fixed_slice (C r pi pt : ℕ) (hr : 1 ≤ r) :
    ∃ I₀ : ℕ, ∀ k i j h t : ℕ,
      1 ≤ i → 3 * i < j → i % 2 = j % 2 → i % 2 = pi →
      2 * h = i + j → h = 2 * r * i + t → t < 2 * i → t % 2 = pt →
      k ^ 2 + C = Nat.fib i * Nat.fib j → i ≤ I₀ := by
  let D : ℕ := 2 * 4 ^ r
  have hD_pos : (0 : ℝ) < (D : ℝ) := by dsimp [D]; positivity
  let α : ℚ := c r * ((-1 : ℚ) ^ pi) ^ r * (-1 : ℚ) ^ pt
  let β : ℚ := c (r + 1) * ((-1 : ℚ) ^ pi) ^ (r + 1)
  have hα_ne : α ≠ 0 := by
    dsimp [α]
    exact mul_ne_zero (mul_ne_zero (c_ne_zero r) (pow_ne_zero _ (pow_ne_zero _ (by norm_num))))
      (pow_ne_zero _ (by norm_num))
  have hβ_ne : β ≠ 0 := by
    dsimp [β]
    exact mul_ne_zero (c_ne_zero (r + 1)) (pow_ne_zero _ (pow_ne_zero _ (by norm_num)))
  let K : ℝ := (10 * (C : ℝ) + 4) + ((r + 2 : ℝ) ^ 2) + (r : ℝ)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  obtain ⟨T₀, hT₀⟩ :=
    exists_nat_lt_phi_pow (2 * (D : ℝ) * (|(α : ℝ)| + |(β : ℝ)|) / Real.sqrt 5)
  have hT₀_bound :
      (D : ℝ) * (|(α : ℝ)| + |(β : ℝ)|) / Real.sqrt 5 * phi ^ (-(T₀ : ℤ)) < 1 / 2 := by
    have hphiT : 0 < phi ^ T₀ := pow_pos phi_pos T₀
    rw [zpow_neg, zpow_natCast]
    have h1 : 2 * (D : ℝ) * (|(α : ℝ)| + |(β : ℝ)|) / Real.sqrt 5 * (phi ^ T₀)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hphiT]
      exact hT₀
    have h2 : 2 * ((D : ℝ) * (|(α : ℝ)| + |(β : ℝ)|) / Real.sqrt 5 * (phi ^ T₀)⁻¹) =
        2 * (D : ℝ) * (|(α : ℝ)| + |(β : ℝ)|) / Real.sqrt 5 * (phi ^ T₀)⁻¹ := by ring
    linarith
  have hDα_ne : ((D : ℚ) * α) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by dsimp [D]; positivity)) hα_ne
  have hDβ_ne : ((D : ℚ) * β) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by dsimp [D]; positivity)) hβ_ne
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_pos_le_abs_int_sub_family T₀
    (fun m => (((D : ℚ) * α : ℚ) : ℝ) * phi ^ (-(m : ℤ)) / Real.sqrt 5)
    (fun m _ n => int_ne_rat_mul_phi_zpow_div_sqrt5 ((D : ℚ) * α) hDα_ne m n)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_pos_le_abs_int_sub_family T₀
    (fun u => (((D : ℚ) * β : ℚ) : ℝ) * phi ^ (-(u : ℤ)) / Real.sqrt 5)
    (fun u _ n => int_ne_rat_mul_phi_zpow_div_sqrt5 ((D : ℚ) * β) hDβ_ne u n)
  obtain ⟨γ, hγ_pos, hγ⟩ := lower_bound_two_term_sum r pi pt hr
  let M₁ : ℝ := ((D : ℝ) * K / Real.sqrt 5 +
    (D : ℝ) * |(β : ℝ)| / Real.sqrt 5 * phi ^ T₀) / δ₁
  let M₂ : ℝ := ((D : ℝ) * K / Real.sqrt 5 +
    (D : ℝ) * |(α : ℝ)| / Real.sqrt 5 * phi ^ T₀) / δ₂
  let M₃ : ℝ := 2 * (D : ℝ) * K / Real.sqrt 5
  let M₄ : ℝ := K / γ
  let M : ℝ := max (max M₁ M₂) (max M₃ M₄)
  obtain ⟨I₀, hI₀⟩ := exists_nat_lt_phi_pow M
  refine ⟨I₀, fun k i j h t hi hgt hpar hpi h2h hh ht hpt heq => ?_⟩
  by_contra hnotle
  have hi_gt : I₀ < i := Nat.lt_of_not_ge hnotle
  have hphi_i : M < phi ^ i := lt_trans hI₀ (pow_lt_pow_right₀ one_lt_phi hi_gt)
  have hphi_2i : M < phi ^ (2 * i) :=
    lt_trans hI₀ (pow_lt_pow_right₀ one_lt_phi (by omega))
  have hphi_i_pos : 0 < phi ^ i := pow_pos phi_pos i
  have hphi_2i_pos : 0 < phi ^ (2 * i) := pow_pos phi_pos (2 * i)
  have hmain := main_approx_equal_parity C r pi pt k i j h t hi hgt hpar hpi h2h hh ht hpt heq
  have hαR : (α : ℝ) = (c r : ℝ) * ((-1 : ℝ) ^ pi) ^ r * (-1 : ℝ) ^ pt := by
    dsimp [α]; push_cast; rfl
  have hβR : (β : ℝ) = (c (r + 1) : ℝ) * ((-1 : ℝ) ^ pi) ^ (r + 1) := by
    dsimp [β]; push_cast; rfl
  rw [← hαR, ← hβR] at hmain
  obtain ⟨N, hN⟩ := exists_int_clear_denom_B r pi k i h
  have hN_approx :
      |(N : ℝ) -
        ((((D : ℚ) * α : ℚ) : ℝ) * phi ^ (-(t : ℤ)) / Real.sqrt 5 +
         (((D : ℚ) * β : ℚ) : ℝ) * phi ^ ((t : ℤ) - (2 * (i : ℤ))) / Real.sqrt 5)| ≤
        (D : ℝ) * K / Real.sqrt 5 * phi ^ (-(2 * (i : ℤ))) := by
    have hscale : 0 < (D : ℝ) / Real.sqrt 5 := div_pos hD_pos sqrt5_pos
    have hmul :
        |(D : ℝ) / Real.sqrt 5 *
          (Real.sqrt 5 * ((k : ℝ) - approxB r pi i h) -
            ((α : ℝ) * phi ^ (-(t : ℤ)) + (β : ℝ) * phi ^ ((t : ℤ) - (2 * (i : ℤ)))))| ≤
          (D : ℝ) / Real.sqrt 5 * (K * phi ^ (-(2 * (i : ℤ)))) := by
      rw [abs_mul, abs_of_pos hscale]
      exact mul_le_mul_of_nonneg_left hmain hscale.le
    have hLHS : (D : ℝ) / Real.sqrt 5 *
        (Real.sqrt 5 * ((k : ℝ) - approxB r pi i h) -
          ((α : ℝ) * phi ^ (-(t : ℤ)) + (β : ℝ) * phi ^ ((t : ℤ) - (2 * (i : ℤ))))) =
        (N : ℝ) -
          ((((D : ℚ) * α : ℚ) : ℝ) * phi ^ (-(t : ℤ)) / Real.sqrt 5 +
           (((D : ℚ) * β : ℚ) : ℝ) * phi ^ ((t : ℤ) - (2 * (i : ℤ))) / Real.sqrt 5) := by
      have hDα : (((D : ℚ) * α : ℚ) : ℝ) = (D : ℝ) * (α : ℝ) := by push_cast; rfl
      have hDβ : (((D : ℚ) * β : ℚ) : ℝ) = (D : ℝ) * (β : ℝ) := by push_cast; rfl
      rw [hDα, hDβ, ← hN]
      dsimp [D]
      field_simp [sqrt5_ne_zero]
    have hRHS : (D : ℝ) / Real.sqrt 5 * (K * phi ^ (-(2 * (i : ℤ)))) =
        (D : ℝ) * K / Real.sqrt 5 * phi ^ (-(2 * (i : ℤ))) := by ring
    rw [hLHS, hRHS] at hmul
    exact hmul
  by_cases hcase1 : t ≤ T₀
  · have hlow := hδ₁ t hcase1 N
    have hβ_term :
        |(((D : ℚ) * β : ℚ) : ℝ) * phi ^ ((t : ℤ) - (2 * (i : ℤ))) / Real.sqrt 5| ≤
          (D : ℝ) * |(β : ℝ)| / Real.sqrt 5 * phi ^ T₀ * phi ^ (-(2 * (i : ℤ))) := by
      have hDβ : (((D : ℚ) * β : ℚ) : ℝ) = (D : ℝ) * (β : ℝ) := by push_cast; rfl
      rw [hDβ, abs_div, abs_mul, abs_mul, abs_of_pos hD_pos, abs_of_pos sqrt5_pos,
        abs_of_pos (zpow_pos phi_pos _)]
      have hphi_le : phi ^ ((t : ℤ) - (2 * (i : ℤ))) ≤
          phi ^ T₀ * phi ^ (-(2 * (i : ℤ))) := by
        rw [← zpow_natCast phi T₀, ← zpow_add₀ phi_ne_zero]
        exact phi_zpow_mono (by omega)
      have hcoef : 0 ≤ (D : ℝ) * |(β : ℝ)| / Real.sqrt 5 := by positivity
      calc
        (D : ℝ) * |(β : ℝ)| * phi ^ ((t : ℤ) - (2 * (i : ℤ))) / Real.sqrt 5
            = (D : ℝ) * |(β : ℝ)| / Real.sqrt 5 * phi ^ ((t : ℤ) - (2 * (i : ℤ))) := by ring
        _ ≤ (D : ℝ) * |(β : ℝ)| / Real.sqrt 5 * (phi ^ T₀ * phi ^ (-(2 * (i : ℤ)))) :=
            mul_le_mul_of_nonneg_left hphi_le hcoef
        _ = (D : ℝ) * |(β : ℝ)| / Real.sqrt 5 * phi ^ T₀ * phi ^ (-(2 * (i : ℤ))) := by ring
    have htri : |(N : ℝ) - (((D : ℚ) * α : ℚ) : ℝ) * phi ^ (-(t : ℤ)) / Real.sqrt 5| ≤
        |(N : ℝ) - ((((D : ℚ) * α : ℚ) : ℝ) * phi ^ (-(t : ℤ)) / Real.sqrt 5 +
          (((D : ℚ) * β : ℚ) : ℝ) * phi ^ ((t : ℤ) - (2 * (i : ℤ))) / Real.sqrt 5)| +
        |(((D : ℚ) * β : ℚ) : ℝ) * phi ^ ((t : ℤ) - (2 * (i : ℤ))) / Real.sqrt 5| := by
      have := abs_add_le
        ((N : ℝ) - ((((D : ℚ) * α : ℚ) : ℝ) * phi ^ (-(t : ℤ)) / Real.sqrt 5 +
          (((D : ℚ) * β : ℚ) : ℝ) * phi ^ ((t : ℤ) - (2 * (i : ℤ))) / Real.sqrt 5))
        ((((D : ℚ) * β : ℚ) : ℝ) * phi ^ ((t : ℤ) - (2 * (i : ℤ))) / Real.sqrt 5)
      ring_nf at this ⊢
      exact this
    have hM1 : M₁ < phi ^ (2 * i) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hphi_2i
    have hsmall :
        ((D : ℝ) * K / Real.sqrt 5 + (D : ℝ) * |(β : ℝ)| / Real.sqrt 5 * phi ^ T₀) *
          phi ^ (-(2 * (i : ℤ))) < δ₁ := by
      have h1 : (D : ℝ) * K / Real.sqrt 5 + (D : ℝ) * |(β : ℝ)| / Real.sqrt 5 * phi ^ T₀ <
          δ₁ * phi ^ (2 * i) := by
        have := (div_lt_iff₀ hδ₁_pos).mp hM1
        linarith
      rw [show (-(2 * (i : ℤ))) = -((2 * i : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast,
        ← div_eq_mul_inv, div_lt_iff₀ hphi_2i_pos]
      exact h1
    linarith
  · by_cases hcase2 : 2 * i - t ≤ T₀
    · let u : ℕ := 2 * i - t
      have hu_le : u ≤ T₀ := hcase2
      have hu_exp : (t : ℤ) - (2 * (i : ℤ)) = -(u : ℤ) := by dsimp [u]; omega
      have hlow := hδ₂ u hu_le N
      rw [← hu_exp] at hlow
      have hα_term :
          |(((D : ℚ) * α : ℚ) : ℝ) * phi ^ (-(t : ℤ)) / Real.sqrt 5| ≤
            (D : ℝ) * |(α : ℝ)| / Real.sqrt 5 * phi ^ T₀ * phi ^ (-(2 * (i : ℤ))) := by
        have hDα : (((D : ℚ) * α : ℚ) : ℝ) = (D : ℝ) * (α : ℝ) := by push_cast; rfl
        rw [hDα, abs_div, abs_mul, abs_mul, abs_of_pos hD_pos, abs_of_pos sqrt5_pos,
          abs_of_pos (zpow_pos phi_pos _)]
        have hphi_le : phi ^ (-(t : ℤ)) ≤ phi ^ T₀ * phi ^ (-(2 * (i : ℤ))) := by
          rw [← zpow_natCast phi T₀, ← zpow_add₀ phi_ne_zero]
          exact phi_zpow_mono (by omega)
        have hcoef : 0 ≤ (D : ℝ) * |(α : ℝ)| / Real.sqrt 5 := by positivity
        calc
          (D : ℝ) * |(α : ℝ)| * phi ^ (-(t : ℤ)) / Real.sqrt 5
              = (D : ℝ) * |(α : ℝ)| / Real.sqrt 5 * phi ^ (-(t : ℤ)) := by ring
          _ ≤ (D : ℝ) * |(α : ℝ)| / Real.sqrt 5 * (phi ^ T₀ * phi ^ (-(2 * (i : ℤ)))) :=
              mul_le_mul_of_nonneg_left hphi_le hcoef
          _ = (D : ℝ) * |(α : ℝ)| / Real.sqrt 5 * phi ^ T₀ * phi ^ (-(2 * (i : ℤ))) := by ring
      have htri : |(N : ℝ) - (((D : ℚ) * β : ℚ) : ℝ) * phi ^ ((t : ℤ) - (2 * (i : ℤ))) / Real.sqrt 5| ≤
          |(N : ℝ) - ((((D : ℚ) * α : ℚ) : ℝ) * phi ^ (-(t : ℤ)) / Real.sqrt 5 +
            (((D : ℚ) * β : ℚ) : ℝ) * phi ^ ((t : ℤ) - (2 * (i : ℤ))) / Real.sqrt 5)| +
          |(((D : ℚ) * α : ℚ) : ℝ) * phi ^ (-(t : ℤ)) / Real.sqrt 5| := by
        have := abs_add_le
          ((N : ℝ) - ((((D : ℚ) * α : ℚ) : ℝ) * phi ^ (-(t : ℤ)) / Real.sqrt 5 +
            (((D : ℚ) * β : ℚ) : ℝ) * phi ^ ((t : ℤ) - (2 * (i : ℤ))) / Real.sqrt 5))
          ((((D : ℚ) * α : ℚ) : ℝ) * phi ^ (-(t : ℤ)) / Real.sqrt 5)
        ring_nf at this ⊢
        exact this
      have hM2 : M₂ < phi ^ (2 * i) :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hphi_2i
      have hsmall :
          ((D : ℝ) * K / Real.sqrt 5 + (D : ℝ) * |(α : ℝ)| / Real.sqrt 5 * phi ^ T₀) *
            phi ^ (-(2 * (i : ℤ))) < δ₂ := by
        have h1 : (D : ℝ) * K / Real.sqrt 5 + (D : ℝ) * |(α : ℝ)| / Real.sqrt 5 * phi ^ T₀ <
            δ₂ * phi ^ (2 * i) := by
          have := (div_lt_iff₀ hδ₂_pos).mp hM2
          linarith
        rw [show (-(2 * (i : ℤ))) = -((2 * i : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast,
          ← div_eq_mul_inv, div_lt_iff₀ hphi_2i_pos]
        exact h1
      linarith
    · -- Case 3: both `t > T₀` and `2 * i - t > T₀`
      have ht_gt : T₀ < t := Nat.lt_of_not_ge hcase1
      have h2it_gt : T₀ < 2 * i - t := Nat.lt_of_not_ge hcase2
      have hphit : phi ^ (-(t : ℤ)) ≤ phi ^ (-(T₀ : ℤ)) := phi_zpow_mono (by omega)
      have hphi2it : phi ^ ((t : ℤ) - (2 * (i : ℤ))) ≤ phi ^ (-(T₀ : ℤ)) :=
        phi_zpow_mono (by omega)
      have hDα : (((D : ℚ) * α : ℚ) : ℝ) = (D : ℝ) * (α : ℝ) := by push_cast; rfl
      have hDβ : (((D : ℚ) * β : ℚ) : ℝ) = (D : ℝ) * (β : ℝ) := by push_cast; rfl
      have hsum_terms :
          |(((D : ℚ) * α : ℚ) : ℝ) * phi ^ (-(t : ℤ)) / Real.sqrt 5 +
           (((D : ℚ) * β : ℚ) : ℝ) * phi ^ ((t : ℤ) - (2 * (i : ℤ))) / Real.sqrt 5| < 1 / 2 := by
        have h1 : |(((D : ℚ) * α : ℚ) : ℝ) * phi ^ (-(t : ℤ)) / Real.sqrt 5| ≤
            (D : ℝ) * |(α : ℝ)| / Real.sqrt 5 * phi ^ (-(T₀ : ℤ)) := by
          rw [hDα, abs_div, abs_mul, abs_mul, abs_of_pos hD_pos, abs_of_pos sqrt5_pos,
            abs_of_pos (zpow_pos phi_pos _)]
          have hcoef : 0 ≤ (D : ℝ) * |(α : ℝ)| / Real.sqrt 5 := by positivity
          calc
            (D : ℝ) * |(α : ℝ)| * phi ^ (-(t : ℤ)) / Real.sqrt 5
                = (D : ℝ) * |(α : ℝ)| / Real.sqrt 5 * phi ^ (-(t : ℤ)) := by ring
            _ ≤ (D : ℝ) * |(α : ℝ)| / Real.sqrt 5 * phi ^ (-(T₀ : ℤ)) :=
                mul_le_mul_of_nonneg_left hphit hcoef
        have h2 : |(((D : ℚ) * β : ℚ) : ℝ) * phi ^ ((t : ℤ) - (2 * (i : ℤ))) / Real.sqrt 5| ≤
            (D : ℝ) * |(β : ℝ)| / Real.sqrt 5 * phi ^ (-(T₀ : ℤ)) := by
          rw [hDβ, abs_div, abs_mul, abs_mul, abs_of_pos hD_pos, abs_of_pos sqrt5_pos,
            abs_of_pos (zpow_pos phi_pos _)]
          have hcoef : 0 ≤ (D : ℝ) * |(β : ℝ)| / Real.sqrt 5 := by positivity
          calc
            (D : ℝ) * |(β : ℝ)| * phi ^ ((t : ℤ) - (2 * (i : ℤ))) / Real.sqrt 5
                = (D : ℝ) * |(β : ℝ)| / Real.sqrt 5 * phi ^ ((t : ℤ) - (2 * (i : ℤ))) := by ring
            _ ≤ (D : ℝ) * |(β : ℝ)| / Real.sqrt 5 * phi ^ (-(T₀ : ℤ)) :=
                mul_le_mul_of_nonneg_left hphi2it hcoef
        have htri := abs_add_le
          ((((D : ℚ) * α : ℚ) : ℝ) * phi ^ (-(t : ℤ)) / Real.sqrt 5)
          ((((D : ℚ) * β : ℚ) : ℝ) * phi ^ ((t : ℤ) - (2 * (i : ℤ))) / Real.sqrt 5)
        have hcomb :
            (D : ℝ) * |(α : ℝ)| / Real.sqrt 5 * phi ^ (-(T₀ : ℤ)) +
              (D : ℝ) * |(β : ℝ)| / Real.sqrt 5 * phi ^ (-(T₀ : ℤ)) =
              (D : ℝ) * (|(α : ℝ)| + |(β : ℝ)|) / Real.sqrt 5 * phi ^ (-(T₀ : ℤ)) := by ring
        linarith [hT₀_bound]
      have hM3 : M₃ < phi ^ (2 * i) :=
        lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hphi_2i
      have herr_half : (D : ℝ) * K / Real.sqrt 5 * phi ^ (-(2 * (i : ℤ))) < 1 / 2 := by
        rw [show (-(2 * (i : ℤ))) = -((2 * i : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast,
          ← div_eq_mul_inv, div_lt_iff₀ hphi_2i_pos]
        dsimp [M₃] at hM3
        have h2 : 2 * ((D : ℝ) * K / Real.sqrt 5) = 2 * (D : ℝ) * K / Real.sqrt 5 := by ring
        linarith
      have hN_lt_one : |(N : ℝ)| < 1 := by
        have htri := abs_add_le
          ((N : ℝ) - ((((D : ℚ) * α : ℚ) : ℝ) * phi ^ (-(t : ℤ)) / Real.sqrt 5 +
            (((D : ℚ) * β : ℚ) : ℝ) * phi ^ ((t : ℤ) - (2 * (i : ℤ))) / Real.sqrt 5))
          ((((D : ℚ) * α : ℚ) : ℝ) * phi ^ (-(t : ℤ)) / Real.sqrt 5 +
            (((D : ℚ) * β : ℚ) : ℝ) * phi ^ ((t : ℤ) - (2 * (i : ℤ))) / Real.sqrt 5)
        have hcancel : (N : ℝ) -
            ((((D : ℚ) * α : ℚ) : ℝ) * phi ^ (-(t : ℤ)) / Real.sqrt 5 +
              (((D : ℚ) * β : ℚ) : ℝ) * phi ^ ((t : ℤ) - (2 * (i : ℤ))) / Real.sqrt 5) +
            ((((D : ℚ) * α : ℚ) : ℝ) * phi ^ (-(t : ℤ)) / Real.sqrt 5 +
              (((D : ℚ) * β : ℚ) : ℝ) * phi ^ ((t : ℤ) - (2 * (i : ℤ))) / Real.sqrt 5) =
            (N : ℝ) := by ring
        rw [hcancel] at htri
        linarith
      have hN_zero : N = 0 := by
        by_contra hNz
        have h1 : (1 : ℤ) ≤ |N| := Int.one_le_abs hNz
        have h1R : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast h1
        linarith
      have hkB : (k : ℝ) - approxB r pi i h = 0 := by
        rw [hN_zero, Int.cast_zero] at hN
        exact (mul_eq_zero.mp hN).resolve_left hD_pos.ne'
      rw [hkB, mul_zero, zero_sub, abs_neg] at hmain
      let w : ℤ := (t : ℤ) - (i : ℤ)
      have hmul_phi :
          |(α : ℝ) * phi ^ (-w) + (β : ℝ) * phi ^ w| ≤ K * phi ^ (-(i : ℤ)) := by
        have h1 : |phi ^ (i : ℤ) *
            ((α : ℝ) * phi ^ (-(t : ℤ)) + (β : ℝ) * phi ^ ((t : ℤ) - (2 * (i : ℤ))))| ≤
            phi ^ (i : ℤ) * (K * phi ^ (-(2 * (i : ℤ)))) := by
          rw [abs_mul, abs_of_pos (zpow_pos phi_pos (i : ℤ))]
          exact mul_le_mul_of_nonneg_left hmain (zpow_pos phi_pos (i : ℤ)).le
        have hLHS : phi ^ (i : ℤ) *
            ((α : ℝ) * phi ^ (-(t : ℤ)) + (β : ℝ) * phi ^ ((t : ℤ) - (2 * (i : ℤ)))) =
            (α : ℝ) * phi ^ (-w) + (β : ℝ) * phi ^ w := by
          have he1 : (i : ℤ) + -(t : ℤ) = -w := by dsimp [w]; omega
          have he2 : (i : ℤ) + ((t : ℤ) - (2 * (i : ℤ))) = w := by dsimp [w]; omega
          calc
            phi ^ (i : ℤ) *
                ((α : ℝ) * phi ^ (-(t : ℤ)) + (β : ℝ) * phi ^ ((t : ℤ) - (2 * (i : ℤ))))
                = (α : ℝ) * (phi ^ (i : ℤ) * phi ^ (-(t : ℤ))) +
                  (β : ℝ) * (phi ^ (i : ℤ) * phi ^ ((t : ℤ) - (2 * (i : ℤ)))) := by ring
            _ = (α : ℝ) * phi ^ ((i : ℤ) + -(t : ℤ)) +
                (β : ℝ) * phi ^ ((i : ℤ) + ((t : ℤ) - (2 * (i : ℤ)))) := by
                rw [← zpow_add₀ phi_ne_zero, ← zpow_add₀ phi_ne_zero]
            _ = (α : ℝ) * phi ^ (-w) + (β : ℝ) * phi ^ w := by rw [he1, he2]
        have hRHS : phi ^ (i : ℤ) * (K * phi ^ (-(2 * (i : ℤ)))) = K * phi ^ (-(i : ℤ)) := by
          have he3 : (i : ℤ) + -(2 * (i : ℤ)) = -(i : ℤ) := by omega
          calc
            phi ^ (i : ℤ) * (K * phi ^ (-(2 * (i : ℤ))))
                = K * (phi ^ (i : ℤ) * phi ^ (-(2 * (i : ℤ)))) := by ring
            _ = K * phi ^ ((i : ℤ) + -(2 * (i : ℤ))) := by rw [← zpow_add₀ phi_ne_zero]
            _ = K * phi ^ (-(i : ℤ)) := by rw [he3]
        rw [hLHS, hRHS] at h1
        exact h1
      have hM4 : M₄ < phi ^ i :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hphi_i
      have hlt_γ : K * phi ^ (-(i : ℤ)) < γ := by
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_lt_iff₀ hphi_i_pos]
        dsimp [M₄] at hM4
        have := (div_lt_iff₀ hγ_pos).mp hM4
        linarith
      linarith [hγ w]

end LargeRatio

/-- Main theorem: for every fixed positive shift `C ≥ 1` and index ratio bound `R ≥ 1`, there are
only finitely many non-Fibonacci `k` satisfying `k^2 + C = F_i * F_j` with `1 ≤ i ≤ j ≤ R * i`
and `i ≡ j (mod 2)`. -/
theorem finite_non_fib_equal_parity_bounded_ratio (C R : ℕ) (hC : 1 ≤ C) (hR : 1 ≤ R) :
    {k : ℕ | (∀ m : ℕ, k ≠ Nat.fib m) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ j ≤ R * i ∧ i % 2 = j % 2 ∧
        k ^ 2 + C = Nat.fib i * Nat.fib j}.Finite := by
  let S_small : Set ℕ :=
    {k : ℕ | (∀ m : ℕ, k ≠ Nat.fib m) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ j ≤ 3 * i ∧ i % 2 = j % 2 ∧
        k ^ 2 + C = Nat.fib i * Nat.fib j}
  let S_slice (r pi pt : ℕ) : Set ℕ :=
    {k : ℕ | ∃ i j h t : ℕ,
      1 ≤ i ∧ i ≤ j ∧ 3 * i < j ∧ j ≤ R * i ∧ i % 2 = j % 2 ∧ i % 2 = pi ∧
      2 * h = i + j ∧ h = 2 * r * i + t ∧ t < 2 * i ∧ t % 2 = pt ∧
      k ^ 2 + C = Nat.fib i * Nat.fib j}
  have hsmall_fin : S_small.Finite := by
    refine (Set.finite_Iic ((C + 1) ^ 2 + (C + 1) + C)).subset ?_
    rintro k ⟨hk, i, j, _, hij, hsmall, hpar, heq⟩
    exact equal_parity_small_ratio_bound C k i j hk hij hsmall hpar heq
  have hslice_fin : ∀ r ∈ (Finset.Icc 1 R : Set ℕ),
      ∀ pi ∈ ({0, 1} : Set ℕ), ∀ pt ∈ ({0, 1} : Set ℕ), (S_slice r pi pt).Finite := by
    intro r hr pi _ pt _
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    obtain ⟨I₀, hI₀⟩ := exists_bound_i_fixed_slice C r pi pt hr1
    refine (Set.finite_Iic (Nat.fib I₀ * Nat.fib (R * I₀))).subset ?_
    rintro k ⟨i, j, h, t, hi, _, hgt, hjR, hpar, hpi, h2h, hh, ht, hpt, heq⟩
    have hi_le : i ≤ I₀ := hI₀ k i j h t hi hgt hpar hpi h2h hh ht hpt heq
    have hj_le : j ≤ R * I₀ := le_trans hjR (Nat.mul_le_mul_left R hi_le)
    have hfib_le : Nat.fib i * Nat.fib j ≤ Nat.fib I₀ * Nat.fib (R * I₀) :=
      Nat.mul_le_mul (Nat.fib_mono hi_le) (Nat.fib_mono hj_le)
    have hk_le_sq : k ≤ k ^ 2 := by nlinarith
    have hk2_le : k ^ 2 ≤ Nat.fib i * Nat.fib j := by omega
    exact le_trans hk_le_sq (le_trans hk2_le hfib_le)
  let S_large : Set ℕ :=
    ⋃ r ∈ (Finset.Icc 1 R : Set ℕ),
      ⋃ pi ∈ ({0, 1} : Set ℕ),
        ⋃ pt ∈ ({0, 1} : Set ℕ), S_slice r pi pt
  have hlarge_fin : S_large.Finite := by
    refine (Finset.finite_toSet (Finset.Icc 1 R)).biUnion fun r hr => ?_
    refine (Set.toFinite ({0, 1} : Set ℕ)).biUnion fun pi hpi => ?_
    refine (Set.toFinite ({0, 1} : Set ℕ)).biUnion fun pt hpt => ?_
    exact hslice_fin r hr pi hpi pt hpt
  refine (hsmall_fin.union hlarge_fin).subset ?_
  rintro k ⟨hk, i, j, hi, hij, hjR, hpar, heq⟩
  by_cases hle : j ≤ 3 * i
  · exact Or.inl ⟨hk, i, j, hi, hij, hle, hpar, heq⟩
  · right
    have hgt : 3 * i < j := Nat.lt_of_not_ge hle
    let h : ℕ := (i + j) / 2
    let r : ℕ := h / (2 * i)
    let t : ℕ := h % (2 * i)
    let pi : ℕ := i % 2
    let pt : ℕ := t % 2
    have h2h : 2 * h = i + j := by dsimp [h]; omega
    have h2i_pos : 0 < 2 * i := by omega
    have h2i_lt_h : 2 * i < h := by omega
    have hr1 : 1 ≤ r := by
      dsimp [r]
      exact (Nat.le_div_iff_mul_le h2i_pos).mpr (by omega)
    have hrR : r ≤ R := by
      have hmul_le : 2 * i * r ≤ h := by
        dsimp [r]
        exact Nat.mul_div_le h (2 * i)
      have hh_le : h ≤ R * i := by
        have hRi : i ≤ R * i := Nat.le_mul_of_pos_left i hR
        omega
      have : r * i ≤ R * i := by nlinarith
      exact Nat.le_of_mul_le_mul_right this (by omega)
    have hh_eq : h = 2 * r * i + t := by
      have hdm := Nat.div_add_mod h (2 * i)
      dsimp [r, t]
      linarith
    have ht_lt : t < 2 * i := Nat.mod_lt h h2i_pos
    have hpi_mem : pi ∈ ({0, 1} : Set ℕ) := by dsimp [pi]; simp; omega
    have hpt_mem : pt ∈ ({0, 1} : Set ℕ) := by dsimp [pt]; simp; omega
    refine Set.mem_iUnion₂.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr1, hrR⟩, ?_⟩
    refine Set.mem_iUnion₂.mpr ⟨pi, hpi_mem, ?_⟩
    refine Set.mem_iUnion₂.mpr ⟨pt, hpt_mem, ?_⟩
    exact ⟨i, j, h, t, hi, hij, hgt, hjR, hpar, rfl, h2h, hh_eq, ht_lt, rfl, heq⟩

/-- Additive-slack variant of `finite_non_fib_equal_parity_bounded_ratio`: allows `j ≤ R * i + J₀`,
immediate since `R * i + J₀ ≤ max 1 (R + J₀) * i` for `1 ≤ i`. -/
theorem finite_non_fib_equal_parity_bounded_ratio_slack
    (C R J₀ : ℕ) (hC : 1 ≤ C) :
    {k : ℕ | (∀ m : ℕ, k ≠ Nat.fib m) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ j ≤ R * i + J₀ ∧ i % 2 = j % 2 ∧
        k ^ 2 + C = Nat.fib i * Nat.fib j}.Finite := by
  refine (finite_non_fib_equal_parity_bounded_ratio C (max 1 (R + J₀)) hC (le_max_left 1 _)).subset ?_
  rintro k ⟨hk, i, j, hi, hij, hj, hpar, heq⟩
  refine ⟨hk, i, j, hi, hij, ?_, hpar, heq⟩
  have h1 : R * i + J₀ ≤ (R + J₀) * i := by nlinarith
  have h2 : (R + J₀) * i ≤ max 1 (R + J₀) * i := Nat.mul_le_mul_right i (le_max_right _ _)
  exact le_trans hj (le_trans h1 h2)

/-- Large-`i` variant of `finite_non_fib_equal_parity_bounded_ratio_slack`: restricts to `I₀ ≤ i`
(note `1 ≤ i` holds automatically from `1 ≤ C` and `k ^ 2 + C = F_i * F_j`). -/
theorem finite_non_fib_equal_parity_bounded_ratio_large_i
    (C R J₀ I₀ : ℕ) (hC : 1 ≤ C) :
    {k : ℕ | (∀ m : ℕ, k ≠ Nat.fib m) ∧
      ∃ i j : ℕ, I₀ ≤ i ∧ i ≤ j ∧ j ≤ R * i + J₀ ∧ i % 2 = j % 2 ∧
        k ^ 2 + C = Nat.fib i * Nat.fib j}.Finite := by
  refine (finite_non_fib_equal_parity_bounded_ratio_slack C R J₀ hC).subset ?_
  rintro k ⟨hk, i, j, _, hij, hj, hpar, heq⟩
  have hfi_pos : 0 < Nat.fib i :=
    Nat.pos_of_mul_pos_right (by omega : 0 < Nat.fib i * Nat.fib j)
  have hi : 1 ≤ i := Nat.fib_pos.mp hfi_pos
  exact ⟨hk, i, j, hi, hij, hj, hpar, heq⟩

/-- Remaining bounded-ratio opposite-parity finiteness hypothesis. -/
def OppositeParityBoundedRatio : Prop :=
  ∀ C R : ℕ, 1 ≤ C → 1 ≤ R →
    {k : ℕ | (∀ m : ℕ, k ≠ Nat.fib m) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ j ≤ R * i ∧ i % 2 ≠ j % 2 ∧
        k ^ 2 + C = Nat.fib i * Nat.fib j}.Finite

/-- Remaining index-ratio bound hypothesis. -/
def RatioBound : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ R : ℕ, 1 ≤ R ∧
    ∀ k : ℕ, (∀ m : ℕ, k ≠ Nat.fib m) →
      ∀ i j : ℕ, 1 ≤ i → i ≤ j → k ^ 2 + C = Nat.fib i * Nat.fib j →
        j ≤ R * i

/-- Modular bridge to `TwoBand.A245046.solutions`. -/
theorem oeis_a245046_of_ratio_and_opposite
    (hRatio : RatioBound) (hOpp : OppositeParityBoundedRatio) :
    ∀ n : ℕ, 1 ≤ n → (solutions n).Finite := by
  intro n hn
  let C : ℕ := (Nat.fib n) ^ 2
  have hfn_pos : 1 ≤ Nat.fib n := Nat.fib_pos.mpr hn
  have hC : 1 ≤ C := by dsimp [C]; nlinarith
  obtain ⟨R, hR, hR_bound⟩ := hRatio C hC
  have heq_fin := finite_non_fib_equal_parity_bounded_ratio C R hC hR
  have hopp_fin := hOpp C R hC hR
  refine (heq_fin.union hopp_fin).subset ?_
  rintro k ⟨hk, i, j, hi_pos, hij, heq⟩
  have hjR : j ≤ R * i := hR_bound k hk i j hi_pos hij heq
  by_cases hpar : i % 2 = j % 2
  · exact Or.inl ⟨hk, i, j, hi_pos, hij, hjR, hpar, heq⟩
  · exact Or.inr ⟨hk, i, j, hi_pos, hij, hjR, hpar, heq⟩

end TwoBand.A245046
