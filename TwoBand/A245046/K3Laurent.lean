import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# A245046 · Laurent Polynomial Exclusion, Hermite–Minkowski on `ℙ¹_k`, and Abhyankar's Lemma

Purely algebraic core of Module 3 (`K3CurveExclusion`) for the K3 surface
`S°_{c₀, s} : 5 k^2 - u + u⁻¹ + s (v - v⁻¹) + 5 c₀ = 0` (`c₀ ≥ 1`, `s ∈ {1, -1}`).
-/

noncomputable section

namespace TwoBand.A245046.K3Laurent

open Polynomial

/-! ### Part 1: Laurent Polynomial & `ℚ(√5)` Point Exclusion -/

/-- `5` is not a square in `ℚ`. -/
private lemma rat_sq_ne_five (r : ℚ) : r ^ 2 ≠ 5 := by
  intro hr2
  have hnum : r.num ^ 2 = 5 * (r.den : ℤ) ^ 2 := by
    have hq := congrArg (fun x : ℚ => x * (r.den : ℚ) ^ 2) hr2
    have hmul : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
    have hsq : r ^ 2 * (r.den : ℚ) ^ 2 = (r.num : ℚ) ^ 2 := by
      calc r ^ 2 * (r.den : ℚ) ^ 2 = (r * (r.den : ℚ)) ^ 2 := by ring
        _ = (r.num : ℚ) ^ 2 := by rw [hmul]
    rw [hsq] at hq
    exact_mod_cast hq
  have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have h5_dvd_num : (5 : ℤ) ∣ r.num := hp5.dvd_of_dvd_pow ⟨(r.den : ℤ) ^ 2, hnum⟩
  obtain ⟨k, hk⟩ := h5_dvd_num
  have hden2 : (r.den : ℤ) ^ 2 = 5 * k ^ 2 := by rw [hk] at hnum; linarith
  have h5_dvd_den : (5 : ℤ) ∣ (r.den : ℤ) := hp5.dvd_of_dvd_pow ⟨k ^ 2, hden2⟩
  obtain ⟨a, b, hab⟩ := Int.isCoprime_iff_nat_coprime.mpr (show r.num.natAbs.Coprime (r.den : ℤ).natAbs by simpa using r.reduced)
  have h5_dvd_1 : (5 : ℤ) ∣ 1 := by
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right ⟨k, hk⟩ a) (dvd_mul_of_dvd_right h5_dvd_den b)
  omega

/-- No element of `ℚ(√5) ⊂ ℝ` has square `25 * c₀^2 + 16` for any integer `c₀ ≥ 1`. -/
theorem no_sqrt_25C2_add_16_in_Qsqrt5 {c₀ : ℕ} (hc₀ : 1 ≤ c₀) (p q : ℚ) :
    ((p : ℝ) + (q : ℝ) * Real.sqrt 5) ^ 2 ≠ 25 * (c₀ : ℝ) ^ 2 + 16 := by
  intro h
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hexp : ((p : ℝ) ^ 2 + 5 * (q : ℝ) ^ 2 - (25 * (c₀ : ℝ) ^ 2 + 16)) +
      (2 * (p : ℝ) * (q : ℝ)) * Real.sqrt 5 = 0 := by
    nlinarith [h, h5_sq]
  have hpq : p = 0 ∨ q = 0 := by
    by_contra hne
    push Not at hne
    have h2pq : (2 * (p : ℝ) * (q : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Rat.cast_ne_zero.mpr hne.1))
        (Rat.cast_ne_zero.mpr hne.2)
    have hr : Real.sqrt 5 =
        -((p : ℝ) ^ 2 + 5 * (q : ℝ) ^ 2 - (25 * (c₀ : ℝ) ^ 2 + 16)) / (2 * (p : ℝ) * (q : ℝ)) := by
      rw [eq_div_iff h2pq]; linarith
    let r : ℚ := -(p ^ 2 + 5 * q ^ 2 - (25 * (c₀ : ℚ) ^ 2 + 16)) / (2 * p * q)
    have hsqrt_rat : Real.sqrt 5 = (r : ℝ) := by
      rw [hr]; simp only [r]; push_cast; ring
    have hr2 : r ^ 2 = 5 := by
      have : ((r ^ 2 : ℚ) : ℝ) = ((5 : ℚ) : ℝ) := by
        push_cast; rw [← hsqrt_rat, h5_sq]
      exact_mod_cast this
    exact rat_sq_ne_five r hr2
  rcases hpq with rfl | rfl
  · -- `p = 0`: `5 * q^2 = 25 * c₀^2 + 16` impossible mod 5
    have hq2_R : 5 * (q : ℝ) ^ 2 = 25 * (c₀ : ℝ) ^ 2 + 16 := by
      simp only [Rat.cast_zero, zero_add] at h
      have : ((q : ℝ) * Real.sqrt 5) ^ 2 = 5 * (q : ℝ) ^ 2 := by
        rw [mul_pow, h5_sq]; ring
      linarith
    have hq2 : 5 * q ^ 2 = 25 * (c₀ : ℚ) ^ 2 + 16 := by
      have : ((5 * q ^ 2 : ℚ) : ℝ) = ((25 * (c₀ : ℚ) ^ 2 + 16 : ℚ) : ℝ) := by
        push_cast; exact hq2_R
      exact_mod_cast this
    have hnum : 5 * q.num ^ 2 = (25 * (c₀ : ℤ) ^ 2 + 16) * (q.den : ℤ) ^ 2 := by
      have h1 := congrArg (fun x : ℚ => x * (q.den : ℚ) ^ 2) hq2
      have hmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
      have hsq : 5 * q ^ 2 * (q.den : ℚ) ^ 2 = 5 * (q.num : ℚ) ^ 2 := by
        calc 5 * q ^ 2 * (q.den : ℚ) ^ 2 = 5 * (q * (q.den : ℚ)) ^ 2 := by ring
          _ = 5 * (q.num : ℚ) ^ 2 := by rw [hmul]
      rw [hsq] at h1
      exact_mod_cast h1
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have h5_not_dvd : ¬ (5 : ℤ) ∣ (25 * (c₀ : ℤ) ^ 2 + 16) := by omega
    have h5_dvd_den : (5 : ℤ) ∣ (q.den : ℤ) :=
      hp5.dvd_of_dvd_pow ((hp5.dvd_or_dvd ⟨q.num ^ 2, hnum.symm⟩).resolve_left h5_not_dvd)
    obtain ⟨d, hd⟩ := h5_dvd_den
    have h5_dvd_num : (5 : ℤ) ∣ q.num := by
      have hqnum2 : q.num ^ 2 = 5 * ((25 * (c₀ : ℤ) ^ 2 + 16) * d ^ 2) := by
        rw [hd] at hnum; linarith
      exact hp5.dvd_of_dvd_pow ⟨_, hqnum2⟩
    obtain ⟨a, b, hab⟩ := Int.isCoprime_iff_nat_coprime.mpr (show q.num.natAbs.Coprime (q.den : ℤ).natAbs by simpa using q.reduced)
    have h5_dvd_1 : (5 : ℤ) ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right h5_dvd_num a) (dvd_mul_of_dvd_right ⟨d, hd⟩ b)
    omega
  · -- `q = 0`: `p^2 = 25 * c₀^2 + 16` impossible since `(5 c₀)^2 < 25 c₀^2 + 16 < (5 c₀ + 1)^2`
    have hp2_R : (p : ℝ) ^ 2 = 25 * (c₀ : ℝ) ^ 2 + 16 := by
      simpa only [Rat.cast_zero, zero_mul, add_zero] using h
    have hp2 : p ^ 2 = 25 * (c₀ : ℚ) ^ 2 + 16 := by
      have : ((p ^ 2 : ℚ) : ℝ) = ((25 * (c₀ : ℚ) ^ 2 + 16 : ℚ) : ℝ) := by
        push_cast; exact hp2_R
      exact_mod_cast this
    have hnum : p.num ^ 2 = (25 * (c₀ : ℤ) ^ 2 + 16) * (p.den : ℤ) ^ 2 := by
      have h1 := congrArg (fun x : ℚ => x * (p.den : ℚ) ^ 2) hp2
      have hmul : p * (p.den : ℚ) = (p.num : ℚ) := Rat.mul_den_eq_num p
      have hsq : p ^ 2 * (p.den : ℚ) ^ 2 = (p.num : ℚ) ^ 2 := by
        calc p ^ 2 * (p.den : ℚ) ^ 2 = (p * (p.den : ℚ)) ^ 2 := by ring
          _ = (p.num : ℚ) ^ 2 := by rw [hmul]
      rw [hsq] at h1
      exact_mod_cast h1
    have hnum_nat : p.num.natAbs ^ 2 = (25 * c₀ ^ 2 + 16) * p.den ^ 2 := by
      zify; rw [sq_abs]; exact hnum
    have hden_eq_one : p.den = 1 := by
      have hdvd : p.den ∣ p.num.natAbs ^ 2 := ⟨(25 * c₀ ^ 2 + 16) * p.den, by linarith⟩
      have hcop : Nat.Coprime p.den (p.num.natAbs ^ 2) := (p.reduced.symm).pow_right 2
      exact Nat.eq_one_of_dvd_one ((hcop.dvd_of_dvd_mul_left (by simpa using hdvd)))
    have hint : p.num.natAbs ^ 2 = 25 * c₀ ^ 2 + 16 := by
      rw [hnum_nat, hden_eq_one]; norm_num
    set m : ℕ := p.num.natAbs
    by_cases hc1 : c₀ = 1
    · subst hc1
      have : m ≤ 6 ∨ 7 ≤ m := by omega
      rcases this with hm | hm
      · interval_cases m <;> omega
      · nlinarith
    · have hc2 : 2 ≤ c₀ := by omega
      have hlo : 5 * c₀ < m := by nlinarith
      have hhi : m < 5 * c₀ + 1 := by nlinarith
      omega

/-- Corollary: no nonzero `γ = p + q √5 ∈ ℚ(√5) ⊂ ℝ` satisfies `4 (γ + γ⁻¹) = ±(25 c₀^2 + 8)`. -/
theorem no_bad_gamma_in_Qsqrt5 {c₀ : ℕ} (hc₀ : 1 ≤ c₀) {p q : ℚ}
    (hγ : (p : ℝ) + (q : ℝ) * Real.sqrt 5 ≠ 0) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    4 * (((p : ℝ) + (q : ℝ) * Real.sqrt 5) + ((p : ℝ) + (q : ℝ) * Real.sqrt 5)⁻¹) ≠
      (ε : ℝ) * (25 * (c₀ : ℝ) ^ 2 + 8) := by
  intro heq
  set γ : ℝ := (p : ℝ) + (q : ℝ) * Real.sqrt 5
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnorm_ne : (p : ℝ) ^ 2 - 5 * (q : ℝ) ^ 2 ≠ 0 := by
    intro h0
    have hprod : ((p : ℝ) + (q : ℝ) * Real.sqrt 5) * ((p : ℝ) - (q : ℝ) * Real.sqrt 5) = 0 := by
      nlinarith [h0, h5_sq]
    have hsub : (p : ℝ) - (q : ℝ) * Real.sqrt 5 = 0 := (mul_eq_zero.mp hprod).resolve_left hγ
    by_cases hq : q = 0
    · subst hq; simp [γ] at hγ hsub; exact hγ hsub
    · have hqr : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
      have hsqrt : Real.sqrt 5 = ((p / q : ℚ) : ℝ) := by
        rw [Rat.cast_div, eq_div_iff hqr]; linarith
      have hr2 : (p / q) ^ 2 = 5 := by
        have : (((p / q) ^ 2 : ℚ) : ℝ) = ((5 : ℚ) : ℝ) := by
          rw [Rat.cast_pow, ← hsqrt, h5_sq]; norm_num
        exact_mod_cast this
      exact rat_sq_ne_five (p / q) hr2
  let d : ℚ := p ^ 2 - 5 * q ^ 2
  have hd_ne : (d : ℝ) ≠ 0 := by simpa [d] using hnorm_ne
  have hγinv : γ⁻¹ = ((p / d : ℚ) : ℝ) + ((-q / d : ℚ) : ℝ) * Real.sqrt 5 := by
    apply inv_eq_of_mul_eq_one_right
    push_cast [d]; field_simp [hd_ne]; nlinarith [h5_sq]
  have hε2 : (ε : ℝ) ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hsq : (4 * (γ - γ⁻¹)) ^ 2 = 25 * (c₀ : ℝ) ^ 2 * (25 * (c₀ : ℝ) ^ 2 + 16) := by
    have h1 : (4 * (γ + γ⁻¹)) ^ 2 = (25 * (c₀ : ℝ) ^ 2 + 8) ^ 2 := by
      rw [heq, mul_pow, hε2, one_mul]
    have h2 : (γ - γ⁻¹) ^ 2 = (γ + γ⁻¹) ^ 2 - 4 := by
      have : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ
      linear_combination -4 * this
    nlinarith [h1, h2]
  let p' : ℚ := 4 * (p - p / d) / (5 * (c₀ : ℚ))
  let q' : ℚ := 4 * (q + q / d) / (5 * (c₀ : ℚ))
  have h5c_ne : (5 * (c₀ : ℝ)) ≠ 0 := by positivity
  have hval : ((p' : ℝ) + (q' : ℝ) * Real.sqrt 5) = 4 * (γ - γ⁻¹) / (5 * (c₀ : ℝ)) := by
    rw [hγinv]; simp only [p', q', γ]; push_cast; field_simp [h5c_ne]; ring
  apply no_sqrt_25C2_add_16_in_Qsqrt5 hc₀ p' q'
  rw [hval, div_pow]
  have h5c2 : (5 * (c₀ : ℝ)) ^ 2 = 25 * (c₀ : ℝ) ^ 2 := by ring
  rw [h5c2, hsq, mul_div_cancel_left₀ _ (by positivity)]

/-- If `H ∈ ℂ[X]` is monic and `H ^ 2` has real coefficients, then `H` has real coefficients. -/
private lemma monic_sq_real_imp_real {H : Polynomial ℂ} (hmon : H.Monic)
    (hsq : H.map (starRingEnd ℂ) ^ 2 = H ^ 2) : H.map (starRingEnd ℂ) = H := by
  have hfac : (H.map (starRingEnd ℂ) - H) * (H.map (starRingEnd ℂ) + H) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have hmon' : (H.map (starRingEnd ℂ)).Monic := hmon.map (starRingEnd ℂ)
    have hdeg : (H.map (starRingEnd ℂ)).natDegree = H.natDegree :=
      hmon.natDegree_map (starRingEnd ℂ)
    have hc := congrArg (fun p : Polynomial ℂ => p.coeff H.natDegree) h2
    simp only [coeff_add, coeff_zero] at hc
    rw [← hdeg, hmon'.coeff_natDegree, hdeg, hmon.coeff_natDegree] at hc
    norm_num at hc

/-- Factor out the largest power of `X` from a nonzero polynomial over a field. -/
private lemma exists_X_pow_mul_eval_zero_ne_aux {F : Type*} [Field F] :
    ∀ (d : ℕ) (Q : Polynomial F), Q ≠ 0 → Q.natDegree ≤ d →
      ∃ (m : ℕ) (Q₀ : Polynomial F), Q = X ^ m * Q₀ ∧ Q₀.eval 0 ≠ 0
  | 0, Q, hQ, hd => by
    refine ⟨0, Q, by simp, ?_⟩
    rw [eq_C_of_natDegree_le_zero hd, eval_C]
    intro h0
    exact hQ (by rw [eq_C_of_natDegree_le_zero hd, h0, C_0])
  | d + 1, Q, hQ, hd => by
    by_cases h0 : Q.eval 0 = 0
    · obtain ⟨Q₁, hQ₁⟩ : X ∣ Q := X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])
      have hQ₁_ne : Q₁ ≠ 0 := by rintro rfl; simp at hQ₁; exact hQ hQ₁
      have hdeg : Q₁.natDegree ≤ d := by
        have := natDegree_X_mul hQ₁_ne
        rw [← hQ₁] at this; omega
      obtain ⟨m, Q₀, hm, hne⟩ := exists_X_pow_mul_eval_zero_ne_aux d Q₁ hQ₁_ne hdeg
      refine ⟨m + 1, Q₀, ?_, hne⟩
      rw [hQ₁, hm, pow_succ']; ring
    · exact ⟨0, Q, by simp, h0⟩

private lemma exists_X_pow_mul_eval_zero_ne {F : Type*} [Field F] {Q : Polynomial F} (hQ : Q ≠ 0) :
    ∃ (m : ℕ) (Q₀ : Polynomial F), Q = X ^ m * Q₀ ∧ Q₀.eval 0 ≠ 0 :=
  exists_X_pow_mul_eval_zero_ne_aux Q.natDegree Q hQ le_rfl

set_option maxHeartbeats 600000 in
/-- **Laurent Polynomial Exclusion Theorem:**
Given `c₀ ≥ 1`, `s ∈ {1, -1}`, real `(k₀, u₀, v₀)` with `u₀ ≠ 0, v₀ ≠ 0` on the K3 surface
`5 k₀^2 - u₀ + u₀⁻¹ + s (v₀ - v₀⁻¹) + 5 c₀ = 0` whose ratio `u₀ / v₀` and product `u₀ * v₀`
do not satisfy `4 (γ + γ⁻¹) = ±(25 c₀^2 + 8)`, there is NO Laurent parametrization
`u(T) = u₀ T^a`, `v(T) = v₀ T^b`, `k(T) = Q(T) / T^r` (`a ≥ 1`, `Q ∈ ℂ[T]`) satisfying
`5 k(T)^2 = u(T) - u(T)⁻¹ - s (v(T) - v(T)⁻¹) - 5 c₀`. -/
theorem no_laurent_parametrization {c₀ : ℕ} (hc₀ : 1 ≤ c₀) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {k₀ u₀ v₀ : ℝ} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0)
    (hpt : 5 * k₀ ^ 2 - u₀ + u₀⁻¹ + (s : ℝ) * (v₀ - v₀⁻¹) + 5 * (c₀ : ℝ) = 0)
    (huv_div : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
      4 * (u₀ / v₀ + v₀ / u₀) ≠ (ε : ℝ) * (25 * (c₀ : ℝ) ^ 2 + 8))
    (huv_mul : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
      4 * (u₀ * v₀ + (u₀ * v₀)⁻¹) ≠ (ε : ℝ) * (25 * (c₀ : ℝ) ^ 2 + 8))
    {a : ℕ} (ha : 1 ≤ a) (b : ℤ) (r : ℕ) (Q : Polynomial ℂ)
    (heq : let N := max a b.natAbs
      let P : Polynomial ℝ :=
        C u₀ * X ^ (N + a) - C u₀⁻¹ * X ^ (N - a) -
        C (s : ℝ) * (C v₀ * X ^ ((N : ℤ) + b).toNat - C v₀⁻¹ * X ^ ((N : ℤ) - b).toNat) -
        C (5 * (c₀ : ℝ)) * X ^ N
      5 * Q ^ 2 * X ^ N = X ^ (2 * r) * P.map (algebraMap ℝ ℂ)) : False := by
  dsimp only at heq
  set N : ℕ := max a b.natAbs
  set e1 : ℕ := ((N : ℤ) + b).toNat
  set e2 : ℕ := ((N : ℤ) - b).toNat
  set P : Polynomial ℝ :=
    C u₀ * X ^ (N + a) - C u₀⁻¹ * X ^ (N - a) -
    C (s : ℝ) * (C v₀ * X ^ e1 - C v₀⁻¹ * X ^ e2) -
    C (5 * (c₀ : ℝ)) * X ^ N
  have hs2 : (s : ℝ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hN_ge_a : a ≤ N := le_max_left a b.natAbs
  have hN_ge_b : b.natAbs ≤ N := le_max_right a b.natAbs
  have hN_pos : 1 ≤ N := le_trans ha hN_ge_a
  have hcoeff_P : ∀ k : ℕ, P.coeff k =
      (if k = N + a then u₀ else 0) -
      (if k = N - a then u₀⁻¹ else 0) -
      (s : ℝ) * ((if k = e1 then v₀ else 0) - (if k = e2 then v₀⁻¹ else 0)) -
      (if k = N then 5 * (c₀ : ℝ) else 0) := by
    intro k
    simp only [P, coeff_sub, coeff_C_mul, coeff_X_pow]
    split_ifs <;> ring
  have hcancel : P.eval 0 ≠ 0 →
      ∃ Q₀ : Polynomial ℂ, Q₀.eval 0 ≠ 0 ∧ 5 * Q₀ ^ 2 = P.map (algebraMap ℝ ℂ) := by
    intro hP0
    have hP_ne : P.map (algebraMap ℝ ℂ) ≠ 0 := by
      intro h0
      have := congrArg (eval 0) h0
      rw [eval_map, eval_zero, eval₂_at_zero] at this
      simp only [coeff_zero_eq_eval_zero] at this
      exact hP0 (Complex.ofReal_eq_zero.mp this)
    have hQ_ne : Q ≠ 0 := by
      intro h0
      rw [h0] at heq
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul] at heq
      exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hP_ne heq.symm
    obtain ⟨m, Q₀, rfl, hQ₀⟩ := exists_X_pow_mul_eval_zero_ne hQ_ne
    have hP0_C : (P.map (algebraMap ℝ ℂ)).eval 0 ≠ 0 := by
      rw [eval_map, eval₂_at_zero, coeff_zero_eq_eval_zero]
      exact Complex.ofReal_ne_zero.mpr hP0
    have hQ₀2 : (5 * Q₀ ^ 2).eval 0 ≠ 0 := by
      simp only [eval_mul, eval_ofNat, eval_pow]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hQ₀)
    have heq' : X ^ (2 * m + N) * (5 * Q₀ ^ 2) = X ^ (2 * r) * P.map (algebraMap ℝ ℂ) := by
      have : X ^ (2 * m + N) * (5 * Q₀ ^ 2) = 5 * (X ^ m * Q₀) ^ 2 * X ^ N := by
        rw [mul_pow, ← pow_mul, pow_add]; ring
      rw [this, heq]
    have hpow_eq : 2 * m + N = 2 * r := by
      rcases lt_trichotomy (2 * m + N) (2 * r) with hlt | heq_exp | hgt
      · exfalso
        have hfac : X ^ (2 * m + N) * (5 * Q₀ ^ 2) =
            X ^ (2 * m + N) * (X ^ (2 * r - (2 * m + N)) * P.map (algebraMap ℝ ℂ)) := by
          rw [heq', ← mul_assoc (X ^ (2 * m + N)), ← pow_add, Nat.add_sub_cancel' hlt.le]
        have hcan := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hfac
        have h0 := congrArg (eval 0) hcan
        conv_rhs at h0 =>
          rw [eval_mul, eval_pow, eval_X, zero_pow (by omega : 2 * r - (2 * m + N) ≠ 0), zero_mul]
        exact hQ₀2 h0
      · exact heq_exp
      · exfalso
        have hfac : X ^ (2 * r) * (X ^ (2 * m + N - 2 * r) * (5 * Q₀ ^ 2)) =
            X ^ (2 * r) * P.map (algebraMap ℝ ℂ) := by
          rw [← mul_assoc (X ^ (2 * r)), ← pow_add, Nat.add_sub_cancel' hgt.le, heq']
        have hcan := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hfac
        have h0 := congrArg (eval 0) hcan
        conv_lhs at h0 =>
          rw [eval_mul, eval_pow, eval_X, zero_pow (by omega : 2 * m + N - 2 * r ≠ 0), zero_mul]
        exact hP0_C h0.symm
    rw [hpow_eq] at heq'
    exact ⟨Q₀, hQ₀, mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) heq'⟩
  by_cases hab : a = b.natAbs
  · -- Case 2: `a = |b|`, `N = a ≥ 1`
    have hN : N = a := by simp [N, hab]
    have hPm : P = C (P.coeff (2 * a)) * X ^ (2 * a) - C (5 * (c₀ : ℝ)) * X ^ a + C (P.coeff 0) := by
      ext k
      rw [hcoeff_P k]
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C]
      rw [hcoeff_P (2 * a), hcoeff_P 0]
      rcases Int.natAbs_eq b with hb | hb
      · have he1 : e1 = 2 * a := by simp only [e1, hN]; omega
        have he2 : e2 = 0 := by simp only [e2, hN]; omega
        simp only [hN, he1, he2, Nat.sub_self, show a + a = 2 * a by omega]
        by_cases hk0 : k = 0 <;> by_cases hka : k = a <;> by_cases hk2a : k = 2 * a <;>
          simp [hk0, hka, hk2a, show (0 : ℕ) ≠ a by omega, show a ≠ 0 by omega,
            show (2 * a : ℕ) ≠ 0 by omega, show (2 * a : ℕ) ≠ a by omega,
            show (0 : ℕ) ≠ 2 * a by omega, show a ≠ 2 * a by omega]
      · have he1 : e1 = 0 := by simp only [e1, hN]; omega
        have he2 : e2 = 2 * a := by simp only [e2, hN]; omega
        simp only [hN, he1, he2, Nat.sub_self, show a + a = 2 * a by omega]
        by_cases hk0 : k = 0 <;> by_cases hka : k = a <;> by_cases hk2a : k = 2 * a <;>
          simp [hk0, hka, hk2a, show (0 : ℕ) ≠ a by omega, show a ≠ 0 by omega,
            show (2 * a : ℕ) ≠ 0 by omega, show (2 * a : ℕ) ≠ a by omega,
            show (0 : ℕ) ≠ 2 * a by omega, show a ≠ 2 * a by omega]
    set A : ℝ := P.coeff (2 * a)
    set B : ℝ := P.coeff 0
    have hAB_rel : (b = (a : ℤ) ∧ A = u₀ - (s : ℝ) * v₀ ∧ B = -u₀⁻¹ + (s : ℝ) * v₀⁻¹) ∨
        (b = -(a : ℤ) ∧ A = u₀ + (s : ℝ) * v₀⁻¹ ∧ B = -u₀⁻¹ - (s : ℝ) * v₀) := by
      rcases Int.natAbs_eq b with hb | hb
      · left
        have hba : b = (a : ℤ) := by omega
        have he1 : e1 = 2 * a := by simp only [e1, hN, hba]; omega
        have he2 : e2 = 0 := by simp only [e2, hN, hba]; omega
        refine ⟨hba, ?_, ?_⟩
        · simp only [A, hcoeff_P (2 * a), hN, he1, he2, Nat.sub_self,
            show a + a = 2 * a by omega, show (2 * a : ℕ) ≠ 0 by omega,
            show (2 * a : ℕ) ≠ a by omega, ↓reduceIte]; ring
        · simp only [B, hcoeff_P 0, hN, he1, he2, Nat.sub_self,
            show a + a = 2 * a by omega, show (0 : ℕ) ≠ 2 * a by omega,
            show (0 : ℕ) ≠ a by omega, ↓reduceIte]; ring
      · right
        have hba : b = -(a : ℤ) := by omega
        have he1 : e1 = 0 := by simp only [e1, hN, hba]; omega
        have he2 : e2 = 2 * a := by simp only [e2, hN, hba]; omega
        refine ⟨hba, ?_, ?_⟩
        · simp only [A, hcoeff_P (2 * a), hN, he1, he2, Nat.sub_self,
            show a + a = 2 * a by omega, show (2 * a : ℕ) ≠ 0 by omega,
            show (2 * a : ℕ) ≠ a by omega, ↓reduceIte]; ring
        · simp only [B, hcoeff_P 0, hN, he1, he2, Nat.sub_self,
            show a + a = 2 * a by omega, show (0 : ℕ) ≠ 2 * a by omega,
            show (0 : ℕ) ≠ a by omega, ↓reduceIte]; ring
    have hs_inv : (s : ℝ)⁻¹ = (s : ℝ) := by rcases hs with rfl | rfl <;> norm_num
    have hB_ne : B ≠ 0 := by
      intro hB0
      have hA0 : A = 0 := by
        rcases hAB_rel with ⟨_, hA, hB⟩ | ⟨_, hA, hB⟩
        · rw [hB] at hB0
          have h1 : (s : ℝ) * v₀⁻¹ = u₀⁻¹ := by linarith
          have hinv := congrArg Inv.inv h1
          simp only [mul_inv_rev, inv_inv, hs_inv] at hinv
          rw [hA, ← hinv]; ring
        · rw [hB] at hB0
          have h1 : (s : ℝ) * v₀ = -u₀⁻¹ := by linarith
          have hinv := congrArg Inv.inv h1
          simp only [mul_inv_rev, inv_neg, inv_inv, hs_inv] at hinv
          rw [hA]
          have h2 : v₀⁻¹ * (s : ℝ) = -u₀ := hinv
          linear_combination h2
      have hP1 : P.eval 1 = -5 * (c₀ : ℝ) := by
        rw [hPm, hA0, hB0]; simp
      have hP1' : P.eval 1 = 5 * k₀ ^ 2 := by
        simp only [P, eval_sub, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
        linarith
      have : (1 : ℝ) ≤ (c₀ : ℝ) := by exact_mod_cast hc₀
      nlinarith
    have hA_ne : A ≠ 0 := by
      intro hA0
      apply hB_ne
      rcases hAB_rel with ⟨_, hA, hB⟩ | ⟨_, hA, hB⟩
      · rw [hA] at hA0
        have hu : u₀ = (s : ℝ) * v₀ := by linarith
        rw [hB, hu, mul_inv_rev, hs_inv]; ring
      · rw [hA] at hA0
        have hu : u₀ = -(s : ℝ) * v₀⁻¹ := by linarith
        rw [hB, hu, mul_inv_rev, inv_neg, inv_inv, hs_inv]; ring
    have hP0 : P.eval 0 ≠ 0 := by rwa [← coeff_zero_eq_eval_zero]
    obtain ⟨Q₀, hQ₀_eval0, hQ₀_sq⟩ := hcancel hP0
    have hP_C : P.map (algebraMap ℝ ℂ) =
        C (A : ℂ) * X ^ (2 * a) - C ((5 * (c₀ : ℝ) : ℝ) : ℂ) * X ^ a + C (B : ℂ) := by
      rw [hPm]
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, map_X]
      rfl
    rw [hP_C] at hQ₀_sq
    have hdeg_P : (C (A : ℂ) * X ^ (2 * a) - C ((5 * (c₀ : ℝ) : ℝ) : ℂ) * X ^ a + C (B : ℂ)).natDegree =
        2 * a := by
      have hA_C : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_ne
      have h1 : (C (A : ℂ) * X ^ (2 * a)).natDegree = 2 * a :=
        natDegree_C_mul_X_pow (2 * a) (A : ℂ) hA_C
      have h2 : (-C ((5 * (c₀ : ℝ) : ℝ) : ℂ) * X ^ a + C (B : ℂ)).natDegree < 2 * a := by
        refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
        · refine lt_of_le_of_lt natDegree_mul_le ?_
          rw [natDegree_neg, natDegree_C, zero_add, natDegree_X_pow]; omega
        · rw [natDegree_C]; omega
      have hrewrite : C (A : ℂ) * X ^ (2 * a) - C ((5 * (c₀ : ℝ) : ℝ) : ℂ) * X ^ a + C (B : ℂ) =
          C (A : ℂ) * X ^ (2 * a) + (-C ((5 * (c₀ : ℝ) : ℝ) : ℂ) * X ^ a + C (B : ℂ)) := by ring
      rw [hrewrite, natDegree_add_eq_left_of_natDegree_lt (by rw [h1]; exact h2), h1]
    have hQ₀_deg : Q₀.natDegree = a := by
      have h5 : (5 : Polynomial ℂ) = C (5 : ℂ) := rfl
      have hdeg_lhs : (5 * Q₀ ^ 2).natDegree = 2 * Q₀.natDegree := by
        rw [h5, natDegree_C_mul (by norm_num), natDegree_pow]
      rw [hQ₀_sq, hdeg_P] at hdeg_lhs
      omega
    have hQ₀_deg_pos : 0 < Q₀.degree := by
      rw [degree_eq_natDegree (fun h => hQ₀_eval0 (by simp [h])), hQ₀_deg]
      exact_mod_cast ha
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root Q₀ (ne_of_gt hQ₀_deg_pos)
    have hα_ne : α ≠ 0 := by rintro rfl; exact hQ₀_eval0 hα
    -- Differentiate `5 * Q₀^2 = A * X^(2a) - 5 c₀ * X^a + B` and evaluate at `α`
    have hderiv := congrArg derivative hQ₀_sq
    simp only [derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_pow,
      derivative_add, derivative_sub, derivative_C, derivative_X, mul_one, add_zero] at hderiv
    have hderiv_α := congrArg (eval α) hderiv
    simp only [eval_mul, eval_ofNat, eval_pow, eval_C, eval_X, eval_sub,
      hα.eq_zero, Nat.reduceSub, pow_one, mul_zero, zero_mul] at hderiv_α
    have hpow_α : 2 * (A : ℂ) * α ^ a - ((5 * (c₀ : ℝ) : ℝ) : ℂ) = 0 := by
      have h2a_sub : 2 * a - 1 = (a - 1) + a := by omega
      have ha_pow : α ^ (2 * a - 1) = α ^ (a - 1) * α ^ a := by rw [h2a_sub, pow_add]
      have h2a_cast : ((2 * a : ℕ) : ℂ) = 2 * (a : ℂ) := by push_cast; ring
      have hfac : (a : ℂ) * α ^ (a - 1) * (2 * (A : ℂ) * α ^ a - ((5 * (c₀ : ℝ) : ℝ) : ℂ)) = 0 := by
        rw [ha_pow, h2a_cast] at hderiv_α
        linear_combination -hderiv_α
      have ha_ne : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero ha_ne (pow_ne_zero _ hα_ne))
    have heval_α := congrArg (eval α) hQ₀_sq
    simp only [eval_mul, eval_ofNat, eval_pow, eval_add, eval_sub, eval_C, eval_X,
      hα.eq_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at heval_α
    have h4AB_C : 4 * (A : ℂ) * (B : ℂ) = (((5 * (c₀ : ℝ) : ℝ) : ℂ)) ^ 2 := by
      have hsq_α : α ^ (2 * a) = (α ^ a) ^ 2 := by rw [mul_comm, pow_mul]
      rw [hsq_α] at heval_α
      linear_combination 4 * (A : ℂ) * heval_α.symm -
        (2 * (A : ℂ) * α ^ a - ((5 * (c₀ : ℝ) : ℝ) : ℂ)) * hpow_α
    have h4AB : 4 * A * B = 25 * (c₀ : ℝ) ^ 2 := by
      have : ((4 * A * B : ℝ) : ℂ) = ((25 * (c₀ : ℝ) ^ 2 : ℝ) : ℂ) := by
        push_cast at h4AB_C ⊢; linear_combination h4AB_C
      exact_mod_cast this
    rcases hAB_rel with ⟨_, hA, hB⟩ | ⟨_, hA, hB⟩
    · have hprod : A * B = (s : ℝ) * (u₀ / v₀ + v₀ / u₀) - 2 := by
        rw [hA, hB]; field_simp [hu₀, hv₀]; rcases hs with rfl | rfl <;> ring
      have hbad : 4 * (u₀ / v₀ + v₀ / u₀) = (s : ℝ) * (25 * (c₀ : ℝ) ^ 2 + 8) := by
        have h1 : 4 * (s : ℝ) * (u₀ / v₀ + v₀ / u₀) = 25 * (c₀ : ℝ) ^ 2 + 8 := by linarith
        linear_combination (s : ℝ) * h1 - 4 * (u₀ / v₀ + v₀ / u₀) * hs2
      exact huv_div s hs hbad
    · have hprod : A * B = -(s : ℝ) * (u₀ * v₀ + (u₀ * v₀)⁻¹) - 2 := by
        rw [hA, hB]; field_simp [hu₀, hv₀]; rcases hs with rfl | rfl <;> ring
      have hbad : 4 * (u₀ * v₀ + (u₀ * v₀)⁻¹) = ((-s : ℤ) : ℝ) * (25 * (c₀ : ℝ) ^ 2 + 8) := by
        have h1 : -4 * (s : ℝ) * (u₀ * v₀ + (u₀ * v₀)⁻¹) = 25 * (c₀ : ℝ) ^ 2 + 8 := by linarith
        push_cast
        linear_combination -(s : ℝ) * h1 - 4 * (u₀ * v₀ + (u₀ * v₀)⁻¹) * hs2
      exact huv_mul (-s) (by rcases hs with rfl | rfl <;> simp) hbad
  · -- Case 1: `a ≠ |b|`: `P.leadingCoeff * P.eval 0 = -1 < 0`, contradicting `5 * Q₀^2 = P`
    have hP_lc_eval0 : P.natDegree = 2 * N ∧ P.leadingCoeff * P.eval 0 = -1 := by
      have hdeg_le : P.natDegree ≤ 2 * N := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro k hk
        rw [hcoeff_P k]
        have h1 : k ≠ N + a := by omega
        have h2 : k ≠ N - a := by omega
        have h3 : k ≠ e1 := by simp only [e1]; omega
        have h4 : k ≠ e2 := by simp only [e2]; omega
        have h5 : k ≠ N := by omega
        simp [h1, h2, h3, h4, h5]
      have hprod : P.coeff (2 * N) * P.coeff 0 = -1 := by
        rw [hcoeff_P (2 * N), hcoeff_P 0]
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · have hN : N = b.natAbs := max_eq_right hlt.le
          rcases Int.natAbs_eq b with hb | hb
          · have he1 : e1 = 2 * N := by simp only [e1, hN]; omega
            have he2 : e2 = 0 := by simp only [e2, hN]; omega
            simp only [he1, he2, show (2 * N : ℕ) ≠ N + a by omega,
              show (2 * N : ℕ) ≠ N - a by omega, show (2 * N : ℕ) ≠ 0 by omega,
              show (2 * N : ℕ) ≠ N by omega, show (0 : ℕ) ≠ N + a by omega,
              show (0 : ℕ) ≠ N - a by omega, show (0 : ℕ) ≠ 2 * N by omega,
              show (0 : ℕ) ≠ N by omega, ↓reduceIte]
            have : v₀ * v₀⁻¹ = 1 := mul_inv_cancel₀ hv₀
            linear_combination -(s : ℝ) ^ 2 * this - hs2
          · have he1 : e1 = 0 := by simp only [e1, hN]; omega
            have he2 : e2 = 2 * N := by simp only [e2, hN]; omega
            simp only [he1, he2, show (2 * N : ℕ) ≠ N + a by omega,
              show (2 * N : ℕ) ≠ N - a by omega, show (2 * N : ℕ) ≠ 0 by omega,
              show (2 * N : ℕ) ≠ N by omega, show (0 : ℕ) ≠ N + a by omega,
              show (0 : ℕ) ≠ N - a by omega, show (0 : ℕ) ≠ 2 * N by omega,
              show (0 : ℕ) ≠ N by omega, ↓reduceIte]
            have : v₀ * v₀⁻¹ = 1 := mul_inv_cancel₀ hv₀
            linear_combination -(s : ℝ) ^ 2 * this - hs2
        · have hN : N = a := max_eq_left hgt.le
          have hne1 : (2 * a : ℕ) ≠ e1 := by simp only [e1, hN]; omega
          have hne2 : (2 * a : ℕ) ≠ e2 := by simp only [e2, hN]; omega
          have hne3 : (0 : ℕ) ≠ e1 := by simp only [e1, hN]; omega
          have hne4 : (0 : ℕ) ≠ e2 := by simp only [e2, hN]; omega
          simp only [hN, Nat.sub_self, show a + a = 2 * a by omega,
            show (2 * a : ℕ) ≠ 0 by omega, show (2 * a : ℕ) ≠ a by omega,
            show (0 : ℕ) ≠ 2 * a by omega, show (0 : ℕ) ≠ a by omega,
            hne1, hne2, hne3, hne4, ↓reduceIte]
          have : u₀ * u₀⁻¹ = 1 := mul_inv_cancel₀ hu₀
          linear_combination -this
      have hlc_ne : P.coeff (2 * N) ≠ 0 := left_ne_zero_of_mul (by rw [hprod]; norm_num)
      have hdeg_eq : P.natDegree = 2 * N :=
        le_antisymm hdeg_le (le_natDegree_of_ne_zero hlc_ne)
      refine ⟨hdeg_eq, ?_⟩
      rw [leadingCoeff, hdeg_eq, ← coeff_zero_eq_eval_zero]
      exact hprod
    have hP0_ne : P.eval 0 ≠ 0 := right_ne_zero_of_mul (by rw [hP_lc_eval0.2]; norm_num)
    have hPlc_ne : P.leadingCoeff ≠ 0 := left_ne_zero_of_mul (by rw [hP_lc_eval0.2]; norm_num)
    obtain ⟨Q₀, hQ₀_0, hQ₀_sq⟩ := hcancel hP0_ne
    have hQ₀_ne : Q₀ ≠ 0 := fun h => hQ₀_0 (by simp [h])
    set c : ℂ := Q₀.leadingCoeff
    have hc_ne : c ≠ 0 := leadingCoeff_ne_zero.mpr hQ₀_ne
    set H : Polynomial ℂ := C c⁻¹ * Q₀
    have hH_mon : H.Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hc_ne]
    have h5c2 : 5 * c ^ 2 = (P.leadingCoeff : ℂ) := by
      have h1 := congrArg leadingCoeff hQ₀_sq
      rw [show (5 : Polynomial ℂ) = C (5 : ℂ) from rfl, leadingCoeff_mul, leadingCoeff_C,
        leadingCoeff_pow] at h1
      rw [leadingCoeff_map_of_injective Complex.ofReal_injective] at h1
      exact h1
    have hH2 : H ^ 2 = C (P.leadingCoeff⁻¹ : ℂ) * P.map (algebraMap ℝ ℂ) := by
      have hPlc_C : (P.leadingCoeff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPlc_ne
      have h1 : C (5 * c ^ 2) * H ^ 2 = 5 * Q₀ ^ 2 := by
        simp only [H, mul_pow, ← C_pow]
        rw [← mul_assoc, ← C_mul]
        have : 5 * c ^ 2 * (c⁻¹) ^ 2 = 5 := by field_simp [hc_ne]
        rw [this]; rfl
      rw [h5c2, hQ₀_sq] at h1
      calc H ^ 2 = C (P.leadingCoeff : ℂ)⁻¹ * (C (P.leadingCoeff : ℂ) * H ^ 2) := by
              rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hPlc_C, C_1, one_mul]
        _ = C (P.leadingCoeff⁻¹ : ℂ) * P.map (algebraMap ℝ ℂ) := by
              rw [h1]
    have hH_sq_conj : H.map (starRingEnd ℂ) ^ 2 = H ^ 2 := by
      rw [← Polynomial.map_pow, hH2, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map]
      have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
        ext x; simp
      rw [hcomp, map_inv₀, Complex.conj_ofReal]
    have hH_real : H.map (starRingEnd ℂ) = H := monic_sq_real_imp_real hH_mon hH_sq_conj
    have hH0_conj : (starRingEnd ℂ) (H.eval 0) = H.eval 0 := by
      have := congrArg (eval 0) hH_real
      simpa only [eval_map, eval₂_at_zero, coeff_zero_eq_eval_zero] using this
    have hH0_im : (H.eval 0).im = 0 := Complex.conj_eq_iff_im.mp hH0_conj
    set x₀ : ℝ := (H.eval 0).re
    have hH0_eq : H.eval 0 = (x₀ : ℂ) := Complex.ext rfl (by simp [hH0_im])
    have heval0 := congrArg (eval 0) hH2
    simp only [eval_pow, eval_mul, eval_C, hH0_eq, eval_map, eval₂_at_zero,
      coeff_zero_eq_eval_zero] at heval0
    have hreal : x₀ ^ 2 = P.leadingCoeff⁻¹ * P.eval 0 := by
      have : ((x₀ ^ 2 : ℝ) : ℂ) = ((P.leadingCoeff⁻¹ * P.eval 0 : ℝ) : ℂ) := by
        push_cast; exact heval0
      exact_mod_cast this
    have hnonneg : 0 ≤ P.leadingCoeff * P.eval 0 := by
      have : P.leadingCoeff * P.eval 0 = (P.leadingCoeff * x₀) ^ 2 := by
        rw [mul_pow, hreal]
        field_simp [hPlc_ne]
      rw [this]; positivity
    linarith [hP_lc_eval0.2]

end TwoBand.A245046.K3Laurent
