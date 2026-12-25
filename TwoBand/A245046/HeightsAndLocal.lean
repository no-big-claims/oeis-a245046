import TwoBand.A245046.FieldSetup
import TwoBand.A245046.ProfileD
import TwoBand.Core.MetricAndFlags
import TwoBand.Height.LocalLayers
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A245046 · Global Heights, Product Formula, Local Flags, Fontaine Derivatives, and Stability

Builds all arithmetic and local-analytic ingredients for `k² + C = a * Nat.fib j`
(`1 ≤ C, 1 ≤ a, 1 ≤ j, 1 ≤ k`) on the Galois number field `K0 C a j`:

1. **Archimedean & Finite-Place Heights and Product Formula:**
   - `R_C C = √5 C + 1` with universal embedding bounds `(R_C C)⁻¹ ≤ ‖σ r0‖ ≤ R_C C`,
   - sign-parametrized generator `uSgn C a j sgn = if sgn then u0 else -u0` and mark `markP C a j sgn`,
   - global hexagonal height bound `hHex_markP_le`,
   - product-formula lower bound `Z_one_sub_x0_ge` (losing zero `log a`!).
2. **Unified Active/Bad Place Data and Sign-Flip Symmetry (`swapIdx`):**
   - `isBadPrime`, `lamBad`, `LBad`, `isActivePlace`, `muThresh`,
   - 6th-root flags `placeFlag`, `placeC`, `placeD`, `placeWeight`,
   - exact short↔long swap under `sgn ↦ !sgn` (`placeMuIdx_not`),
   - local slope integrality, contact (`placeSlope_integral_and_contact`), and `placeC / 2 ≤ placeD`.
3. **Local Fontaine Derivative Bounds (`placeD_le_val_D`):**
   - Unified `‖F.D (σ (phi0^j))‖ ≤ p` (`≤ 1` for `p ≠ 5`) independent of `j`,
   - quadratic derivative bounds on `a * r0`, `a * s0`,
   - all 4 cases: good active, bad active, bad inactive, good inactive.
4. **Bad-Prime Totals and Global Half-Mass Stability (`half_mass_stability`):**
   - `badPrimesA245046`, `BadSum`, `LBadSum`, `Z_one_sub_x0_sub_Z_act_le`,
   - explicit linear bounds in `log a, log C`,
   - `half_mass_stability` with positive slope margin `7 / 160`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.A245046

open scoped BigOperators Classical Polynomial Real
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open TwoBand.Core TwoBand.Height

/-! ## Section 1 · Archimedean & Finite-Place Bounds, Global Height, and Product Formula -/

/-- Archimedean scale constant `R_C = √5 * C + 1` bounding `‖σ r0‖` and `‖σ r0‖⁻¹`. -/
def R_C (C : ℕ) : ℝ := Real.sqrt 5 * (C : ℝ) + 1

lemma one_lt_R_C {C : ℕ} (hC : 1 ≤ C) : 1 < R_C C := by
  unfold R_C
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

lemma R_C_pos {C : ℕ} (hC : 1 ≤ C) : 0 < R_C C :=
  zero_lt_one.trans (one_lt_R_C hC)

lemma R_C_le_four_mul {C : ℕ} (hC : 1 ≤ C) : R_C C ≤ 4 * (C : ℝ) := by
  unfold R_C
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have h5 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith

/-- Sign-parametrized 6th root `uSgn C a j sgn ∈ {u0, -u0}` (satisfying `uSgn ^ 6 = x0`). -/
def uSgn (C a j : ℕ) (sgn : Bool) : K0 C a j :=
  if sgn then u0 C a j else -u0 C a j

lemma uSgn_pow_six {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ) (sgn : Bool) :
    uSgn C a j sgn ^ 6 = x0 C a j := by
  unfold uSgn; split_ifs
  · exact u0_pow_six hC ha j
  · rw [show (-u0 C a j) ^ 6 = u0 C a j ^ 6 by ring, u0_pow_six hC ha j]

lemma uSgn_ne_zero {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ) (sgn : Bool) :
    uSgn C a j sgn ≠ 0 := by
  unfold uSgn; split_ifs
  · exact u0_ne_zero hC ha j
  · exact neg_ne_zero.mpr (u0_ne_zero hC ha j)

lemma uSgn_not (C a j : ℕ) (sgn : Bool) :
    uSgn C a j (!sgn) = -uSgn C a j sgn := by
  cases sgn <;> simp [uSgn]

/-- Sign-parametrized marked projective point `P(sgn) = (1 - uSgn, ζ₃ - ζ₃² uSgn) ∈ (K0 C a j)²`. -/
def markP (C a j : ℕ) (sgn : Bool) : Fin 2 → K0 C a j :=
  ![1 - uSgn C a j sgn, zeta0 C a j - zeta0 C a j ^ 2 * uSgn C a j sgn]

lemma markP_ne_zero (C a j : ℕ) (sgn : Bool) : markP C a j sgn ≠ 0 := by
  intro h
  have h0 : 1 - uSgn C a j sgn = 0 := congrFun h 0
  have h1 : zeta0 C a j - zeta0 C a j ^ 2 * uSgn C a j sgn = 0 := congrFun h 1
  have hu : uSgn C a j sgn = 1 := (sub_eq_zero.mp h0).symm
  rw [hu, mul_one] at h1
  have hζ : zeta0 C a j = zeta0 C a j ^ 2 := sub_eq_zero.mp h1
  have hmul : zeta0 C a j * (1 - zeta0 C a j) = 0 := by linear_combination hζ
  rcases mul_eq_zero.mp hmul with hz | hz
  · exact zeta0_ne_zero C a j hz
  · exact zeta0_ne_one C a j (sub_eq_zero.mp hz).symm

lemma one_sub_x0_ne_zero {C a j k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k)
    (heq : k ^ 2 + C = a * Nat.fib j) : 1 - x0 C a j ≠ 0 := by
  intro h0
  have h := one_sub_x0_eq ha heq
  rw [h0, mul_zero] at h
  have hrhs_ne : -s50 C a j * phi0 C a j ^ j * (k : K0 C a j) ^ 2 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (s50_ne_zero C a j))
      (pow_ne_zero j (phi0_ne_zero C a j))) (pow_ne_zero 2 ?_)
    exact Nat.cast_ne_zero.mpr (by omega)
  exact hrhs_ne h.symm

/-! ### Archimedean Embedding Bounds -/

lemma embed_s50_cases (C a j : ℕ) (σ : K0 C a j →+* ℂ) :
    σ (s50 C a j) = sqrt5C ∨ σ (s50 C a j) = -sqrt5C := by
  have hsq : σ (s50 C a j) ^ 2 = sqrt5C ^ 2 := by
    rw [← map_pow, s50_sq, map_ofNat, sqrt5C_sq]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

lemma norm_embed_s50 (C a j : ℕ) (σ : K0 C a j →+* ℂ) :
    ‖σ (s50 C a j)‖ = Real.sqrt 5 := by
  rcases embed_s50_cases C a j σ with h | h
  · rw [h]; unfold sqrt5C; rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · rw [h, norm_neg]; unfold sqrt5C; rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

lemma norm_embed_phi0_of_s50 (C a j : ℕ) (σ : K0 C a j →+* ℂ) :
    (σ (s50 C a j) = sqrt5C → ‖σ (phi0 C a j)‖ = phiR) ∧
    (σ (s50 C a j) = -sqrt5C → ‖σ (phi0 C a j)‖ = phiR⁻¹) := by
  constructor
  · intro hs
    have hphi : σ (phi0 C a j) = phiC := by
      unfold phi0; rw [map_div₀, map_add, map_one, hs, map_ofNat, phiC_eq]
    rw [hphi]; unfold phiC; rw [Complex.norm_real, Real.norm_of_nonneg phiR_pos.le]
  · intro hs
    have hphi : σ (phi0 C a j) = -phiC⁻¹ := by
      have h1 : σ (phi0 C a j) = (1 - sqrt5C) / 2 := by
        unfold phi0; rw [map_div₀, map_add, map_one, hs, map_ofNat]; ring
      have hprod : phiC * ((1 - sqrt5C) / 2) = -1 := by
        rw [phiC_eq]; linear_combination -sqrt5C_sq / 4
      have hinv : phiC⁻¹ = -((1 - sqrt5C) / 2) :=
        inv_eq_of_mul_eq_one_right (by linear_combination -hprod)
      rw [h1, hinv, neg_neg]
    rw [hphi, norm_neg, norm_inv]; unfold phiC; rw [Complex.norm_real, Real.norm_of_nonneg phiR_pos.le]

/-- Universal archimedean bound on `r0` (valid for both `Δ > 0` and `Δ < 0`):
`(R_C C)⁻¹ ≤ ‖σ (r0 C a j)‖ ≤ R_C C`. -/
theorem norm_embed_r0_bounds {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ)
    (σ : K0 C a j →+* ℂ) :
    (R_C C)⁻¹ ≤ ‖σ (r0 C a j)‖ ∧ ‖σ (r0 C a j)‖ ≤ R_C C := by
  have hprod : ‖σ (r0 C a j)‖ * ‖σ (s0 C a j)‖ = 1 := by
    rw [← norm_mul, ← map_mul, r0_mul_s0 ha j, map_neg, norm_neg, map_intCast]
    unfold etaZ; split_ifs <;> simp
  have hsum_le : ‖σ (r0 C a j) + σ (s0 C a j)‖ ≤ Real.sqrt 5 * (C : ℝ) := by
    rw [← map_add, r0_add_s0 ha j, map_div₀, map_mul, map_natCast, map_natCast,
      norm_div, norm_mul, norm_embed_s50, Complex.norm_natCast, Complex.norm_natCast]
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    exact div_le_self (by positivity) ha1
  have hle_of_mul : ∀ {x y : ℂ}, ‖x‖ * ‖y‖ = 1 → ‖x + y‖ ≤ Real.sqrt 5 * (C : ℝ) →
      ‖x‖ ≤ R_C C := fun {x y} hxy hxy_sum => by
    by_cases hx1 : ‖x‖ ≤ 1
    · exact hx1.trans (one_lt_R_C hC).le
    · push Not at hx1
      have hy_lt1 : ‖y‖ < 1 := by nlinarith [norm_nonneg y]
      have htri : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by
        have hrew : x = (x + y) - y := by ring
        calc ‖x‖ = ‖(x + y) - y‖ := by rw [← hrew]
          _ ≤ ‖x + y‖ + ‖y‖ := norm_sub_le _ _
      unfold R_C; linarith
  have hr_le : ‖σ (r0 C a j)‖ ≤ R_C C := hle_of_mul hprod hsum_le
  have hs_le : ‖σ (s0 C a j)‖ ≤ R_C C := hle_of_mul (by rw [mul_comm]; exact hprod) (by rwa [add_comm])
  have hr_pos : 0 < ‖σ (r0 C a j)‖ := by
    by_contra h0; push Not at h0
    have h0' : ‖σ (r0 C a j)‖ = 0 := le_antisymm h0 (norm_nonneg _)
    rw [h0', zero_mul] at hprod; norm_num at hprod
  have hinv_le : (R_C C)⁻¹ ≤ ‖σ (r0 C a j)‖ := by
    have hmul : 1 ≤ ‖σ (r0 C a j)‖ * R_C C := by
      calc (1 : ℝ) = ‖σ (r0 C a j)‖ * ‖σ (s0 C a j)‖ := hprod.symm
        _ ≤ ‖σ (r0 C a j)‖ * R_C C := mul_le_mul_of_nonneg_left hs_le hr_pos.le
    rw [inv_le_iff_one_le_mul₀ (R_C_pos hC)]
    linarith
  exact ⟨hinv_le, hr_le⟩

lemma norm_embed_x0_bounds {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ)
    (σ : K0 C a j →+* ℂ) :
    (σ (s50 C a j) = sqrt5C →
      phiR ^ j / R_C C ≤ ‖σ (x0 C a j)‖ ∧ ‖σ (x0 C a j)‖ ≤ phiR ^ j * R_C C) ∧
    (σ (s50 C a j) = -sqrt5C →
      ‖σ (x0 C a j)‖ ≤ R_C C / phiR ^ j) := by
  obtain ⟨hr_lo, hr_hi⟩ := norm_embed_r0_bounds hC ha j σ
  have hR_pos : 0 < R_C C := R_C_pos hC
  have hr_pos : 0 < ‖σ (r0 C a j)‖ := lt_of_lt_of_le (inv_pos.mpr hR_pos) hr_lo
  have hx_eq : ‖σ (x0 C a j)‖ = ‖σ (phi0 C a j)‖ ^ j / ‖σ (r0 C a j)‖ := by
    unfold x0; rw [map_div₀, map_pow, norm_div, norm_pow]
  have hr_inv_le : ‖σ (r0 C a j)‖⁻¹ ≤ R_C C := by
    have := inv_anti₀ (inv_pos.mpr hR_pos) hr_lo
    rwa [inv_inv] at this
  constructor
  · intro hs
    rw [hx_eq, (norm_embed_phi0_of_s50 C a j σ).1 hs]
    refine ⟨div_le_div_of_nonneg_left (pow_nonneg phiR_pos.le j) hr_pos hr_hi, ?_⟩
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hr_inv_le (pow_nonneg phiR_pos.le j)
  · intro hs
    rw [hx_eq, (norm_embed_phi0_of_s50 C a j σ).2 hs, inv_pow, div_eq_mul_inv]
    calc (phiR ^ j)⁻¹ * ‖σ (r0 C a j)‖⁻¹
        ≤ (phiR ^ j)⁻¹ * R_C C := mul_le_mul_of_nonneg_left hr_inv_le (inv_nonneg.mpr (pow_nonneg phiR_pos.le j))
      _ = R_C C / phiR ^ j := by rw [div_eq_mul_inv, mul_comm]

/-! ### Finite-Place Absolute Value Bounds -/

lemma abv_natCast_eq_padicVal {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) {m : ℕ} (hm : m ≠ 0) :
    v.abv (m : K) = (v.resPrime.val : ℝ) ^ (-(padicValNat v.resPrime.val m : ℤ)) := by
  set p := v.resPrime.val
  have hp : p.Prime := v.resPrime.property
  have : Fact p.Prime := ⟨hp⟩
  have hfac : p ^ padicValNat p m * (m / p ^ padicValNat p m) = m :=
    Nat.mul_div_cancel' pow_padicValNat_dvd
  have hndvd : ¬ p ∣ (m / p ^ padicValNat p m) := by
    intro ⟨t, ht⟩
    have hpow : p ^ (padicValNat p m + 1) ∣ m := ⟨t, by
      calc m = p ^ padicValNat p m * (m / p ^ padicValNat p m) := hfac.symm
        _ = p ^ padicValNat p m * (p * t) := by rw [ht]
        _ = p ^ (padicValNat p m + 1) * t := by rw [pow_succ]; ring⟩
    have hle := (padicValNat_dvd_iff_le hm).mp hpow
    omega
  have hm0_abv : v.abv ((m / p ^ padicValNat p m : ℕ) : K) = 1 :=
    (v.abv_eq_one_iff ((m / p ^ padicValNat p m : ℕ) : 𝓞 K)).mpr (by rwa [v.natCast_mem])
  have hp_abv : v.abv (p : K) = (p : ℝ)⁻¹ := v.abv_resPrime
  calc v.abv (m : K) = v.abv (((p ^ padicValNat p m * (m / p ^ padicValNat p m) : ℕ) : K)) := by
        rw [hfac]
    _ = v.abv (p : K) ^ padicValNat p m * v.abv ((m / p ^ padicValNat p m : ℕ) : K) := by
        push_cast; rw [map_mul, map_pow]
    _ = (p : ℝ) ^ (-(padicValNat p m : ℤ)) := by
        rw [hp_abv, hm0_abv, mul_one, zpow_neg, zpow_natCast, inv_pow]

lemma abv_natCast_eq_one_of_not_dvd {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) {m : ℕ} (hndvd : ¬ v.resPrime.val ∣ m) : v.abv (m : K) = 1 :=
  (v.abv_eq_one_iff (m : 𝓞 K)).mpr (by rwa [v.natCast_mem])

lemma abv_intCast_eq_natAbs {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) (z : ℤ) : v.abv (z : K) = v.abv (z.natAbs : K) := by
  cases Int.natAbs_eq z with
  | inl h =>
    have hK : (z : K) = (z.natAbs : K) := by
      rw [← Int.cast_natCast]; exact congrArg Int.cast h
    rw [hK]
  | inr h =>
    have hK : (z : K) = -(z.natAbs : K) := by
      rw [← Int.cast_natCast, ← Int.cast_neg]; exact congrArg Int.cast h
    rw [hK, v.abv.map_neg]

lemma abv_zeta0_eq_one (C a j : ℕ) (v : FinPlace (K0 C a j)) : v.abv (zeta0 C a j) = 1 := by
  have h3 : v.abv (zeta0 C a j) ^ 3 = 1 := by rw [← map_pow, zeta0_cube, map_one]
  have hn := v.abv.nonneg (zeta0 C a j)
  have hfac : (v.abv (zeta0 C a j) - 1) * (v.abv (zeta0 C a j) ^ 2 + v.abv (zeta0 C a j) + 1) = 0 := by
    linear_combination h3
  rcases mul_eq_zero.mp hfac with h0 | hpos
  · exact sub_eq_zero.mp h0
  · exfalso; nlinarith

lemma abv_s50_le_one (C a j : ℕ) (v : FinPlace (K0 C a j)) : v.abv (s50 C a j) ≤ 1 := by
  have hsq : v.abv (s50 C a j) ^ 2 ≤ 1 := by
    rw [← map_pow, s50_sq]
    exact v.abv_le_one (5 : 𝓞 (K0 C a j))
  nlinarith [v.abv.nonneg (s50 C a j)]

lemma abv_s50_eq_one_of_ne_five (C a j : ℕ) {v : FinPlace (K0 C a j)}
    (h5 : v.resPrime.val ≠ 5) : v.abv (s50 C a j) = 1 := by
  have hnd : ¬ v.resPrime.val ∣ 5 := fun hd =>
    h5 ((Nat.prime_five.eq_one_or_self_of_dvd v.resPrime.val hd).resolve_left v.resPrime.property.ne_one)
  have hsq : v.abv (s50 C a j) ^ 2 = 1 := by
    rw [← map_pow, s50_sq]
    exact abv_natCast_eq_one_of_not_dvd v hnd
  nlinarith [v.abv.nonneg (s50 C a j)]

lemma abv_sD0_sq {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ) (v : FinPlace (K0 C a j)) :
    v.abv (sD0 C a j) ^ 2 =
      (v.resPrime.val : ℝ) ^ (-(padicValNat v.resPrime.val (deltaZ C a j).natAbs : ℤ)) := by
  rw [← map_pow, sD0_sq, abv_intCast_eq_natAbs,
    abv_natCast_eq_padicVal v (Int.natAbs_ne_zero.mpr (deltaZ_ne_zero hC ha j))]

lemma abv_sD0_le_one (C a j : ℕ) (v : FinPlace (K0 C a j)) : v.abv (sD0 C a j) ≤ 1 := by
  have hsq : v.abv (sD0 C a j) ^ 2 ≤ 1 := by
    rw [← map_pow, sD0_sq]
    exact v.abv_le_one (deltaZ C a j : 𝓞 (K0 C a j))
  nlinarith [v.abv.nonneg (sD0 C a j)]

lemma abv_sD0_eq_one_of_not_dvd {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ)
    {v : FinPlace (K0 C a j)} (hnd : ¬ v.resPrime.val ∣ (deltaZ C a j).natAbs) :
    v.abv (sD0 C a j) = 1 := by
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  have hsq : v.abv (sD0 C a j) ^ 2 = 1 := by
    rw [abv_sD0_sq hC ha j v, padicValNat.eq_zero_of_not_dvd hnd]; simp
  nlinarith [v.abv.nonneg (sD0 C a j)]

lemma abv_phi0_eq_one (C a j : ℕ) (v : FinPlace (K0 C a j)) : v.abv (phi0 C a j) = 1 := by
  have hle1 : v.abv (phi0 C a j) ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hsq : v.abv (phi0 C a j) ^ 2 ≤ max (v.abv (phi0 C a j)) 1 := by
      rw [← map_pow, phi0_sq]
      simpa using v.isNonarchimedean (phi0 C a j) 1
    rw [max_eq_left hgt.le] at hsq
    nlinarith
  have hinv_le1 : v.abv (phi0 C a j)⁻¹ ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hinv_sq : (phi0 C a j)⁻¹ ^ 2 = -(phi0 C a j)⁻¹ + 1 := by
      have h := phi0_sq C a j
      have hne := phi0_ne_zero C a j
      field_simp [hne]; linear_combination -h
    have hsq : v.abv (phi0 C a j)⁻¹ ^ 2 ≤ max (v.abv (phi0 C a j)⁻¹) 1 := by
      rw [← map_pow, hinv_sq]
      have htri := v.isNonarchimedean (-(phi0 C a j)⁻¹) 1
      simpa [v.abv.map_neg] using htri
    rw [max_eq_left hgt.le] at hsq
    nlinarith
  have hprod : v.abv (phi0 C a j) * v.abv (phi0 C a j)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (phi0_ne_zero C a j), map_one]
  nlinarith [v.abv.nonneg (phi0 C a j), v.abv.nonneg (phi0 C a j)⁻¹]

lemma abv_a_mul_r0_and_s0_le_one {C a : ℕ} (ha : 1 ≤ a) (j : ℕ) (v : FinPlace (K0 C a j)) :
    v.abv ((a : K0 C a j) * r0 C a j) ≤ 1 ∧ v.abv ((a : K0 C a j) * s0 C a j) ≤ 1 := by
  have ha_ne : (a : K0 C a j) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : (a : K0 C a j) * r0 C a j + (a : K0 C a j) * s0 C a j = s50 C a j * (C : K0 C a j) := by
    calc _ = (a : K0 C a j) * (r0 C a j + s0 C a j) := by ring
      _ = (a : K0 C a j) * (s50 C a j * (C : K0 C a j) / (a : K0 C a j)) := by rw [r0_add_s0 ha j]
      _ = s50 C a j * (C : K0 C a j) := mul_div_cancel₀ _ ha_ne
  have hprod : ((a : K0 C a j) * r0 C a j) * ((a : K0 C a j) * s0 C a j) =
      -(etaZ j : K0 C a j) * (a : K0 C a j) ^ 2 := by
    calc _ = (a : K0 C a j) ^ 2 * (r0 C a j * s0 C a j) := by ring
      _ = -(etaZ j : K0 C a j) * (a : K0 C a j) ^ 2 := by rw [r0_mul_s0 ha j]; ring
  have hB1 : v.abv (s50 C a j * (C : K0 C a j)) ≤ 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.abv.nonneg _) (abv_s50_le_one C a j v)).trans
      (v.abv_le_one (C : 𝓞 (K0 C a j)))
  have hC1 : v.abv ((etaZ j : K0 C a j) * (a : K0 C a j) ^ 2) ≤ 1 := by
    rw [map_mul, map_pow]
    have heta : v.abv (etaZ j : K0 C a j) = 1 := by unfold etaZ; split_ifs <;> simp
    rw [heta, one_mul]
    exact pow_le_one₀ (v.abv.nonneg _) (v.abv_le_one (a : 𝓞 (K0 C a j)))
  have hquad : ∀ t : K0 C a j,
      t ^ 2 = (s50 C a j * (C : K0 C a j)) * t + (etaZ j : K0 C a j) * (a : K0 C a j) ^ 2 →
      v.abv t ≤ 1 := fun t ht => by
    by_contra hgt; push Not at hgt
    have hsq : v.abv t ^ 2 ≤ max (v.abv t) 1 := by
      rw [← map_pow, ht]
      refine (v.isNonarchimedean _ _).trans (max_le ?_ (hC1.trans (le_max_right _ _)))
      rw [map_mul]
      exact (mul_le_of_le_one_left (v.abv.nonneg _) hB1).trans (le_max_left _ _)
    rw [max_eq_left hgt.le] at hsq
    nlinarith
  refine ⟨hquad _ (by linear_combination ((a : K0 C a j) * r0 C a j) * hsum - hprod),
          hquad _ (by linear_combination ((a : K0 C a j) * s0 C a j) * hsum - hprod)⟩

lemma abv_r0_eq_one_of_not_dvd {C a : ℕ} (ha : 1 ≤ a) (j : ℕ) {v : FinPlace (K0 C a j)}
    (hnd : ¬ v.resPrime.val ∣ a) : v.abv (r0 C a j) = 1 ∧ v.abv (s0 C a j) = 1 := by
  have ha1 : v.abv (a : K0 C a j) = 1 := abv_natCast_eq_one_of_not_dvd v hnd
  obtain ⟨hr, hs⟩ := abv_a_mul_r0_and_s0_le_one (C := C) ha j v
  rw [map_mul, ha1, one_mul] at hr hs
  have hprod : v.abv (r0 C a j) * v.abv (s0 C a j) = 1 := by
    rw [← map_mul, r0_mul_s0 ha j, v.abv.map_neg]
    unfold etaZ; split_ifs <;> simp
  exact ⟨by nlinarith [v.abv.nonneg (r0 C a j), v.abv.nonneg (s0 C a j)],
         by nlinarith [v.abv.nonneg (r0 C a j), v.abv.nonneg (s0 C a j)]⟩

lemma abv_uSgn_bounds {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ) (sgn : Bool)
    (v : FinPlace (K0 C a j)) :
    (v.resPrime.val : ℝ) ^ (-((padicValNat v.resPrime.val a : ℝ) / 6)) ≤ v.abv (uSgn C a j sgn) ∧
    v.abv (uSgn C a j sgn) ≤ (v.resPrime.val : ℝ) ^ ((padicValNat v.resPrime.val a : ℝ) / 6) := by
  have hp_pos : (0 : ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.property.pos
  set p : ℝ := (v.resPrime.val : ℝ)
  set e : ℕ := padicValNat v.resPrime.val a
  have ha_abv : v.abv (a : K0 C a j) = p ^ (-(e : ℤ)) :=
    abv_natCast_eq_padicVal v (by omega)
  obtain ⟨hr_le, hs_le⟩ := abv_a_mul_r0_and_s0_le_one (C := C) ha j v
  rw [map_mul, ha_abv] at hr_le hs_le
  have hr_hi : v.abv (r0 C a j) ≤ p ^ (e : ℤ) := by
    have hpos : 0 < p ^ (-(e : ℤ)) := zpow_pos hp_pos _
    have hmul := mul_le_mul_of_nonneg_left hr_le (zpow_pos hp_pos (e : ℤ)).le
    rw [← mul_assoc, ← zpow_add₀ hp_pos.ne', add_neg_cancel, zpow_zero, one_mul, mul_one] at hmul
    exact hmul
  have hs_hi : v.abv (s0 C a j) ≤ p ^ (e : ℤ) := by
    have hmul := mul_le_mul_of_nonneg_left hs_le (zpow_pos hp_pos (e : ℤ)).le
    rw [← mul_assoc, ← zpow_add₀ hp_pos.ne', add_neg_cancel, zpow_zero, one_mul, mul_one] at hmul
    exact hmul
  have hprod : v.abv (r0 C a j) * v.abv (s0 C a j) = 1 := by
    rw [← map_mul, r0_mul_s0 ha j, v.abv.map_neg]
    unfold etaZ; split_ifs <;> simp
  have hx_eq : v.abv (x0 C a j) = v.abv (s0 C a j) := by
    unfold x0; rw [map_div₀, map_pow, abv_phi0_eq_one, one_pow, one_div]
    exact inv_eq_of_mul_eq_one_right hprod
  have hu6_eq : v.abv (uSgn C a j sgn) ^ 6 = v.abv (s0 C a j) := by
    rw [← map_pow, uSgn_pow_six hC ha j sgn, hx_eq]
  have hs_lo : p ^ (-(e : ℤ)) ≤ v.abv (s0 C a j) := by
    have hmul := mul_le_mul_of_nonneg_right hr_hi (v.abv.nonneg (s0 C a j))
    rw [hprod] at hmul
    have h2 := mul_le_mul_of_nonneg_left hmul (zpow_pos hp_pos (-(e : ℤ))).le
    rw [mul_one, ← mul_assoc, ← zpow_add₀ hp_pos.ne', neg_add_cancel, zpow_zero, one_mul] at h2
    exact h2
  have hpow6_hi : (p ^ ((e : ℝ) / 6)) ^ 6 = p ^ (e : ℤ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, ← Real.rpow_intCast]
    congr 1; simp only [Int.cast_natCast, Nat.cast_ofNat]; ring
  have hpow6_lo : (p ^ (-((e : ℝ) / 6))) ^ 6 = p ^ (-(e : ℤ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, ← Real.rpow_intCast]
    congr 1; simp only [Int.cast_neg, Int.cast_natCast, Nat.cast_ofNat]; ring
  constructor
  · by_contra hlt; push Not at hlt
    have h6 := pow_lt_pow_left₀ hlt (v.abv.nonneg _) (by norm_num : 6 ≠ 0)
    rw [hu6_eq, hpow6_lo] at h6; linarith
  · by_contra hgt; push Not at hgt
    have h6 := pow_lt_pow_left₀ hgt (Real.rpow_nonneg hp_pos.le _) (by norm_num : 6 ≠ 0)
    rw [hu6_eq, hpow6_hi] at h6; linarith

lemma abv_uSgn_eq_one_of_not_dvd {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ) (sgn : Bool)
    {v : FinPlace (K0 C a j)} (hnd : ¬ v.resPrime.val ∣ a) : v.abv (uSgn C a j sgn) = 1 := by
  obtain ⟨hlo, hhi⟩ := abv_uSgn_bounds hC ha j sgn v
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  rw [padicValNat.eq_zero_of_not_dvd hnd] at hlo hhi
  simp only [Nat.cast_zero, zero_div, neg_zero, Real.rpow_zero] at hlo hhi
  exact le_antisymm hhi hlo

lemma log_nat_eq_sum_primeFactors {m : ℕ} (hm : m ≠ 0) :
    Real.log (m : ℝ) = ∑ q ∈ m.primeFactors, (padicValNat q m : ℝ) * Real.log (q : ℝ) := by
  have hfac := Nat.prod_factorization_pow_eq_self hm
  have hprod_nat : ∏ q ∈ m.primeFactors, q ^ padicValNat q m = m := by
    calc ∏ q ∈ m.primeFactors, q ^ padicValNat q m
        = ∏ q ∈ m.factorization.support, q ^ (m.factorization q) := by
            rw [Nat.support_factorization]
            refine Finset.prod_congr rfl fun q hq => ?_
            rw [Nat.factorization_def m (Nat.prime_of_mem_primeFactors hq)]
      _ = m := hfac
  have hprod_real : (m : ℝ) = ∏ q ∈ m.primeFactors, (q : ℝ) ^ padicValNat q m := by
    exact_mod_cast hprod_nat.symm
  rw [hprod_real, Real.log_prod (fun q hq =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero))]
  refine Finset.sum_congr rfl fun q _ => by rw [Real.log_pow]

/-- **Global Hexagonal Height Bound** for `markP C a j sgn` (uniform in `sgn : Bool`,
valid for ALL `C ≥ 1, a ≥ 1, j ≥ 1`, both `Δ > 0` and `Δ < 0`):
`hHex (markP C a j sgn) ≤ (j / 12) * log φ + (1 / 6) * log a + (1 / 6) * log (R_C C) + 1`. -/
theorem hHex_markP_le {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ) (sgn : Bool) :
    hHex (markP C a j sgn) ≤
      ((j : ℝ) / 12) * Real.log phiR + (1 / 6 : ℝ) * Real.log (a : ℝ) +
        (1 / 6 : ℝ) * Real.log (R_C C) + 1 := by
  unfold hHex hMetric
  -- Part 1: Finite places bound `≤ (1/6) log a`.
  have hfin_le :
      (∑ᶠ v : FinPlace (K0 C a j),
        v.place.weight * Real.log (max (v.abv (markP C a j sgn 0)) (v.abv (markP C a j sgn 1)))) ≤
      (1 / 6 : ℝ) * Real.log (a : ℝ) := by
    let Va : Finset (FinPlace (K0 C a j)) := a.primeFactors.biUnion (fun q => pPlaces (K0 C a j) q)
    have hpt_le : ∀ v : FinPlace (K0 C a j),
        v.place.weight * Real.log (max (v.abv (markP C a j sgn 0)) (v.abv (markP C a j sgn 1))) ≤
        if v.resPrime.val ∣ a then
          v.place.weight * (((padicValNat v.resPrime.val a : ℝ) / 6) * Real.log v.resPrime.val)
        else 0 := by
      intro v
      have hp_pos : (0 : ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.property.pos
      have hp1 : (1 : ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.property.one_le
      have hmax_pos : 0 < max (v.abv (markP C a j sgn 0)) (v.abv (markP C a j sgn 1)) :=
        max_abv_pos_of_ne_zero v (markP_ne_zero C a j sgn)
      have hζ1 : v.abv (zeta0 C a j) = 1 := abv_zeta0_eq_one C a j v
      have hU_le := (abv_uSgn_bounds hC ha j sgn v).2
      have hpow_ge1 : (1 : ℝ) ≤ (v.resPrime.val : ℝ) ^ ((padicValNat v.resPrime.val a : ℝ) / 6) :=
        Real.one_le_rpow hp1 (by positivity)
      have hP0_le : v.abv (markP C a j sgn 0) ≤
          (v.resPrime.val : ℝ) ^ ((padicValNat v.resPrime.val a : ℝ) / 6) := by
        simp only [markP, Matrix.cons_val_zero, sub_eq_add_neg]
        refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
        · rw [map_one]; exact hpow_ge1
        · rw [v.abv.map_neg]; exact hU_le
      have hP1_le : v.abv (markP C a j sgn 1) ≤
          (v.resPrime.val : ℝ) ^ ((padicValNat v.resPrime.val a : ℝ) / 6) := by
        simp only [markP, Matrix.cons_val_one, sub_eq_add_neg]
        refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
        · rw [hζ1]; exact hpow_ge1
        · rw [v.abv.map_neg, map_mul, map_pow, hζ1, one_pow, one_mul]; exact hU_le
      have hlog_le : Real.log (max (v.abv (markP C a j sgn 0)) (v.abv (markP C a j sgn 1))) ≤
          ((padicValNat v.resPrime.val a : ℝ) / 6) * Real.log v.resPrime.val := by
        calc Real.log (max (v.abv (markP C a j sgn 0)) (v.abv (markP C a j sgn 1)))
            ≤ Real.log ((v.resPrime.val : ℝ) ^ ((padicValNat v.resPrime.val a : ℝ) / 6)) :=
              Real.log_le_log hmax_pos (max_le hP0_le hP1_le)
          _ = ((padicValNat v.resPrime.val a : ℝ) / 6) * Real.log v.resPrime.val :=
              Real.log_rpow hp_pos _
      by_cases hdiv : v.resPrime.val ∣ a
      · rw [ite_eq_left hdiv]
        exact mul_le_mul_of_nonneg_left hlog_le v.place.weight_pos.le
      · rw [ite_eq_right hdiv]
        have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
        rw [padicValNat.eq_zero_of_not_dvd hdiv] at hlog_le
        simp only [Nat.cast_zero, zero_div, zero_mul] at hlog_le
        exact mul_nonpos_of_nonneg_of_nonpos v.place.weight_pos.le hlog_le
    have hsupp_rhs : Function.HasFiniteSupport (fun v : FinPlace (K0 C a j) =>
        if v.resPrime.val ∣ a then
          v.place.weight * (((padicValNat v.resPrime.val a : ℝ) / 6) * Real.log v.resPrime.val)
        else 0) := by
      refine Va.finite_toSet.subset fun v hv => ?_
      simp only [Function.mem_support, ne_eq] at hv
      have hdiv : v.resPrime.val ∣ a := by by_contra hnd; exact hv (ite_eq_right hnd)
      simp only [Finset.mem_coe, Va, Finset.mem_biUnion, mem_pPlaces]
      exact ⟨v.resPrime.val, Nat.mem_primeFactors.mpr ⟨v.resPrime.property, hdiv, by omega⟩, rfl⟩
    have hsum_le := finsum_le_finsum (hasFiniteSupport_fin_log_max (markP_ne_zero C a j sgn))
      hsupp_rhs hpt_le
    refine hsum_le.trans (le_of_eq ?_)
    rw [finsum_eq_sum_of_support_subset _ (s := Va)]
    · rw [Finset.sum_biUnion]
      · rw [log_nat_eq_sum_primeFactors (by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        have : Fact q.Prime := ⟨hqp⟩
        have hqd : q ∣ a := Nat.dvd_of_mem_primeFactors hq
        have hinner : ∑ v ∈ pPlaces (K0 C a j) q,
            (if v.resPrime.val ∣ a then
              v.place.weight * (((padicValNat v.resPrime.val a : ℝ) / 6) * Real.log v.resPrime.val)
            else 0) =
            (∑ v ∈ pPlaces (K0 C a j) q, v.place.weight) *
              (((padicValNat q a : ℝ) / 6) * Real.log q) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [mem_pPlaces.mp hv, ite_eq_left hqd]
        rw [hinner, sum_weight_pPlaces, one_mul]; ring
      · intro q₁ _ q₂ _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        exact hne ((mem_pPlaces.mp hv₁).symm.trans (mem_pPlaces.mp hv₂))
    · intro v hv
      simp only [Function.mem_support, ne_eq] at hv
      have hdiv : v.resPrime.val ∣ a := by by_contra hnd; exact hv (ite_eq_right hnd)
      exact Finset.mem_biUnion.mpr
        ⟨v.resPrime.val, Nat.mem_primeFactors.mpr ⟨v.resPrime.property, hdiv, by omega⟩,
          mem_pPlaces.mpr rfl⟩
  -- Part 2: Archimedean average via pairing `σ` with `σ ∘ γ_5` (`γ_5(√5) = -√5`).
  obtain ⟨γ, hγ⟩ := exists_aut_neg_s50 hC ha j
  have hR_gt1 : 1 < R_C C := one_lt_R_C hC
  have hR_pos : 0 < R_C C := R_C_pos hC
  have hphij_ge1 : (1 : ℝ) ≤ phiR ^ j := one_le_pow₀ one_lt_phiR.le
  have hpair : ∀ σ : K0 C a j →+* ℂ,
      (1 / 2 : ℝ) * Real.log (metricNormSq hexMat (fun i => σ (markP C a j sgn i))) +
      (1 / 2 : ℝ) * Real.log (metricNormSq hexMat (fun i => (σ.comp γ.toRingHom) (markP C a j sgn i))) ≤
      (1 / 2 : ℝ) * Real.log 12 + ((j : ℝ) / 6) * Real.log phiR + (1 / 3 : ℝ) * Real.log (R_C C) := by
    intro σ
    have heval : ∀ τ : K0 C a j →+* ℂ,
        metricNormSq hexMat (fun i => τ (markP C a j sgn i)) =
          Real.sqrt 3 * (1 + ‖τ (uSgn C a j sgn)‖ ^ 2) := fun τ => by
      have hvec : (fun i : Fin 2 => τ (markP C a j sgn i)) =
          ![1 - τ (uSgn C a j sgn), τ (zeta0 C a j) - τ (zeta0 C a j) ^ 2 * τ (uSgn C a j sgn)] := by
        funext i; fin_cases i <;> simp [markP]
      have hζ : τ (zeta0 C a j) ^ 2 + τ (zeta0 C a j) + 1 = 0 := by
        have := congrArg τ (zeta0_sq_add C a j); simpa using this
      rw [hvec]; exact hexNormSq_mark_embed hζ
    have hu_sq_eq : ∀ τ : K0 C a j →+* ℂ, ‖τ (uSgn C a j sgn)‖ ^ 2 = ‖τ (x0 C a j)‖ ^ (1 / 3 : ℝ) := fun τ => by
      have h6 : (‖τ (uSgn C a j sgn)‖ ^ 2) ^ 3 = ‖τ (x0 C a j)‖ := by
        rw [← pow_mul, ← norm_pow, ← map_pow, uSgn_pow_six hC ha j sgn]
      have hx_pos : 0 < ‖τ (x0 C a j)‖ :=
        norm_pos_iff.mpr ((map_ne_zero_iff τ τ.injective).mpr (x0_ne_zero ha j))
      have hpow3 : (‖τ (x0 C a j)‖ ^ (1 / 3 : ℝ)) ^ 3 = ‖τ (x0 C a j)‖ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
      have hfac : (‖τ (uSgn C a j sgn)‖ ^ 2 - ‖τ (x0 C a j)‖ ^ (1 / 3 : ℝ)) *
          ((‖τ (uSgn C a j sgn)‖ ^ 2) ^ 2 +
            ‖τ (uSgn C a j sgn)‖ ^ 2 * ‖τ (x0 C a j)‖ ^ (1 / 3 : ℝ) +
            (‖τ (x0 C a j)‖ ^ (1 / 3 : ℝ)) ^ 2) = 0 := by
        linear_combination h6 - hpow3
      rcases mul_eq_zero.mp hfac with h0 | hpos
      · exact sub_eq_zero.mp h0
      · exfalso
        have ha_nn : 0 ≤ ‖τ (uSgn C a j sgn)‖ ^ 2 := sq_nonneg _
        have hb_pos : 0 < ‖τ (x0 C a j)‖ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hx_pos _
        nlinarith
    have hbound_pos : ∀ τ : K0 C a j →+* ℂ, τ (s50 C a j) = sqrt5C →
        1 + ‖τ (uSgn C a j sgn)‖ ^ 2 ≤ 2 * (phiR ^ j * R_C C) ^ (1 / 3 : ℝ) := fun τ hτ => by
      rw [hu_sq_eq τ]
      have hx_le := ((norm_embed_x0_bounds hC ha j τ).1 hτ).2
      have h1 : ‖τ (x0 C a j)‖ ^ (1 / 3 : ℝ) ≤ (phiR ^ j * R_C C) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) hx_le (by norm_num)
      have h2 : (1 : ℝ) ≤ (phiR ^ j * R_C C) ^ (1 / 3 : ℝ) :=
        Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hphij_ge1 hR_gt1.le) (by norm_num)
      linarith
    have hbound_neg : ∀ τ : K0 C a j →+* ℂ, τ (s50 C a j) = -sqrt5C →
        1 + ‖τ (uSgn C a j sgn)‖ ^ 2 ≤ 2 * (R_C C) ^ (1 / 3 : ℝ) := fun τ hτ => by
      rw [hu_sq_eq τ]
      have hx_le : ‖τ (x0 C a j)‖ ≤ R_C C :=
        ((norm_embed_x0_bounds hC ha j τ).2 hτ).trans (div_le_self hR_pos.le hphij_ge1)
      have h1 : ‖τ (x0 C a j)‖ ^ (1 / 3 : ℝ) ≤ (R_C C) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) hx_le (by norm_num)
      have h2 : (1 : ℝ) ≤ (R_C C) ^ (1 / 3 : ℝ) := Real.one_le_rpow hR_gt1.le (by norm_num)
      linarith
    have hprod_le :
        (1 + ‖σ (uSgn C a j sgn)‖ ^ 2) * (1 + ‖(σ.comp γ.toRingHom) (uSgn C a j sgn)‖ ^ 2) ≤
          4 * (phiR ^ j) ^ (1 / 3 : ℝ) * (R_C C) ^ (2 / 3 : ℝ) := by
      have hsplit : (phiR ^ j * R_C C) ^ (1 / 3 : ℝ) * (R_C C) ^ (1 / 3 : ℝ) =
          (phiR ^ j) ^ (1 / 3 : ℝ) * (R_C C) ^ (2 / 3 : ℝ) := by
        rw [Real.mul_rpow (pow_nonneg phiR_pos.le j) hR_pos.le, mul_assoc,
          ← Real.rpow_add hR_pos]
        norm_num
      rcases embed_s50_cases C a j σ with hs | hs
      · have hs' : (σ.comp γ.toRingHom) (s50 C a j) = -sqrt5C := by simp [hγ, hs]
        calc _ ≤ (2 * (phiR ^ j * R_C C) ^ (1 / 3 : ℝ)) * (2 * (R_C C) ^ (1 / 3 : ℝ)) :=
              mul_le_mul (hbound_pos σ hs) (hbound_neg _ hs') (by positivity) (by positivity)
          _ = 4 * ((phiR ^ j * R_C C) ^ (1 / 3 : ℝ) * (R_C C) ^ (1 / 3 : ℝ)) := by ring
          _ = 4 * (phiR ^ j) ^ (1 / 3 : ℝ) * (R_C C) ^ (2 / 3 : ℝ) := by rw [hsplit]; ring
      · have hs' : (σ.comp γ.toRingHom) (s50 C a j) = sqrt5C := by simp [hγ, hs]
        calc _ ≤ (2 * (R_C C) ^ (1 / 3 : ℝ)) * (2 * (phiR ^ j * R_C C) ^ (1 / 3 : ℝ)) :=
              mul_le_mul (hbound_neg σ hs) (hbound_pos _ hs') (by positivity) (by positivity)
          _ = 4 * ((phiR ^ j * R_C C) ^ (1 / 3 : ℝ) * (R_C C) ^ (1 / 3 : ℝ)) := by ring
          _ = 4 * (phiR ^ j) ^ (1 / 3 : ℝ) * (R_C C) ^ (2 / 3 : ℝ) := by rw [hsplit]; ring
    rw [heval σ, heval (σ.comp γ.toRingHom)]
    have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hp1 : 0 < Real.sqrt 3 * (1 + ‖σ (uSgn C a j sgn)‖ ^ 2) := by positivity
    have hp2 : 0 < Real.sqrt 3 * (1 + ‖(σ.comp γ.toRingHom) (uSgn C a j sgn)‖ ^ 2) := by positivity
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hmul_le :
        (Real.sqrt 3 * (1 + ‖σ (uSgn C a j sgn)‖ ^ 2)) *
        (Real.sqrt 3 * (1 + ‖(σ.comp γ.toRingHom) (uSgn C a j sgn)‖ ^ 2)) ≤
          12 * (phiR ^ j) ^ (1 / 3 : ℝ) * (R_C C) ^ (2 / 3 : ℝ) := by
      calc _ = (Real.sqrt 3 * Real.sqrt 3) *
              ((1 + ‖σ (uSgn C a j sgn)‖ ^ 2) * (1 + ‖(σ.comp γ.toRingHom) (uSgn C a j sgn)‖ ^ 2)) := by ring
        _ ≤ 3 * (4 * (phiR ^ j) ^ (1 / 3 : ℝ) * (R_C C) ^ (2 / 3 : ℝ)) := by
              rw [hsq3]; exact mul_le_mul_of_nonneg_left hprod_le (by norm_num)
        _ = 12 * (phiR ^ j) ^ (1 / 3 : ℝ) * (R_C C) ^ (2 / 3 : ℝ) := by ring
    have hlog := Real.log_le_log (mul_pos hp1 hp2) hmul_le
    rw [Real.log_mul hp1.ne' hp2.ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hR_pos _).ne',
      Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (pow_pos phiR_pos j) _).ne',
      Real.log_rpow (pow_pos phiR_pos j), Real.log_pow, Real.log_rpow hR_pos] at hlog
    linarith
  have hbij : (𝔼 σ : K0 C a j →+* ℂ, (1 / 2 : ℝ) * Real.log (metricNormSq hexMat (fun i => σ (markP C a j sgn i)))) =
      𝔼 σ : K0 C a j →+* ℂ, (1 / 2 : ℝ) * Real.log (metricNormSq hexMat (fun i => (σ.comp γ.toRingHom) (markP C a j sgn i))) := by
    let e : (K0 C a j →+* ℂ) ≃ (K0 C a j →+* ℂ) :=
      { toFun := fun σ => σ.comp γ.toRingHom
        invFun := fun σ => σ.comp γ.symm.toRingHom
        left_inv := fun σ => by ext y; simp
        right_inv := fun σ => by ext y; simp }
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
    congr 1; exact (Equiv.sum_comp e _).symm
  have harch_le :
      (𝔼 σ : K0 C a j →+* ℂ, (1 / 2 : ℝ) * Real.log (metricNormSq hexMat (fun i => σ (markP C a j sgn i)))) ≤
        (1 / 4 : ℝ) * Real.log 12 + ((j : ℝ) / 12) * Real.log phiR + (1 / 6 : ℝ) * Real.log (R_C C) := by
    have h2 : 2 * (𝔼 σ : K0 C a j →+* ℂ, (1 / 2 : ℝ) * Real.log (metricNormSq hexMat (fun i => σ (markP C a j sgn i)))) ≤
        2 * ((1 / 4 : ℝ) * Real.log 12 + ((j : ℝ) / 12) * Real.log phiR + (1 / 6 : ℝ) * Real.log (R_C C)) := by
      calc _ = (𝔼 σ : K0 C a j →+* ℂ, (1 / 2 : ℝ) * Real.log (metricNormSq hexMat (fun i => σ (markP C a j sgn i)))) +
            (𝔼 σ : K0 C a j →+* ℂ, (1 / 2 : ℝ) * Real.log (metricNormSq hexMat (fun i => (σ.comp γ.toRingHom) (markP C a j sgn i)))) := by
              rw [← hbij]; ring
        _ = 𝔼 σ : K0 C a j →+* ℂ,
              ((1 / 2 : ℝ) * Real.log (metricNormSq hexMat (fun i => σ (markP C a j sgn i))) +
               (1 / 2 : ℝ) * Real.log (metricNormSq hexMat (fun i => (σ.comp γ.toRingHom) (markP C a j sgn i)))) :=
              (Finset.expect_add_distrib ..).symm
        _ ≤ 𝔼 _σ : K0 C a j →+* ℂ,
              ((1 / 2 : ℝ) * Real.log 12 + ((j : ℝ) / 6) * Real.log phiR + (1 / 3 : ℝ) * Real.log (R_C C)) :=
              Finset.expect_le_expect fun σ _ => hpair σ
        _ = 2 * ((1 / 4 : ℝ) * Real.log 12 + ((j : ℝ) / 12) * Real.log phiR + (1 / 6 : ℝ) * Real.log (R_C C)) := by
              rw [Finset.expect_const (Finset.univ_nonempty (α := K0 C a j →+* ℂ))]; ring
    linarith
  have hlog12 : (1 / 4 : ℝ) * Real.log 12 < 1 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he4 : (12 : ℝ) < Real.exp 4 := by
      rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      have h16 : (2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
      linarith [show (12 : ℝ) < (2 : ℝ) ^ 4 by norm_num]
    have hlog := Real.log_lt_log (by norm_num) he4
    rw [Real.log_exp] at hlog; linarith
  linarith

/-! ### Product-Formula Lower Bound on `Z_one_sub_x0` -/

/-- Total non-archimedean zero mass of `1 - x₀`:
`Z(1 - x₀) = ∑_{v fin, |1 - x₀|_v < 1} n_v (-log |1 - x₀|_v)`. -/
def Z_one_sub_x0 (C a j : ℕ) : ℝ :=
  ∑ᶠ v : FinPlace (K0 C a j),
    if v.abv (1 - x0 C a j) < 1 then v.place.weight * (-Real.log (v.abv (1 - x0 C a j))) else 0

lemma hasFiniteSupport_Z_one_sub_x0 {C a j : ℕ} (hne : 1 - x0 C a j ≠ 0) :
    Function.HasFiniteSupport (fun v : FinPlace (K0 C a j) =>
      if v.abv (1 - x0 C a j) < 1 then v.place.weight * (-Real.log (v.abv (1 - x0 C a j))) else 0) := by
  refine ((Place.hasFiniteMulSupport hne).preimage Place.fin_injective.injOn).subset fun v hv => ?_
  simp only [Function.mem_support, ne_eq] at hv
  intro h1
  change v.abv (1 - x0 C a j) = 1 at h1
  exact hv (by simp [h1])

/-- **Product-Formula Lower Bound on `Z(1 - x₀)` (losing ZERO `log a`!):**
whenever `2 * R_C C ≤ phiR ^ j` and `1 - x₀ ≠ 0`,
`Z(1 - x₀) ≥ (j / 2) * log φ - (1 / 2) * log (4 * R_C C)`. -/
theorem Z_one_sub_x0_ge {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ)
    (hne : 1 - x0 C a j ≠ 0) (hlarge : 2 * R_C C ≤ phiR ^ j) :
    ((j : ℝ) / 2) * Real.log phiR - (1 / 2 : ℝ) * Real.log (4 * R_C C) ≤ Z_one_sub_x0 C a j := by
  -- Step 1: Product formula gives `𝔼 σ, log ‖σ (1 - x₀)‖ = ∑ᶠ v fin, -n_v log |1 - x₀|_v ≤ Z(1 - x₀)`.
  set d : K0 C a j := 1 - x0 C a j
  have hsupp_fin : Function.HasFiniteSupport (fun v : FinPlace (K0 C a j) =>
      v.place.weight * Real.log (v.abv d)) := by
    refine ((Place.hasFiniteMulSupport hne).preimage Place.fin_injective.injOn).subset fun v hv => ?_
    simp only [Function.mem_support, ne_eq] at hv
    intro h1; change v.abv d = 1 at h1; exact hv (by rw [h1, Real.log_one, mul_zero])
  have hprod : (𝔼 σ : K0 C a j →+* ℂ, Real.log ‖σ d‖) +
      ∑ᶠ v : FinPlace (K0 C a j), v.place.weight * Real.log (v.abv d) = 0 := by
    have hinf_eq : (𝔼 σ : K0 C a j →+* ℂ, Real.log ‖σ d‖) =
        ∑ᶠ v : Place (K0 C a j), if v.base = none then v.weight * Real.log (v.abv d) else 0 := by
      have h := Emb.expect_place (K := K0 C a j) none (fun v => Real.log (v.abv d))
      rw [← h]; rfl
    have hsupp_all : Function.HasFiniteSupport (fun v : Place (K0 C a j) =>
        v.weight * Real.log (v.abv d)) := by
      refine (Place.hasFiniteMulSupport hne).subset fun v hv => ?_
      simp only [Function.mem_support, ne_eq] at hv
      intro h1; change v.abv d = 1 at h1; exact hv (by rw [h1, Real.log_one, mul_zero])
    have hfin_eq : (∑ᶠ v : FinPlace (K0 C a j), v.place.weight * Real.log (v.abv d)) =
        ∑ᶠ v : Place (K0 C a j), if v.base ≠ none then v.weight * Real.log (v.abv d) else 0 := by
      have hsub : Function.HasFiniteSupport
          (fun v : Place (K0 C a j) => if v.base ≠ none then v.weight * Real.log (v.abv d) else 0) :=
        hsupp_all.subset fun v hv => by
          simp only [Function.mem_support, ne_eq] at hv ⊢; intro h0; exact hv (by simp [h0])
      rw [Place.finsum_split hsub]
      have hinf0 : (∑ w : InfinitePlace (K0 C a j),
          if (Place.inf w).base ≠ none then (Place.inf w).weight * Real.log ((Place.inf w).abv d) else 0) = 0 := by
        simp
      rw [hinf0, zero_add]; exact finsum_congr fun v => by simp
    have hsupp1 : Function.HasFiniteSupport
        (fun v : Place (K0 C a j) => if v.base = none then v.weight * Real.log (v.abv d) else 0) :=
      hsupp_all.subset fun v hv => by
        simp only [Function.mem_support, ne_eq] at hv ⊢; intro h0; exact hv (by simp [h0])
    have hsupp2 : Function.HasFiniteSupport
        (fun v : Place (K0 C a j) => if v.base ≠ none then v.weight * Real.log (v.abv d) else 0) :=
      hsupp_all.subset fun v hv => by
        simp only [Function.mem_support, ne_eq] at hv ⊢; intro h0; exact hv (by simp [h0])
    rw [hinf_eq, hfin_eq, ← finsum_add_distrib hsupp1 hsupp2]
    calc _ = ∑ᶠ v : Place (K0 C a j), v.weight * Real.log (v.abv d) :=
            finsum_congr fun v => by by_cases h : v.base = none <;> simp [h]
      _ = 0 := Place.product_formula d
  have hZ_ge_arch : (𝔼 σ : K0 C a j →+* ℂ, Real.log ‖σ d‖) ≤ Z_one_sub_x0 C a j := by
    have hneg_eq : (𝔼 σ : K0 C a j →+* ℂ, Real.log ‖σ d‖) =
        ∑ᶠ v : FinPlace (K0 C a j), -(v.place.weight * Real.log (v.abv d)) := by
      rw [finsum_neg_distrib]; linarith
    rw [hneg_eq]
    refine finsum_le_finsum hsupp_fin.neg (hasFiniteSupport_Z_one_sub_x0 hne) fun v => ?_
    by_cases hlt : v.abv d < 1
    · rw [ite_eq_left hlt]; ring_nf; exact le_rfl
    · rw [ite_eq_right hlt]; push Not at hlt
      have hlog : 0 ≤ Real.log (v.abv d) := Real.log_nonneg hlt
      have hmul : 0 ≤ v.place.weight * Real.log (v.abv d) := mul_nonneg v.place.weight_pos.le hlog
      linarith
  -- Step 2: Pair `σ` with `σ ∘ γ_5` (`γ_5(√5) = -√5`).
  obtain ⟨γ, hγ⟩ := exists_aut_neg_s50 hC ha j
  have hR_pos : 0 < R_C C := R_C_pos hC
  have hpair : ∀ σ : K0 C a j →+* ℂ,
      (j : ℝ) * Real.log phiR - Real.log (4 * R_C C) ≤
        Real.log ‖σ d‖ + Real.log ‖(σ.comp γ.toRingHom) d‖ := by
    intro σ
    have hpos_emb : ∀ τ : K0 C a j →+* ℂ, τ (s50 C a j) = sqrt5C →
        phiR ^ j / (2 * R_C C) ≤ ‖τ d‖ := fun τ hτ => by
      have hx_lo : phiR ^ j / R_C C ≤ ‖τ (x0 C a j)‖ := ((norm_embed_x0_bounds hC ha j τ).1 hτ).1
      have h2_le : (2 : ℝ) ≤ phiR ^ j / R_C C := (le_div_iff₀ hR_pos).mpr (by linarith)
      have hsub : ‖τ (x0 C a j)‖ - 1 ≤ ‖τ d‖ := by
        have htri : ‖τ (x0 C a j)‖ ≤ ‖τ d‖ + 1 := by
          have heq : τ (x0 C a j) = 1 - τ d := by dsimp [d]; rw [map_sub, map_one]; ring
          calc ‖τ (x0 C a j)‖ = ‖1 - τ d‖ := by rw [heq]
            _ ≤ ‖(1 : ℂ)‖ + ‖τ d‖ := norm_sub_le _ _
            _ = ‖τ d‖ + 1 := by rw [norm_one]; ring
        linarith
      have hhalf : phiR ^ j / (2 * R_C C) ≤ phiR ^ j / R_C C - 1 := by
        have h1 : phiR ^ j / R_C C = 2 * (phiR ^ j / (2 * R_C C)) := by field_simp [hR_pos.ne']
        linarith
      linarith
    have hneg_emb : ∀ τ : K0 C a j →+* ℂ, τ (s50 C a j) = -sqrt5C →
        (1 / 2 : ℝ) ≤ ‖τ d‖ := fun τ hτ => by
      have hx_hi : ‖τ (x0 C a j)‖ ≤ R_C C / phiR ^ j := (norm_embed_x0_bounds hC ha j τ).2 hτ
      have hhalf : R_C C / phiR ^ j ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (pow_pos phiR_pos j) (by norm_num)]; linarith
      have htri : (1 : ℝ) ≤ ‖τ d‖ + ‖τ (x0 C a j)‖ := by
        have heq : (1 : ℂ) = τ d + τ (x0 C a j) := by dsimp [d]; rw [map_sub, map_one]; ring
        calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
          _ = ‖τ d + τ (x0 C a j)‖ := by rw [← heq]
          _ ≤ ‖τ d‖ + ‖τ (x0 C a j)‖ := norm_add_le _ _
      linarith
    have hprod_ge : phiR ^ j / (4 * R_C C) ≤ ‖σ d‖ * ‖(σ.comp γ.toRingHom) d‖ := by
      rcases embed_s50_cases C a j σ with hs | hs
      · have hs' : (σ.comp γ.toRingHom) (s50 C a j) = -sqrt5C := by simp [hγ, hs]
        calc phiR ^ j / (4 * R_C C)
            = (phiR ^ j / (2 * R_C C)) * (1 / 2) := by ring
          _ ≤ ‖σ d‖ * ‖(σ.comp γ.toRingHom) d‖ :=
              mul_le_mul (hpos_emb σ hs) (hneg_emb _ hs') (by norm_num) (norm_nonneg _)
      · have hs' : (σ.comp γ.toRingHom) (s50 C a j) = sqrt5C := by simp [hγ, hs]
        calc phiR ^ j / (4 * R_C C)
            = (1 / 2) * (phiR ^ j / (2 * R_C C)) := by ring
          _ ≤ ‖σ d‖ * ‖(σ.comp γ.toRingHom) d‖ :=
              mul_le_mul (hneg_emb σ hs) (hpos_emb _ hs')
                (div_nonneg (pow_nonneg phiR_pos.le j) (by positivity)) (norm_nonneg _)
    have hp1 : 0 < ‖σ d‖ := norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hne)
    have hp2 : 0 < ‖(σ.comp γ.toRingHom) d‖ :=
      norm_pos_iff.mpr ((map_ne_zero_iff (σ.comp γ.toRingHom)
        (σ.injective.comp γ.injective)).mpr hne)
    have hlog := Real.log_le_log (div_pos (pow_pos phiR_pos j) (by positivity)) hprod_ge
    rw [Real.log_div (pow_pos phiR_pos j).ne' (by positivity), Real.log_pow,
      Real.log_mul hp1.ne' hp2.ne'] at hlog
    exact hlog
  have hbij : (𝔼 σ : K0 C a j →+* ℂ, Real.log ‖σ d‖) =
      𝔼 σ : K0 C a j →+* ℂ, Real.log ‖(σ.comp γ.toRingHom) d‖ := by
    let e : (K0 C a j →+* ℂ) ≃ (K0 C a j →+* ℂ) :=
      { toFun := fun σ => σ.comp γ.toRingHom
        invFun := fun σ => σ.comp γ.symm.toRingHom
        left_inv := fun σ => by ext y; simp
        right_inv := fun σ => by ext y; simp }
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
    congr 1; exact (Equiv.sum_comp e _).symm
  have harch_ge : ((j : ℝ) / 2) * Real.log phiR - (1 / 2 : ℝ) * Real.log (4 * R_C C) ≤
      𝔼 σ : K0 C a j →+* ℂ, Real.log ‖σ d‖ := by
    have h2 : (j : ℝ) * Real.log phiR - Real.log (4 * R_C C) ≤
        2 * (𝔼 σ : K0 C a j →+* ℂ, Real.log ‖σ d‖) := by
      calc (j : ℝ) * Real.log phiR - Real.log (4 * R_C C)
          = 𝔼 _σ : K0 C a j →+* ℂ, ((j : ℝ) * Real.log phiR - Real.log (4 * R_C C)) :=
            (Finset.expect_const (Finset.univ_nonempty (α := K0 C a j →+* ℂ)) _).symm
        _ ≤ 𝔼 σ : K0 C a j →+* ℂ, (Real.log ‖σ d‖ + Real.log ‖(σ.comp γ.toRingHom) d‖) :=
            Finset.expect_le_expect fun σ _ => hpair σ
        _ = (𝔼 σ : K0 C a j →+* ℂ, Real.log ‖σ d‖) +
            (𝔼 σ : K0 C a j →+* ℂ, Real.log ‖(σ.comp γ.toRingHom) d‖) :=
            Finset.expect_add_distrib ..
        _ = 2 * (𝔼 σ : K0 C a j →+* ℂ, Real.log ‖σ d‖) := by rw [← hbij]; ring
    linarith
  exact harch_ge.trans hZ_ge_arch

/-! ## Section 2 · Unified Good/Bad Place Data, 6th-Root Flags, and Sign-Flip Swap -/

/-- Bad prime predicate: `p ∣ 30 * a * |Δ|`. -/
def isBadPrime (C a j p : ℕ) : Prop := p ∣ 30 * a * (deltaZ C a j).natAbs

/-- Derivative loss at a bad active prime `p`: `(6 + e_a + e_Δ) * log p`. -/
def lamBad (C a j p : ℕ) : ℝ :=
  (6 + (padicValNat p a : ℝ) + (padicValNat p (deltaZ C a j).natAbs : ℝ)) * Real.log (p : ℝ)

/-- Derivative loss at a bad inactive prime `p`: `(4 + 2 e_a + e_Δ) * log p`. -/
def LBad (C a j p : ℕ) : ℝ :=
  (4 + 2 * (padicValNat p a : ℝ) + (padicValNat p (deltaZ C a j).natAbs : ℝ)) * Real.log (p : ℝ)

/-- Unified activation criterion at a finite place `v` of `K0 C a j`. -/
def isActivePlace (C a j : ℕ) (v : FinPlace (K0 C a j)) : Prop :=
  v.abv (1 - x0 C a j) ≠ 0 ∧
    if isBadPrime C a j v.resPrime.val then
      2 * lamBad C a j v.resPrime.val + 4 * Real.log (v.resPrime.val : ℝ) ≤
        -Real.log (v.abv (1 - x0 C a j))
    else
      v.abv (1 - x0 C a j) < 1

/-- Separation threshold for the 6th roots of unity: `p⁻¹` at bad primes, `1` at good primes. -/
def muThresh (C a j : ℕ) (v : FinPlace (K0 C a j)) : ℝ :=
  if isBadPrime C a j v.resPrime.val then (v.resPrime.val : ℝ)⁻¹ else 1

lemma lamBad_nonneg (C a j : ℕ) {p : ℕ} (hp : p.Prime) : 0 ≤ lamBad C a j p := by
  unfold lamBad
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  positivity

lemma LBad_nonneg (C a j : ℕ) {p : ℕ} (hp : p.Prime) : 0 ≤ LBad C a j p := by
  unfold LBad
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  positivity

lemma gt_five_and_not_dvd_of_not_bad {C a j p : ℕ} (hp : p.Prime)
    (hnbad : ¬ isBadPrime C a j p) :
    3 < p ∧ p ≠ 5 ∧ ¬ p ∣ a ∧ ¬ p ∣ (deltaZ C a j).natAbs := by
  unfold isBadPrime at hnbad
  have hne2 : p ≠ 2 := fun h => hnbad (by rw [h]; exact ⟨15 * a * (deltaZ C a j).natAbs, by ring⟩)
  have hne3 : p ≠ 3 := fun h => hnbad (by rw [h]; exact ⟨10 * a * (deltaZ C a j).natAbs, by ring⟩)
  have hne5 : p ≠ 5 := fun h => hnbad (by rw [h]; exact ⟨6 * a * (deltaZ C a j).natAbs, by ring⟩)
  have hnda : ¬ p ∣ a := fun hd => hnbad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd 30) _)
  have hndD : ¬ p ∣ (deltaZ C a j).natAbs := fun hd => hnbad (dvd_mul_of_dvd_right hd _)
  have hp2 := hp.two_le
  have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
  exact ⟨by omega, hne5, hnda, hndD⟩

lemma active_abv_one_sub_x0_lt_pow {C a j : ℕ} {v : FinPlace (K0 C a j)}
    (hact : isActivePlace C a j v) (hbad : isBadPrime C a j v.resPrime.val) :
    v.abv (1 - x0 C a j) ≤
      (v.resPrime.val : ℝ) ^ (-(16 + 2 * (padicValNat v.resPrime.val a : ℝ) +
        2 * (padicValNat v.resPrime.val (deltaZ C a j).natAbs : ℝ))) := by
  have hp_pos : (0 : ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.property.pos
  have hpos : 0 < v.abv (1 - x0 C a j) := lt_of_le_of_ne (v.abv.nonneg _) hact.1.symm
  have hle := hact.2
  rw [ite_eq_left hbad] at hle
  unfold lamBad at hle
  have hlog_le : Real.log (v.abv (1 - x0 C a j)) ≤
      Real.log ((v.resPrime.val : ℝ) ^ (-(16 + 2 * (padicValNat v.resPrime.val a : ℝ) +
        2 * (padicValNat v.resPrime.val (deltaZ C a j).natAbs : ℝ)))) := by
    rw [Real.log_rpow hp_pos]; linarith
  exact (Real.log_le_log_iff hpos (Real.rpow_pos_of_pos hp_pos _)).mp hlog_le

lemma active_abv_one_sub_x0_lt_thresh_six {C a j : ℕ} {v : FinPlace (K0 C a j)}
    (hact : isActivePlace C a j v) :
    v.abv (1 - x0 C a j) < muThresh C a j v ^ 6 := by
  unfold muThresh
  by_cases hbad : isBadPrime C a j v.resPrime.val
  · rw [ite_eq_left hbad]
    have hp1 : (1 : ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.property.one_lt
    have h1 := active_abv_one_sub_x0_lt_pow hact hbad
    have hexp : -(16 + 2 * (padicValNat v.resPrime.val a : ℝ) +
        2 * (padicValNat v.resPrime.val (deltaZ C a j).natAbs : ℝ)) < (-6 : ℝ) := by
      have ha_nn : (0 : ℝ) ≤ padicValNat v.resPrime.val a := Nat.cast_nonneg _
      have hd_nn : (0 : ℝ) ≤ padicValNat v.resPrime.val (deltaZ C a j).natAbs := Nat.cast_nonneg _
      linarith
    have h2 : (v.resPrime.val : ℝ) ^ (-(16 + 2 * (padicValNat v.resPrime.val a : ℝ) +
        2 * (padicValNat v.resPrime.val (deltaZ C a j).natAbs : ℝ))) <
        (v.resPrime.val : ℝ) ^ (-6 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hp1 hexp
    have h3 : (v.resPrime.val : ℝ) ^ (-6 : ℝ) = ((v.resPrime.val : ℝ)⁻¹) ^ 6 := by
      rw [show (-6 : ℝ) = ((-6 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, inv_pow]
      norm_cast
    linarith
  · rw [ite_eq_right hbad, one_pow]
    have h := hact.2; rw [ite_eq_right hbad] at h; exact h

lemma active_abv_one_sub_x0_lt_one {C a j : ℕ} {v : FinPlace (K0 C a j)}
    (hact : isActivePlace C a j v) : v.abv (1 - x0 C a j) < 1 := by
  have h := active_abv_one_sub_x0_lt_thresh_six hact
  have hle : muThresh C a j v ^ 6 ≤ 1 := by
    unfold muThresh; split_ifs
    · have hp1 : (1 : ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.property.one_le
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp1)
    · norm_num
  exact h.trans_le hle

/-! ### The Six Roots of Unity `mu6`, Sign-Flip `swapIdx`, and Flag Algebra -/

def mu6 (C a j : ℕ) : Fin 6 → K0 C a j
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => zeta0 C a j
  | ⟨2, _⟩ => zeta0 C a j ^ 2
  | ⟨3, _⟩ => -1
  | ⟨4, _⟩ => -zeta0 C a j
  | ⟨5, _⟩ => -(zeta0 C a j ^ 2)

/-- Involution swapping short (`0, 1, 2`) and long (`3, 4, 5`) indices: `mu6 (swapIdx m) = -mu6 m`. -/
def swapIdx : Fin 6 → Fin 6 := fun m => ⟨(m.val + 3) % 6, Nat.mod_lt _ (by decide)⟩

lemma swapIdx_invol (m : Fin 6) : swapIdx (swapIdx m) = m := by
  fin_cases m <;> rfl

lemma mu6_swapIdx (C a j : ℕ) (m : Fin 6) : mu6 C a j (swapIdx m) = -mu6 C a j m := by
  fin_cases m <;> simp [mu6, swapIdx]

lemma swapIdx_lt_three_iff (m : Fin 6) : (swapIdx m).val < 3 ↔ ¬ (m.val < 3) := by
  fin_cases m <;> decide

def crossCoeff6 (C a j : ℕ) : Fin 6 → K0 C a j
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => zeta0 C a j
  | ⟨2, _⟩ => -(zeta0 C a j ^ 2)
  | ⟨3, _⟩ => zeta0 C a j - zeta0 C a j ^ 2
  | ⟨4, _⟩ => 1 - zeta0 C a j ^ 2
  | ⟨5, _⟩ => zeta0 C a j - 1

def pivotConst6 (C a j : ℕ) : Fin 6 → K0 C a j
  | ⟨0, _⟩ => zeta0 C a j - zeta0 C a j ^ 2
  | ⟨1, _⟩ => 1 - zeta0 C a j
  | ⟨2, _⟩ => 1 - zeta0 C a j ^ 2
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => -(zeta0 C a j ^ 2)
  | ⟨5, _⟩ => -zeta0 C a j

def pivotLin6 (C a j : ℕ) : Fin 6 → K0 C a j
  | ⟨0, _⟩ => -(zeta0 C a j ^ 2)
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => zeta0 C a j
  | ⟨4, _⟩ => -1
  | ⟨5, _⟩ => -1

lemma mu6_pow_six (C a j : ℕ) (m : Fin 6) : mu6 C a j m ^ 6 = 1 := by
  have hz3 := zeta0_cube C a j
  fin_cases m <;> simp only [mu6]
  · norm_num
  · calc zeta0 C a j ^ 6 = (zeta0 C a j ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hz3, one_pow]
  · calc (zeta0 C a j ^ 2) ^ 6 = (zeta0 C a j ^ 3) ^ 4 := by ring
      _ = 1 := by rw [hz3, one_pow]
  · norm_num
  · calc (-zeta0 C a j) ^ 6 = (zeta0 C a j ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hz3, one_pow]
  · calc (-(zeta0 C a j ^ 2)) ^ 6 = (zeta0 C a j ^ 3) ^ 4 := by ring
      _ = 1 := by rw [hz3, one_pow]

lemma abv_mu6_eq_one (C a j : ℕ) (v : FinPlace (K0 C a j)) (m : Fin 6) :
    v.abv (mu6 C a j m) = 1 := by
  have hζ := abv_zeta0_eq_one C a j v
  fin_cases m <;> simp [mu6, hζ]

lemma flagSix_cross_markP (C a j : ℕ) (sgn : Bool) (m : Fin 6) :
    (flagSix m).cross (markP C a j sgn) = crossCoeff6 C a j m * (uSgn C a j sgn - mu6 C a j m) := by
  have hz2 : zeta0 C a j ^ 2 = -zeta0 C a j - 1 := by linear_combination zeta0_sq_add C a j
  have hz3 : zeta0 C a j ^ 3 = 1 := zeta0_cube C a j
  have hz4 : zeta0 C a j ^ 4 = zeta0 C a j := by linear_combination zeta0 C a j * hz3
  fin_cases m <;> simp only [flagSix, UnimodFlag.cross, markP, crossCoeff6, mu6,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one, Int.cast_neg,
    Int.cast_ofNat] <;>
    (ring_nf; try simp only [hz4, hz3, hz2]; try ring)

lemma flagSix_pivot_markP (C a j : ℕ) (sgn : Bool) (m : Fin 6) :
    (flagSix m).pivot (markP C a j sgn) =
      pivotConst6 C a j m + pivotLin6 C a j m * (uSgn C a j sgn - mu6 C a j m) := by
  have hz2 : zeta0 C a j ^ 2 = -zeta0 C a j - 1 := by linear_combination zeta0_sq_add C a j
  fin_cases m <;> simp only [flagSix, UnimodFlag.pivot, markP, pivotConst6, pivotLin6, mu6,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one, Int.cast_neg] <;>
    (ring_nf; try simp only [hz2]; try ring)

lemma crossCoeff6_ne_zero (C a j : ℕ) (m : Fin 6) : crossCoeff6 C a j m ≠ 0 := by
  have hz1 : zeta0 C a j - 1 ≠ 0 := sub_ne_zero.mpr (zeta0_ne_one C a j)
  have h1z2 : 1 - zeta0 C a j ^ 2 ≠ 0 := by
    intro h
    have hmul : (1 - zeta0 C a j) * (1 - zeta0 C a j ^ 2) = 3 := by
      linear_combination -zeta0_sq_add C a j + zeta0_cube C a j
    rw [h, mul_zero] at hmul; norm_num at hmul
  have hzz2 : zeta0 C a j - zeta0 C a j ^ 2 ≠ 0 := by
    intro h
    have hsq : (zeta0 C a j - zeta0 C a j ^ 2) ^ 2 = -3 := by
      linear_combination zeta0_sq_add C a j + (zeta0 C a j - 2) * zeta0_cube C a j
    rw [h, zero_pow two_ne_zero] at hsq; norm_num at hsq
  fin_cases m
  · exact one_ne_zero
  · exact zeta0_ne_zero C a j
  · exact neg_ne_zero.mpr (pow_ne_zero 2 (zeta0_ne_zero C a j))
  · exact hzz2
  · exact h1z2
  · exact hz1

lemma flagSix_cross_markP_ne_zero {C a j : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (sgn : Bool)
    (hne : 1 - x0 C a j ≠ 0) (m : Fin 6) :
    (flagSix m).cross (markP C a j sgn) ≠ 0 := by
  rw [flagSix_cross_markP]
  refine mul_ne_zero (crossCoeff6_ne_zero C a j m) fun h => hne ?_
  have hu : uSgn C a j sgn = mu6 C a j m := sub_eq_zero.mp h
  have hx : x0 C a j = 1 := by rw [← uSgn_pow_six hC ha j sgn, hu, mu6_pow_six]
  rw [hx, sub_self]

lemma uSgn_six_sub_one_eq_prod (C a j : ℕ) (sgn : Bool) :
    uSgn C a j sgn ^ 6 - 1 = ∏ m : Fin 6, (uSgn C a j sgn - mu6 C a j m) := by
  rw [Fin.prod_univ_six]; simp only [mu6]
  have hz1 := zeta0_sq_add C a j
  have hz3 := zeta0_cube C a j
  have hplus : (uSgn C a j sgn - 1) * (uSgn C a j sgn - zeta0 C a j) *
      (uSgn C a j sgn - zeta0 C a j ^ 2) = uSgn C a j sgn ^ 3 - 1 := by
    have hq : (uSgn C a j sgn - zeta0 C a j) * (uSgn C a j sgn - zeta0 C a j ^ 2) =
        uSgn C a j sgn ^ 2 + uSgn C a j sgn + 1 := by
      linear_combination -uSgn C a j sgn * hz1 + hz3
    rw [mul_assoc, hq]; ring
  have hminus : (uSgn C a j sgn - -1) * (uSgn C a j sgn - -zeta0 C a j) *
      (uSgn C a j sgn - -(zeta0 C a j ^ 2)) = uSgn C a j sgn ^ 3 + 1 := by
    have hq : (uSgn C a j sgn - -zeta0 C a j) * (uSgn C a j sgn - -(zeta0 C a j ^ 2)) =
        uSgn C a j sgn ^ 2 - uSgn C a j sgn + 1 := by
      linear_combination uSgn C a j sgn * hz1 + hz3
    rw [mul_assoc, hq]; ring
  calc uSgn C a j sgn ^ 6 - 1 = (uSgn C a j sgn ^ 3 - 1) * (uSgn C a j sgn ^ 3 + 1) := by ring
    _ = ((uSgn C a j sgn - 1) * (uSgn C a j sgn - zeta0 C a j) *
          (uSgn C a j sgn - zeta0 C a j ^ 2)) *
        ((uSgn C a j sgn - -1) * (uSgn C a j sgn - -zeta0 C a j) *
          (uSgn C a j sgn - -(zeta0 C a j ^ 2))) := by rw [hplus, hminus]
    _ = _ := by ring

lemma prod_erase_mu6_sub (C a j : ℕ) (m₀ : Fin 6) :
    ∏ m ∈ Finset.univ.erase m₀, (mu6 C a j m₀ - mu6 C a j m) = 6 * mu6 C a j m₀ ^ 5 := by
  have hz2 : zeta0 C a j ^ 2 = -zeta0 C a j - 1 := by linear_combination zeta0_sq_add C a j
  have hz3 : zeta0 C a j ^ 3 = 1 := zeta0_cube C a j
  have hz4 : zeta0 C a j ^ 4 = zeta0 C a j := by linear_combination zeta0 C a j * hz3
  have hz5 : zeta0 C a j ^ 5 = -zeta0 C a j - 1 := by linear_combination zeta0 C a j ^ 2 * hz3 + hz2
  have hz6 : zeta0 C a j ^ 6 = 1 := by linear_combination (zeta0 C a j ^ 3 + 1) * hz3
  have hz7 : zeta0 C a j ^ 7 = zeta0 C a j := by linear_combination zeta0 C a j * hz6
  have hz8 : zeta0 C a j ^ 8 = -zeta0 C a j - 1 := by linear_combination zeta0 C a j ^ 2 * hz6 + hz2
  have hz9 : zeta0 C a j ^ 9 = 1 := by linear_combination (zeta0 C a j ^ 6 + zeta0 C a j ^ 3 + 1) * hz3
  have hz10 : zeta0 C a j ^ 10 = zeta0 C a j := by linear_combination zeta0 C a j * hz9
  fin_cases m₀
  · change ∏ m ∈ Finset.univ.erase (0 : Fin 6), (mu6 C a j 0 - mu6 C a j m) = 6 * mu6 C a j 0 ^ 5
    rw [show (Finset.univ.erase (0 : Fin 6)) = {1, 2, 3, 4, 5} by decide]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, mu6]
    ring_nf; simp only [hz6, hz4, hz2]; ring
  · change ∏ m ∈ Finset.univ.erase (1 : Fin 6), (mu6 C a j 1 - mu6 C a j m) = 6 * mu6 C a j 1 ^ 5
    rw [show (Finset.univ.erase (1 : Fin 6)) = {0, 2, 3, 4, 5} by decide]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, mu6]
    ring_nf; simp only [hz7, hz5, hz3]; ring
  · change ∏ m ∈ Finset.univ.erase (2 : Fin 6), (mu6 C a j 2 - mu6 C a j m) = 6 * mu6 C a j 2 ^ 5
    rw [show (Finset.univ.erase (2 : Fin 6)) = {0, 1, 3, 4, 5} by decide]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, mu6]
    ring_nf; simp only [hz10, hz8, hz6, hz4]; ring
  · change ∏ m ∈ Finset.univ.erase (3 : Fin 6), (mu6 C a j 3 - mu6 C a j m) = 6 * mu6 C a j 3 ^ 5
    rw [show (Finset.univ.erase (3 : Fin 6)) = {0, 1, 2, 4, 5} by decide]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, mu6]
    ring_nf; simp only [hz6, hz4, hz2]; ring
  · change ∏ m ∈ Finset.univ.erase (4 : Fin 6), (mu6 C a j 4 - mu6 C a j m) = 6 * mu6 C a j 4 ^ 5
    rw [show (Finset.univ.erase (4 : Fin 6)) = {0, 1, 2, 3, 5} by decide]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, mu6]
    ring_nf; simp only [hz7, hz5, hz3]; ring
  · change ∏ m ∈ Finset.univ.erase (5 : Fin 6), (mu6 C a j 5 - mu6 C a j m) = 6 * mu6 C a j 5 ^ 5
    rw [show (Finset.univ.erase (5 : Fin 6)) = {0, 1, 2, 3, 4} by decide]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, mu6]
    ring_nf; simp only [hz10, hz8, hz6, hz4]; ring

lemma abv_small_nat_ge_inv (C a j : ℕ) (v : FinPlace (K0 C a j)) :
    (v.resPrime.val : ℝ)⁻¹ ≤ v.abv (2 : K0 C a j) ∧
    (v.resPrime.val : ℝ)⁻¹ ≤ v.abv (3 : K0 C a j) ∧
    (v.resPrime.val : ℝ)⁻¹ ≤ v.abv (6 : K0 C a j) := by
  have hp1 : (1 : ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.property.one_le
  have h2 : (v.resPrime.val : ℝ)⁻¹ ≤ v.abv (2 : K0 C a j) := by
    by_cases h : v.resPrime.val = 2
    · have hcast : (2 : K0 C a j) = (v.resPrime.val : K0 C a j) := by exact_mod_cast h.symm
      rw [hcast, v.abv_resPrime]
    · have hnd : ¬ v.resPrime.val ∣ 2 := fun hd =>
        h ((Nat.prime_two.eq_one_or_self_of_dvd v.resPrime.val hd).resolve_left v.resPrime.property.ne_one)
      have h21 : v.abv (2 : K0 C a j) = 1 := by simpa using abv_natCast_eq_one_of_not_dvd v hnd
      rw [h21]; exact inv_le_one_of_one_le₀ hp1
  have h3 : (v.resPrime.val : ℝ)⁻¹ ≤ v.abv (3 : K0 C a j) := by
    by_cases h : v.resPrime.val = 3
    · have hcast : (3 : K0 C a j) = (v.resPrime.val : K0 C a j) := by exact_mod_cast h.symm
      rw [hcast, v.abv_resPrime]
    · have hnd : ¬ v.resPrime.val ∣ 3 := fun hd =>
        h ((Nat.prime_three.eq_one_or_self_of_dvd v.resPrime.val hd).resolve_left v.resPrime.property.ne_one)
      have h31 : v.abv (3 : K0 C a j) = 1 := by simpa using abv_natCast_eq_one_of_not_dvd v hnd
      rw [h31]; exact inv_le_one_of_one_le₀ hp1
  have h6 : (v.resPrime.val : ℝ)⁻¹ ≤ v.abv (6 : K0 C a j) := by
    rw [show (6 : K0 C a j) = 2 * 3 by norm_num, map_mul]
    by_cases hp2 : v.resPrime.val = 2
    · have h31 : v.abv (3 : K0 C a j) = 1 := by
        simpa using abv_natCast_eq_one_of_not_dvd v (m := 3) (by rw [hp2]; decide)
      rw [h31, mul_one]; exact h2
    · have h21 : v.abv (2 : K0 C a j) = 1 := by
        simpa using abv_natCast_eq_one_of_not_dvd v (m := 2) fun hd =>
          hp2 ((Nat.prime_two.eq_one_or_self_of_dvd v.resPrime.val hd).resolve_left v.resPrime.property.ne_one)
      rw [h21, one_mul]; exact h3
  exact ⟨h2, h3, h6⟩

lemma abv_two_and_three_eq_one_of_gt_three (C a j : ℕ) {v : FinPlace (K0 C a j)}
    (hp3 : 3 < v.resPrime.val) :
    v.abv (2 : K0 C a j) = 1 ∧ v.abv (3 : K0 C a j) = 1 ∧ v.abv (6 : K0 C a j) = 1 := by
  have h2 : v.abv (2 : K0 C a j) = 1 := by
    simpa using abv_natCast_eq_one_of_not_dvd v (m := 2) fun h => by
      have := Nat.le_of_dvd (by decide) h; omega
  have h3 : v.abv (3 : K0 C a j) = 1 := by
    simpa using abv_natCast_eq_one_of_not_dvd v (m := 3) fun h => by
      have := Nat.le_of_dvd (by decide) h; omega
  have h6 : v.abv (6 : K0 C a j) = 1 := by
    rw [show (6 : K0 C a j) = 2 * 3 by norm_num, map_mul, h2, h3, one_mul]
  exact ⟨h2, h3, h6⟩

lemma abv_zeta_diffs (C a j : ℕ) (v : FinPlace (K0 C a j)) :
    v.abv (1 - zeta0 C a j) ^ 2 = v.abv (3 : K0 C a j) ∧
    v.abv (1 - zeta0 C a j ^ 2) ^ 2 = v.abv (3 : K0 C a j) ∧
    v.abv (zeta0 C a j - zeta0 C a j ^ 2) ^ 2 = v.abv (3 : K0 C a j) := by
  have hζ := abv_zeta0_eq_one C a j v
  have h1 : (1 - zeta0 C a j) ^ 2 = -3 * zeta0 C a j := by
    linear_combination zeta0_sq_add C a j
  have h2 : (1 - zeta0 C a j ^ 2) ^ 2 = -3 * zeta0 C a j ^ 2 := by
    linear_combination zeta0 C a j * zeta0_cube C a j + zeta0_sq_add C a j
  have h3 : (zeta0 C a j - zeta0 C a j ^ 2) ^ 2 = -3 := by
    linear_combination zeta0_sq_add C a j + (zeta0 C a j - 2) * zeta0_cube C a j
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_pow, h1, map_mul, v.abv.map_neg, hζ, mul_one]
  · rw [← map_pow, h2, map_mul, v.abv.map_neg, map_pow, hζ, one_pow, mul_one]
  · rw [← map_pow, h3, v.abv.map_neg]

lemma abv_crossCoeff6_bounds (C a j : ℕ) (v : FinPlace (K0 C a j)) (m : Fin 6) :
    (v.resPrime.val : ℝ)⁻¹ ≤ v.abv (crossCoeff6 C a j m) ∧ v.abv (crossCoeff6 C a j m) ≤ 1 := by
  have hp1 : (1 : ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.property.one_le
  have hinv_le1 : (v.resPrime.val : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
  have hinv_sq : ((v.resPrime.val : ℝ)⁻¹) ^ 2 ≤ (v.resPrime.val : ℝ)⁻¹ := by
    rw [sq]; exact mul_le_of_le_one_right (by positivity) hinv_le1
  have h3_ge := (abv_small_nat_ge_inv C a j v).2.1
  have h3_le : v.abv (3 : K0 C a j) ≤ 1 := v.abv_le_one (3 : 𝓞 (K0 C a j))
  obtain ⟨hd1, hd2, hd3⟩ := abv_zeta_diffs C a j v
  have hζ := abv_zeta0_eq_one C a j v
  have hfrom_sq : ∀ x : K0 C a j, v.abv x ^ 2 = v.abv (3 : K0 C a j) →
      (v.resPrime.val : ℝ)⁻¹ ≤ v.abv x ∧ v.abv x ≤ 1 := fun x hx =>
    ⟨by nlinarith [v.abv.nonneg x], by nlinarith [v.abv.nonneg x]⟩
  fin_cases m <;> simp only [crossCoeff6]
  · rw [map_one]; exact ⟨hinv_le1, le_rfl⟩
  · rw [hζ]; exact ⟨hinv_le1, le_rfl⟩
  · rw [v.abv.map_neg, map_pow, hζ, one_pow]; exact ⟨hinv_le1, le_rfl⟩
  · exact hfrom_sq _ hd3
  · exact hfrom_sq _ hd2
  · rw [show zeta0 C a j - 1 = -(1 - zeta0 C a j) by ring, v.abv.map_neg]; exact hfrom_sq _ hd1

lemma abv_pivotConst6_bounds (C a j : ℕ) (v : FinPlace (K0 C a j)) (m : Fin 6) :
    (v.resPrime.val : ℝ)⁻¹ ≤ v.abv (pivotConst6 C a j m) ∧ v.abv (pivotConst6 C a j m) ≤ 1 := by
  have hp1 : (1 : ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.property.one_le
  have hinv_le1 : (v.resPrime.val : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
  have hinv_sq : ((v.resPrime.val : ℝ)⁻¹) ^ 2 ≤ (v.resPrime.val : ℝ)⁻¹ := by
    rw [sq]; exact mul_le_of_le_one_right (by positivity) hinv_le1
  have h3_ge := (abv_small_nat_ge_inv C a j v).2.1
  have h3_le : v.abv (3 : K0 C a j) ≤ 1 := v.abv_le_one (3 : 𝓞 (K0 C a j))
  obtain ⟨hd1, hd2, hd3⟩ := abv_zeta_diffs C a j v
  have hζ := abv_zeta0_eq_one C a j v
  have hfrom_sq : ∀ x : K0 C a j, v.abv x ^ 2 = v.abv (3 : K0 C a j) →
      (v.resPrime.val : ℝ)⁻¹ ≤ v.abv x ∧ v.abv x ≤ 1 := fun x hx =>
    ⟨by nlinarith [v.abv.nonneg x], by nlinarith [v.abv.nonneg x]⟩
  fin_cases m <;> simp only [pivotConst6]
  · exact hfrom_sq _ hd3
  · exact hfrom_sq _ hd1
  · exact hfrom_sq _ hd2
  · rw [map_one]; exact ⟨hinv_le1, le_rfl⟩
  · rw [v.abv.map_neg, map_pow, hζ, one_pow]; exact ⟨hinv_le1, le_rfl⟩
  · rw [v.abv.map_neg, hζ]; exact ⟨hinv_le1, le_rfl⟩

lemma abv_crossCoeff6_and_pivotConst6_eq_one_of_gt_three (C a j : ℕ) {v : FinPlace (K0 C a j)}
    (hp3 : 3 < v.resPrime.val) (m : Fin 6) :
    v.abv (crossCoeff6 C a j m) = 1 ∧ v.abv (pivotConst6 C a j m) = 1 := by
  have h3 := (abv_two_and_three_eq_one_of_gt_three C a j hp3).2.1
  obtain ⟨hd1, hd2, hd3⟩ := abv_zeta_diffs C a j v
  have hζ := abv_zeta0_eq_one C a j v
  have h1z : v.abv (1 - zeta0 C a j) = 1 := by nlinarith [v.abv.nonneg (1 - zeta0 C a j)]
  have h1z2 : v.abv (1 - zeta0 C a j ^ 2) = 1 := by nlinarith [v.abv.nonneg (1 - zeta0 C a j ^ 2)]
  have hzz2 : v.abv (zeta0 C a j - zeta0 C a j ^ 2) = 1 := by
    nlinarith [v.abv.nonneg (zeta0 C a j - zeta0 C a j ^ 2)]
  fin_cases m <;> simp only [crossCoeff6, pivotConst6]
  · exact ⟨by simp, hzz2⟩
  · exact ⟨hζ, h1z⟩
  · exact ⟨by rw [v.abv.map_neg, map_pow, hζ, one_pow], h1z2⟩
  · exact ⟨hzz2, by simp⟩
  · exact ⟨h1z2, by rw [v.abv.map_neg, map_pow, hζ, one_pow]⟩
  · exact ⟨by rw [show zeta0 C a j - 1 = -(1 - zeta0 C a j) by ring, v.abv.map_neg, h1z],
      by rw [v.abv.map_neg, hζ]⟩

lemma abv_pivotLin6_eq_one (C a j : ℕ) (v : FinPlace (K0 C a j)) (m : Fin 6) :
    v.abv (pivotLin6 C a j m) = 1 := by
  have hζ := abv_zeta0_eq_one C a j v
  fin_cases m <;> simp [pivotLin6, hζ]

lemma abv_mu6_sub_ge_muThresh (C a j : ℕ) (v : FinPlace (K0 C a j))
    {m₁ m₂ : Fin 6} (hne : m₁ ≠ m₂) :
    muThresh C a j v ≤ v.abv (mu6 C a j m₁ - mu6 C a j m₂) := by
  have hζ := abv_zeta0_eq_one C a j v
  have hz1 := zeta0_sq_add C a j
  have h1pz : v.abv (1 + zeta0 C a j) = 1 := by
    rw [show (1 : K0 C a j) + zeta0 C a j = -(zeta0 C a j ^ 2) by linear_combination hz1,
      v.abv.map_neg, map_pow, hζ, one_pow]
  have h1pz2 : v.abv (1 + zeta0 C a j ^ 2) = 1 := by
    rw [show (1 : K0 C a j) + zeta0 C a j ^ 2 = -zeta0 C a j by linear_combination hz1,
      v.abv.map_neg, hζ]
  have hzpz2 : v.abv (zeta0 C a j + zeta0 C a j ^ 2) = 1 := by
    rw [show zeta0 C a j + zeta0 C a j ^ 2 = -(1 : K0 C a j) by linear_combination hz1,
      v.abv.map_neg, map_one]
  have hth_le1 : muThresh C a j v ≤ 1 := by
    unfold muThresh; split_ifs
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast v.resPrime.property.one_le)
    · exact le_rfl
  have h2_ge : muThresh C a j v ≤ v.abv (2 : K0 C a j) := by
    unfold muThresh; split_ifs with hbad
    · exact (abv_small_nat_ge_inv C a j v).1
    · have hp3 := (gt_five_and_not_dvd_of_not_bad v.resPrime.property hbad).1
      rw [(abv_two_and_three_eq_one_of_gt_three C a j hp3).1]
  have h1z_ge : muThresh C a j v ≤ v.abv (1 - zeta0 C a j) := by
    unfold muThresh; split_ifs with hbad
    · simpa [pivotConst6] using (abv_pivotConst6_bounds C a j v ⟨1, by decide⟩).1
    · have hp3 := (gt_five_and_not_dvd_of_not_bad v.resPrime.property hbad).1
      simpa [pivotConst6] using (abv_crossCoeff6_and_pivotConst6_eq_one_of_gt_three C a j hp3 ⟨1, by decide⟩).2.ge
  have h1z2_ge : muThresh C a j v ≤ v.abv (1 - zeta0 C a j ^ 2) := by
    unfold muThresh; split_ifs with hbad
    · simpa [pivotConst6] using (abv_pivotConst6_bounds C a j v ⟨2, by decide⟩).1
    · have hp3 := (gt_five_and_not_dvd_of_not_bad v.resPrime.property hbad).1
      simpa [pivotConst6] using (abv_crossCoeff6_and_pivotConst6_eq_one_of_gt_three C a j hp3 ⟨2, by decide⟩).2.ge
  have hzz2_ge : muThresh C a j v ≤ v.abv (zeta0 C a j - zeta0 C a j ^ 2) := by
    unfold muThresh; split_ifs with hbad
    · simpa [pivotConst6] using (abv_pivotConst6_bounds C a j v ⟨0, by decide⟩).1
    · have hp3 := (gt_five_and_not_dvd_of_not_bad v.resPrime.property hbad).1
      simpa [pivotConst6] using (abv_crossCoeff6_and_pivotConst6_eq_one_of_gt_three C a j hp3 ⟨0, by decide⟩).2.ge
  fin_cases m₁ <;> fin_cases m₂
  all_goals first
    | exact absurd rfl hne
    | (simp only [mu6]
       first
         | exact h1z_ge
         | exact h1z2_ge
         | exact hzz2_ge
         | (rw [show (1 : K0 C a j) - -1 = 2 by ring]; exact h2_ge)
         | (rw [show (1 : K0 C a j) - -zeta0 C a j = 1 + zeta0 C a j by ring, h1pz]; exact hth_le1)
         | (rw [show (1 : K0 C a j) - -(zeta0 C a j ^ 2) = 1 + zeta0 C a j ^ 2 by ring, h1pz2]; exact hth_le1)
         | (rw [show zeta0 C a j - 1 = -(1 - zeta0 C a j) by ring, v.abv.map_neg]; exact h1z_ge)
         | (rw [show zeta0 C a j - -1 = 1 + zeta0 C a j by ring, h1pz]; exact hth_le1)
         | (rw [show zeta0 C a j - -zeta0 C a j = 2 * zeta0 C a j by ring, map_mul, hζ, mul_one]; exact h2_ge)
         | (rw [show zeta0 C a j - -(zeta0 C a j ^ 2) = zeta0 C a j + zeta0 C a j ^ 2 by ring, hzpz2]; exact hth_le1)
         | (rw [show zeta0 C a j ^ 2 - 1 = -(1 - zeta0 C a j ^ 2) by ring, v.abv.map_neg]; exact h1z2_ge)
         | (rw [show zeta0 C a j ^ 2 - zeta0 C a j = -(zeta0 C a j - zeta0 C a j ^ 2) by ring, v.abv.map_neg]; exact hzz2_ge)
         | (rw [show zeta0 C a j ^ 2 - -1 = 1 + zeta0 C a j ^ 2 by ring, h1pz2]; exact hth_le1)
         | (rw [show zeta0 C a j ^ 2 - -zeta0 C a j = zeta0 C a j + zeta0 C a j ^ 2 by ring, hzpz2]; exact hth_le1)
         | (rw [show zeta0 C a j ^ 2 - -(zeta0 C a j ^ 2) = 2 * zeta0 C a j ^ 2 by ring, map_mul, map_pow, hζ, one_pow, mul_one]; exact h2_ge)
         | (rw [show (-1 : K0 C a j) - 1 = -2 by ring, v.abv.map_neg]; exact h2_ge)
         | (rw [show (-1 : K0 C a j) - zeta0 C a j = -(1 + zeta0 C a j) by ring, v.abv.map_neg, h1pz]; exact hth_le1)
         | (rw [show (-1 : K0 C a j) - zeta0 C a j ^ 2 = -(1 + zeta0 C a j ^ 2) by ring, v.abv.map_neg, h1pz2]; exact hth_le1)
         | (rw [show (-1 : K0 C a j) - -zeta0 C a j = -(1 - zeta0 C a j) by ring, v.abv.map_neg]; exact h1z_ge)
         | (rw [show (-1 : K0 C a j) - -(zeta0 C a j ^ 2) = -(1 - zeta0 C a j ^ 2) by ring, v.abv.map_neg]; exact h1z2_ge)
         | (rw [show -zeta0 C a j - 1 = -(1 + zeta0 C a j) by ring, v.abv.map_neg, h1pz]; exact hth_le1)
         | (rw [show -zeta0 C a j - zeta0 C a j = -(2 * zeta0 C a j) by ring, v.abv.map_neg, map_mul, hζ, mul_one]; exact h2_ge)
         | (rw [show -zeta0 C a j - zeta0 C a j ^ 2 = -(zeta0 C a j + zeta0 C a j ^ 2) by ring, v.abv.map_neg, hzpz2]; exact hth_le1)
         | (rw [show -zeta0 C a j - -1 = 1 - zeta0 C a j by ring]; exact h1z_ge)
         | (rw [show -zeta0 C a j - -(zeta0 C a j ^ 2) = -(zeta0 C a j - zeta0 C a j ^ 2) by ring, v.abv.map_neg]; exact hzz2_ge)
         | (rw [show -(zeta0 C a j ^ 2) - 1 = -(1 + zeta0 C a j ^ 2) by ring, v.abv.map_neg, h1pz2]; exact hth_le1)
         | (rw [show -(zeta0 C a j ^ 2) - zeta0 C a j = -(zeta0 C a j + zeta0 C a j ^ 2) by ring, v.abv.map_neg, hzpz2]; exact hth_le1)
         | (rw [show -(zeta0 C a j ^ 2) - zeta0 C a j ^ 2 = -(2 * zeta0 C a j ^ 2) by ring, v.abv.map_neg, map_mul, map_pow, hζ, one_pow, mul_one]; exact h2_ge)
         | (rw [show -(zeta0 C a j ^ 2) - -1 = 1 - zeta0 C a j ^ 2 by ring]; exact h1z2_ge)
         | (rw [show -(zeta0 C a j ^ 2) - -zeta0 C a j = zeta0 C a j - zeta0 C a j ^ 2 by ring]; exact hzz2_ge))

/-- At EVERY active place (good OR bad!), there is a unique 6th root of unity `mu6 m`
with `v.abv (uSgn - mu6 m) < muThresh C a j v`. -/
theorem exists_unique_mu6_contact {C a j : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (sgn : Bool)
    {v : FinPlace (K0 C a j)} (hact : isActivePlace C a j v) :
    ∃! m : Fin 6, v.abv (uSgn C a j sgn - mu6 C a j m) < muThresh C a j v := by
  have hth_pos : 0 < muThresh C a j v := by
    unfold muThresh; split_ifs
    · exact inv_pos.mpr (by exact_mod_cast v.resPrime.property.pos)
    · exact zero_lt_one
  have hprod_lt : v.abv (∏ m : Fin 6, (uSgn C a j sgn - mu6 C a j m)) < muThresh C a j v ^ 6 := by
    rw [← uSgn_six_sub_one_eq_prod, uSgn_pow_six hC ha j sgn,
      show x0 C a j - 1 = -(1 - x0 C a j) by ring, v.abv.map_neg]
    exact active_abv_one_sub_x0_lt_thresh_six hact
  have hex : ∃ m : Fin 6, v.abv (uSgn C a j sgn - mu6 C a j m) < muThresh C a j v := by
    by_contra hall; push Not at hall
    have hge : muThresh C a j v ^ 6 ≤ ∏ m : Fin 6, v.abv (uSgn C a j sgn - mu6 C a j m) := by
      rw [Fin.prod_univ_six,
        show muThresh C a j v ^ 6 =
          muThresh C a j v * muThresh C a j v * muThresh C a j v *
            muThresh C a j v * muThresh C a j v * muThresh C a j v by ring]
      exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul
        (hall 0) (hall 1) hth_pos.le (v.abv.nonneg _))
        (hall 2) hth_pos.le (by positivity))
        (hall 3) hth_pos.le (by positivity))
        (hall 4) hth_pos.le (by positivity))
        (hall 5) hth_pos.le (by positivity)
    rw [map_prod] at hprod_lt; linarith
  obtain ⟨m₀, hm₀⟩ := hex
  refine ⟨m₀, hm₀, fun m hm => ?_⟩
  by_contra hne
  have hdiff : mu6 C a j m - mu6 C a j m₀ =
      (uSgn C a j sgn - mu6 C a j m₀) - (uSgn C a j sgn - mu6 C a j m) := by ring
  have hge := abv_mu6_sub_ge_muThresh C a j v hne
  rw [hdiff, sub_eq_add_neg] at hge
  have hlt : v.abv ((uSgn C a j sgn - mu6 C a j m₀) + -(uSgn C a j sgn - mu6 C a j m)) <
      muThresh C a j v :=
    (v.isNonarchimedean _ _).trans_lt (max_lt hm₀ (by rwa [v.abv.map_neg]))
  linarith

/-- Unique active flag index `m₀ : Fin 6` at an active place `v` for sign `sgn`. -/
def placeMuIdx {C a j : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (sgn : Bool)
    {v : FinPlace (K0 C a j)} (hact : isActivePlace C a j v) : Fin 6 :=
  (exists_unique_mu6_contact hC ha sgn hact).choose

lemma placeMuIdx_spec {C a j : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (sgn : Bool)
    {v : FinPlace (K0 C a j)} (hact : isActivePlace C a j v) :
    v.abv (uSgn C a j sgn - mu6 C a j (placeMuIdx hC ha sgn hact)) < muThresh C a j v :=
  (exists_unique_mu6_contact hC ha sgn hact).choose_spec.1

/-- **Sign-Flip Swap Theorem:** flipping `sgn ↦ !sgn` sends `placeMuIdx ↦ swapIdx placeMuIdx`,
swapping short (`< 3`) and long (`≥ 3`) flags pointwise at EVERY active place! -/
theorem placeMuIdx_not {C a j : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (sgn : Bool)
    {v : FinPlace (K0 C a j)} (hact : isActivePlace C a j v) :
    placeMuIdx hC ha (!sgn) hact = swapIdx (placeMuIdx hC ha sgn hact) := by
  have huniq := (exists_unique_mu6_contact hC ha (!sgn) hact).choose_spec.2
  refine (huniq (swapIdx (placeMuIdx hC ha sgn hact)) ?_).symm
  dsimp only
  rw [uSgn_not, mu6_swapIdx, show -uSgn C a j sgn - -mu6 C a j (placeMuIdx hC ha sgn hact) =
      -(uSgn C a j sgn - mu6 C a j (placeMuIdx hC ha sgn hact)) by ring, v.abv.map_neg]
  exact placeMuIdx_spec hC ha sgn hact

/-- Exact norm identity `v.abv (uSgn - mu6 m₀) * v.abv 6 = v.abv (1 - x₀)` at any active place. -/
lemma abv_uSgn_sub_mu6_mul_six {C a j : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (sgn : Bool)
    {v : FinPlace (K0 C a j)} (hact : isActivePlace C a j v) :
    v.abv (uSgn C a j sgn - mu6 C a j (placeMuIdx hC ha sgn hact)) * v.abv (6 : K0 C a j) =
      v.abv (1 - x0 C a j) := by
  set m₀ := placeMuIdx hC ha sgn hact
  have hm₀ : v.abv (uSgn C a j sgn - mu6 C a j m₀) < muThresh C a j v := placeMuIdx_spec hC ha sgn hact
  have hother : ∀ m : Fin 6, m ≠ m₀ →
      v.abv (uSgn C a j sgn - mu6 C a j m) = v.abv (mu6 C a j m₀ - mu6 C a j m) := fun m hne => by
    have hge := abv_mu6_sub_ge_muThresh C a j v hne.symm
    have hsplit : uSgn C a j sgn - mu6 C a j m =
        (uSgn C a j sgn - mu6 C a j m₀) + (mu6 C a j m₀ - mu6 C a j m) := by ring
    apply le_antisymm
    · rw [hsplit]
      exact (v.isNonarchimedean _ _).trans (max_le (hm₀.le.trans hge) le_rfl)
    · have hback : mu6 C a j m₀ - mu6 C a j m =
          (uSgn C a j sgn - mu6 C a j m) + -(uSgn C a j sgn - mu6 C a j m₀) := by ring
      have htri := v.isNonarchimedean (uSgn C a j sgn - mu6 C a j m) (-(uSgn C a j sgn - mu6 C a j m₀))
      rw [← hback, v.abv.map_neg] at htri
      rcases le_max_iff.mp htri with hok | hbad
      · exact hok
      · linarith
  have hprod_other : ∏ m ∈ Finset.univ.erase m₀, v.abv (uSgn C a j sgn - mu6 C a j m) =
      v.abv (6 : K0 C a j) := by
    calc ∏ m ∈ Finset.univ.erase m₀, v.abv (uSgn C a j sgn - mu6 C a j m)
        = ∏ m ∈ Finset.univ.erase m₀, v.abv (mu6 C a j m₀ - mu6 C a j m) :=
          Finset.prod_congr rfl fun m hm => hother m (Finset.mem_erase.mp hm).1
      _ = v.abv (∏ m ∈ Finset.univ.erase m₀, (mu6 C a j m₀ - mu6 C a j m)) := (map_prod _ _ _).symm
      _ = v.abv (6 * mu6 C a j m₀ ^ 5) := by rw [prod_erase_mu6_sub]
      _ = v.abv (6 : K0 C a j) := by rw [map_mul, map_pow, abv_mu6_eq_one, one_pow, mul_one]
  calc v.abv (uSgn C a j sgn - mu6 C a j m₀) * v.abv (6 : K0 C a j)
      = v.abv (uSgn C a j sgn - mu6 C a j m₀) *
          ∏ m ∈ Finset.univ.erase m₀, v.abv (uSgn C a j sgn - mu6 C a j m) := by rw [hprod_other]
    _ = ∏ m : Fin 6, v.abv (uSgn C a j sgn - mu6 C a j m) :=
        Finset.mul_prod_erase Finset.univ (fun m => v.abv (uSgn C a j sgn - mu6 C a j m)) (Finset.mem_univ m₀)
    _ = v.abv (∏ m : Fin 6, (uSgn C a j sgn - mu6 C a j m)) := (map_prod _ _ _).symm
    _ = v.abv (1 - x0 C a j) := by
        rw [← uSgn_six_sub_one_eq_prod, uSgn_pow_six hC ha j sgn,
          show x0 C a j - 1 = -(1 - x0 C a j) by ring, v.abv.map_neg]

lemma flagSix_contact_at_active {C a j : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (sgn : Bool)
    {v : FinPlace (K0 C a j)} (hact : isActivePlace C a j v) :
    let m₀ := placeMuIdx hC ha sgn hact
    v.abv ((flagSix m₀).pivot (markP C a j sgn)) = v.abv (pivotConst6 C a j m₀) ∧
    (¬ isBadPrime C a j v.resPrime.val →
      v.abv ((flagSix m₀).slope (markP C a j sgn)) = v.abv (1 - x0 C a j)) ∧
    (isBadPrime C a j v.resPrime.val →
      v.abv ((flagSix m₀).slope (markP C a j sgn)) ≤ (v.resPrime.val : ℝ) ^ 2 * v.abv (1 - x0 C a j)) := by
  set m₀ := placeMuIdx hC ha sgn hact
  have hm₀ := placeMuIdx_spec hC ha sgn hact
  have hmul6 := abv_uSgn_sub_mu6_mul_six hC ha sgn hact
  have hpc_ge : muThresh C a j v ≤ v.abv (pivotConst6 C a j m₀) := by
    unfold muThresh; split_ifs with hbad
    · exact (abv_pivotConst6_bounds C a j v m₀).1
    · have hp3 := (gt_five_and_not_dvd_of_not_bad v.resPrime.property hbad).1
      rw [(abv_crossCoeff6_and_pivotConst6_eq_one_of_gt_three C a j hp3 m₀).2]
  have hlin_lt : v.abv (pivotLin6 C a j m₀ * (uSgn C a j sgn - mu6 C a j m₀)) <
      v.abv (pivotConst6 C a j m₀) := by
    rw [map_mul, abv_pivotLin6_eq_one, one_mul]; exact hm₀.trans_le hpc_ge
  have hpiv : v.abv ((flagSix m₀).pivot (markP C a j sgn)) = v.abv (pivotConst6 C a j m₀) := by
    rw [flagSix_pivot_markP]
    apply le_antisymm
    · exact (v.isNonarchimedean _ _).trans (max_le le_rfl hlin_lt.le)
    · have hback : pivotConst6 C a j m₀ =
          (pivotConst6 C a j m₀ + pivotLin6 C a j m₀ * (uSgn C a j sgn - mu6 C a j m₀)) +
          -(pivotLin6 C a j m₀ * (uSgn C a j sgn - mu6 C a j m₀)) := by ring
      have htri := v.isNonarchimedean
        (pivotConst6 C a j m₀ + pivotLin6 C a j m₀ * (uSgn C a j sgn - mu6 C a j m₀))
        (-(pivotLin6 C a j m₀ * (uSgn C a j sgn - mu6 C a j m₀)))
      rw [← hback, v.abv.map_neg] at htri
      rcases le_max_iff.mp htri with hok | hbad
      · exact hok
      · linarith
  refine ⟨hpiv, ?_, ?_⟩
  · intro hnbad
    have hp3 := (gt_five_and_not_dvd_of_not_bad v.resPrime.property hnbad).1
    have h6 := (abv_two_and_three_eq_one_of_gt_three C a j hp3).2.2
    obtain ⟨hcc1, hpc1⟩ := abv_crossCoeff6_and_pivotConst6_eq_one_of_gt_three C a j hp3 m₀
    rw [h6, mul_one] at hmul6
    rw [UnimodFlag.slope, map_div₀, hpiv, hpc1, div_one, flagSix_cross_markP, map_mul, hcc1, one_mul,
      hmul6]
  · intro _
    have hp_pos : (0 : ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.property.pos
    have h6_ge := (abv_small_nat_ge_inv C a j v).2.2
    have hpc_ge' := (abv_pivotConst6_bounds C a j v m₀).1
    have hcc_le := (abv_crossCoeff6_bounds C a j v m₀).2
    have hy_le : v.abv (uSgn C a j sgn - mu6 C a j m₀) ≤ (v.resPrime.val : ℝ) * v.abv (1 - x0 C a j) := by
      have h1 : (v.resPrime.val : ℝ)⁻¹ * v.abv (uSgn C a j sgn - mu6 C a j m₀) ≤ v.abv (1 - x0 C a j) := by
        rw [← hmul6, mul_comm (v.abv (uSgn C a j sgn - mu6 C a j m₀))]
        exact mul_le_mul_of_nonneg_right h6_ge (v.abv.nonneg _)
      have h2 := mul_le_mul_of_nonneg_left h1 hp_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul] at h2
    rw [UnimodFlag.slope, map_div₀, hpiv, flagSix_cross_markP, map_mul]
    have hnum_le : v.abv (crossCoeff6 C a j m₀) * v.abv (uSgn C a j sgn - mu6 C a j m₀) ≤
        (v.resPrime.val : ℝ) * v.abv (1 - x0 C a j) :=
      (mul_le_of_le_one_left (v.abv.nonneg _) hcc_le).trans hy_le
    calc v.abv (crossCoeff6 C a j m₀) * v.abv (uSgn C a j sgn - mu6 C a j m₀) / v.abv (pivotConst6 C a j m₀)
        ≤ ((v.resPrime.val : ℝ) * v.abv (1 - x0 C a j)) / (v.resPrime.val : ℝ)⁻¹ :=
          div_le_div₀ (by positivity) hnum_le (inv_pos.mpr hp_pos) hpc_ge'
      _ = (v.resPrime.val : ℝ) ^ 2 * v.abv (1 - x0 C a j) := by rw [div_inv_eq_mul]; ring

/-! ### Complete Local Assignment (`placeFlag`, `placeC`, `placeD`, `placeWeight`) -/

def placeFlag {C a j : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (sgn : Bool)
    (v : FinPlace (K0 C a j)) : UnimodFlag :=
  if h : isActivePlace C a j v then
    flagSix (placeMuIdx hC ha sgn h)
  else if v.abv (markP C a j sgn 1) ≤ v.abv (markP C a j sgn 0) then
    coordFlag0
  else
    coordFlag1

def placeC (C a j : ℕ) (v : FinPlace (K0 C a j)) : ℝ :=
  if isActivePlace C a j v then
    if isBadPrime C a j v.resPrime.val then
      -Real.log (v.abv (1 - x0 C a j)) - 2 * Real.log (v.resPrime.val : ℝ)
    else
      -Real.log (v.abv (1 - x0 C a j))
  else 0

def placeD (C a j : ℕ) (v : FinPlace (K0 C a j)) : ℝ :=
  if isActivePlace C a j v then
    if isBadPrime C a j v.resPrime.val then
      placeC C a j v - lamBad C a j v.resPrime.val
    else
      placeC C a j v - Real.log (v.resPrime.val : ℝ)
  else if isBadPrime C a j v.resPrime.val then
    -LBad C a j v.resPrime.val
  else 0

def placeWeight {C a j : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (sgn : Bool)
    (v : FinPlace (K0 C a j)) : ℝ :=
  if h : isActivePlace C a j v then
    (if (placeMuIdx hC ha sgn h).val < 3 then lamShort else lamLong) * placeC C a j v
  else 0

lemma placeC_nonneg (C a j : ℕ) (v : FinPlace (K0 C a j)) : 0 ≤ placeC C a j v := by
  unfold placeC
  split_ifs with hact hbad
  · have hle := hact.2; rw [ite_eq_left hbad] at hle
    have hlam := lamBad_nonneg C a j v.resPrime.property
    have hlog : 0 ≤ Real.log (v.resPrime.val : ℝ) :=
      Real.log_nonneg (by exact_mod_cast v.resPrime.property.one_le)
    linarith
  · have hpos : 0 < v.abv (1 - x0 C a j) := lt_of_le_of_ne (v.abv.nonneg _) hact.1.symm
    have hlt := hact.2; rw [ite_eq_right hbad] at hlt
    exact neg_nonneg.mpr (Real.log_nonpos hpos.le hlt.le)
  · exact le_rfl

lemma placeWeight_nonneg {C a j : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (sgn : Bool)
    (v : FinPlace (K0 C a j)) : 0 ≤ placeWeight hC ha sgn v := by
  unfold placeWeight; split_ifs
  · exact mul_nonneg (by unfold lamShort; norm_num) (placeC_nonneg C a j v)
  · exact mul_nonneg (by unfold lamLong; norm_num) (placeC_nonneg C a j v)
  · exact le_rfl

lemma placeWeight_le_lamShort_mul_placeC {C a j : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (sgn : Bool)
    (v : FinPlace (K0 C a j)) :
    placeWeight hC ha sgn v ≤ lamShort * placeC C a j v := by
  unfold placeWeight
  have hc := placeC_nonneg C a j v
  unfold lamShort lamLong
  split_ifs <;> linarith

lemma lamLong_mul_placeC_le_placeWeight {C a j : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (sgn : Bool)
    (v : FinPlace (K0 C a j)) :
    lamLong * placeC C a j v ≤ placeWeight hC ha sgn v := by
  unfold placeWeight
  by_cases hact : isActivePlace C a j v
  · rw [dite_eq_left hact]
    have hc := placeC_nonneg C a j v
    unfold lamShort lamLong
    split_ifs <;> linarith
  · rw [dite_eq_right hact]
    have hc0 : placeC C a j v = 0 := by unfold placeC; rw [ite_eq_right hact]
    rw [hc0, mul_zero]

/-- At any active place `v`, `v.abv r0 = 1`, `v.abv (a * (phi0^j - s0)) = v.abv sD0`,
and `v.abv s50 * v.abv (k^2) = v.abv sD0 * v.abv (1 - x0)`. -/
lemma active_local_identities {C a j k : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (_hk : 1 ≤ k)
    (heq : k ^ 2 + C = a * Nat.fib j) {v : FinPlace (K0 C a j)} (hact : isActivePlace C a j v) :
    v.abv (r0 C a j) = 1 ∧
    v.abv ((a : K0 C a j) * (phi0 C a j ^ j - s0 C a j)) = v.abv (sD0 C a j) ∧
    v.abv (s50 C a j) * v.abv ((k : K0 C a j) ^ 2) = v.abv (sD0 C a j) * v.abv (1 - x0 C a j) ∧
    v.resPrime.val ∣ k := by
  have h1x_lt1 : v.abv (1 - x0 C a j) < 1 := active_abv_one_sub_x0_lt_one hact
  have hx_eq1 : v.abv (x0 C a j) = 1 := by
    apply le_antisymm
    · have hrew : x0 C a j = 1 + -(1 - x0 C a j) := by ring
      rw [hrew]; exact (v.isNonarchimedean _ _).trans (max_le (by simp) (by rw [v.abv.map_neg]; exact h1x_lt1.le))
    · have hrew : (1 : K0 C a j) = x0 C a j + (1 - x0 C a j) := by ring
      have htri := v.isNonarchimedean (x0 C a j) (1 - x0 C a j)
      rw [← hrew, map_one] at htri
      rcases le_max_iff.mp htri with hok | hbad
      · exact hok
      · linarith
  have hr_eq1 : v.abv (r0 C a j) = 1 := by
    unfold x0 at hx_eq1
    rw [map_div₀, map_pow, abv_phi0_eq_one, one_pow, one_div] at hx_eq1
    exact inv_eq_one.mp hx_eq1
  have ha_ne : (a : K0 C a j) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1x_lt_sD : v.abv (1 - x0 C a j) < v.abv (sD0 C a j) := by
    by_cases hbad : isBadPrime C a j v.resPrime.val
    · have hp1 : (1 : ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.property.one_lt
      have hp_pos : (0 : ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.property.pos
      have hle := active_abv_one_sub_x0_lt_pow hact hbad
      set eA : ℕ := padicValNat v.resPrime.val a
      set eD : ℕ := padicValNat v.resPrime.val (deltaZ C a j).natAbs
      have hsq_lt : v.abv (1 - x0 C a j) ^ 2 < v.abv (sD0 C a j) ^ 2 := by
        rw [abv_sD0_sq hC ha j v]
        have h1 : v.abv (1 - x0 C a j) ^ 2 ≤ ((v.resPrime.val : ℝ) ^ (-(16 + 2 * (eA : ℝ) + 2 * (eD : ℝ)))) ^ 2 :=
          pow_le_pow_left₀ (v.abv.nonneg _) hle 2
        rw [← Real.rpow_natCast ((v.resPrime.val : ℝ) ^ _), ← Real.rpow_mul hp_pos.le] at h1
        have h2 : (v.resPrime.val : ℝ) ^ (-(16 + 2 * (eA : ℝ) + 2 * (eD : ℝ)) * (2 : ℕ)) <
            (v.resPrime.val : ℝ) ^ (-(eD : ℝ)) := by
          refine Real.rpow_lt_rpow_of_exponent_lt hp1 ?_
          have : (0 : ℝ) ≤ eA := Nat.cast_nonneg _
          have : (0 : ℝ) ≤ eD := Nat.cast_nonneg _
          push_cast; linarith
        rw [← Real.rpow_intCast]; simp only [Int.cast_neg, Int.cast_natCast]
        exact h1.trans_lt h2
      nlinarith [v.abv.nonneg (1 - x0 C a j), v.abv.nonneg (sD0 C a j)]
    · have hndD := (gt_five_and_not_dvd_of_not_bad v.resPrime.property hbad).2.2.2
      rw [abv_sD0_eq_one_of_not_dvd hC ha j hndD]; exact h1x_lt1
  have hshift : (a : K0 C a j) * (phi0 C a j ^ j - s0 C a j) =
      -((a : K0 C a j) * r0 C a j) * (1 - x0 C a j) + sD0 C a j := by
    have hdiff : (a : K0 C a j) * (r0 C a j - s0 C a j) = sD0 C a j := by
      rw [r0_sub_s0 ha j, mul_div_cancel₀ _ ha_ne]
    have hrx : r0 C a j * (1 - x0 C a j) = r0 C a j - phi0 C a j ^ j := by
      unfold x0; field_simp [r0_ne_zero ha j]
    linear_combination (a : K0 C a j) * hrx + hdiff
  have hterm_lt : v.abv (-((a : K0 C a j) * r0 C a j) * (1 - x0 C a j)) < v.abv (sD0 C a j) := by
    rw [map_mul, v.abv.map_neg, map_mul, hr_eq1, mul_one]
    exact (mul_le_of_le_one_left (v.abv.nonneg _) (v.abv_le_one (a : 𝓞 (K0 C a j)))).trans_lt h1x_lt_sD
  have hphi_s : v.abv ((a : K0 C a j) * (phi0 C a j ^ j - s0 C a j)) = v.abv (sD0 C a j) := by
    rw [hshift]
    apply le_antisymm
    · exact (v.isNonarchimedean _ _).trans (max_le hterm_lt.le le_rfl)
    · have hback : sD0 C a j = (-((a : K0 C a j) * r0 C a j) * (1 - x0 C a j) + sD0 C a j) +
          ((a : K0 C a j) * r0 C a j) * (1 - x0 C a j) := by ring
      have htri := v.isNonarchimedean
        (-((a : K0 C a j) * r0 C a j) * (1 - x0 C a j) + sD0 C a j)
        (((a : K0 C a j) * r0 C a j) * (1 - x0 C a j))
      rw [← hback] at htri
      have hpos_lt : v.abv (((a : K0 C a j) * r0 C a j) * (1 - x0 C a j)) < v.abv (sD0 C a j) := by
        simpa [v.abv.map_neg, neg_mul] using hterm_lt
      rcases le_max_iff.mp htri with hok | hbad
      · exact hok
      · linarith
  have hk_eq : v.abv (s50 C a j) * v.abv ((k : K0 C a j) ^ 2) =
      v.abv (sD0 C a j) * v.abv (1 - x0 C a j) := by
    have hid := congrArg (fun z => (a : K0 C a j) * z) (one_sub_x0_eq ha heq)
    have hrew : (a : K0 C a j) * ((a : K0 C a j) * r0 C a j * (phi0 C a j ^ j - s0 C a j) * (1 - x0 C a j)) =
        (a : K0 C a j) * r0 C a j * ((a : K0 C a j) * (phi0 C a j ^ j - s0 C a j)) * (1 - x0 C a j) := by ring
    have hrew2 : (a : K0 C a j) * (-s50 C a j * phi0 C a j ^ j * (k : K0 C a j) ^ 2) =
        -(a : K0 C a j) * phi0 C a j ^ j * (s50 C a j * (k : K0 C a j) ^ 2) := by ring
    rw [hrew, hrew2] at hid
    have habv := congrArg v.abv hid
    simp only [map_mul, v.abv.map_neg, map_pow, abv_phi0_eq_one, one_pow, mul_one, hr_eq1, hphi_s] at habv
    have ha_pos : 0 < v.abv (a : K0 C a j) := v.abv.pos ha_ne
    rw [map_pow]
    nlinarith
  have hdvd_k : v.resPrime.val ∣ k := by
    by_contra hnd
    have hk1 : v.abv ((k : K0 C a j) ^ 2) = 1 := by
      rw [map_pow, abv_natCast_eq_one_of_not_dvd v hnd, one_pow]
    rw [hk1, mul_one] at hk_eq
    have h5_ge : (v.resPrime.val : ℝ)⁻¹ ≤ v.abv (s50 C a j) := by
      have hp1 : (1 : ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.property.one_le
      have hinv_le1 : (v.resPrime.val : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
      have hinv_sq : ((v.resPrime.val : ℝ)⁻¹) ^ 2 ≤ (v.resPrime.val : ℝ)⁻¹ := by
        rw [sq]; exact mul_le_of_le_one_right (by positivity) hinv_le1
      have h5sq : v.abv (s50 C a j) ^ 2 = v.abv (5 : K0 C a j) := by rw [← map_pow, s50_sq]
      have h5v : (v.resPrime.val : ℝ)⁻¹ ≤ v.abv (5 : K0 C a j) := by
        by_cases hp5 : v.resPrime.val = 5
        · have hcast : (5 : K0 C a j) = (v.resPrime.val : K0 C a j) := by exact_mod_cast hp5.symm
          rw [hcast, v.abv_resPrime]
        · have hnd5 : ¬ v.resPrime.val ∣ 5 := fun hd =>
            hp5 ((Nat.prime_five.eq_one_or_self_of_dvd v.resPrime.val hd).resolve_left v.resPrime.property.ne_one)
          have h51 : v.abv (5 : K0 C a j) = 1 := by simpa using abv_natCast_eq_one_of_not_dvd v hnd5
          rw [h51]; exact hinv_le1
      nlinarith [v.abv.nonneg (s50 C a j)]
    have hlt_5 : v.abv (sD0 C a j) * v.abv (1 - x0 C a j) < v.abv (s50 C a j) := by
      by_cases hbad : isBadPrime C a j v.resPrime.val
      · have h1x_lt := active_abv_one_sub_x0_lt_thresh_six hact
        unfold muThresh at h1x_lt; rw [ite_eq_left hbad] at h1x_lt
        have hp1 : (1 : ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.property.one_lt
        have hinv_lt1 : (v.resPrime.val : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
        have hpow6_lt : ((v.resPrime.val : ℝ)⁻¹) ^ 6 < (v.resPrime.val : ℝ)⁻¹ := by
          have : ((v.resPrime.val : ℝ)⁻¹) ^ 5 < 1 := pow_lt_one₀ (by positivity) hinv_lt1 (by norm_num)
          have hpos : (0 : ℝ) < (v.resPrime.val : ℝ)⁻¹ := by positivity
          calc ((v.resPrime.val : ℝ)⁻¹) ^ 6 = (v.resPrime.val : ℝ)⁻¹ * ((v.resPrime.val : ℝ)⁻¹) ^ 5 := by ring
            _ < (v.resPrime.val : ℝ)⁻¹ * 1 := mul_lt_mul_of_pos_left this hpos
            _ = (v.resPrime.val : ℝ)⁻¹ := mul_one _
        calc v.abv (sD0 C a j) * v.abv (1 - x0 C a j)
            ≤ 1 * v.abv (1 - x0 C a j) := mul_le_mul_of_nonneg_right (abv_sD0_le_one C a j v) (v.abv.nonneg _)
          _ = v.abv (1 - x0 C a j) := one_mul _
          _ < ((v.resPrime.val : ℝ)⁻¹) ^ 6 := h1x_lt
          _ < (v.resPrime.val : ℝ)⁻¹ := hpow6_lt
          _ ≤ v.abv (s50 C a j) := h5_ge
      · have hne5 := (gt_five_and_not_dvd_of_not_bad v.resPrime.property hbad).2.1
        rw [abv_s50_eq_one_of_ne_five C a j hne5]
        calc v.abv (sD0 C a j) * v.abv (1 - x0 C a j)
            ≤ 1 * v.abv (1 - x0 C a j) := mul_le_mul_of_nonneg_right (abv_sD0_le_one C a j v) (v.abv.nonneg _)
          _ = v.abv (1 - x0 C a j) := one_mul _
          _ < 1 := h1x_lt1
    linarith
  exact ⟨hr_eq1, hphi_s, hk_eq, hdvd_k⟩

/-- At EVERY active place `v`, `placeC v / 2 ≤ placeD v`! -/
theorem placeC_half_le_placeD {C a j k : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (hk : 1 ≤ k)
    (heq : k ^ 2 + C = a * Nat.fib j) {v : FinPlace (K0 C a j)} (hact : isActivePlace C a j v) :
    placeC C a j v / 2 ≤ placeD C a j v := by
  unfold placeD
  rw [ite_eq_left hact]
  by_cases hbad : isBadPrime C a j v.resPrime.val
  · rw [ite_eq_left hbad]
    have hle := hact.2; rw [ite_eq_left hbad] at hle
    have hc : placeC C a j v = -Real.log (v.abv (1 - x0 C a j)) - 2 * Real.log (v.resPrime.val : ℝ) := by
      unfold placeC; rw [ite_eq_left hact, ite_eq_left hbad]
    have hlogp : 0 ≤ Real.log (v.resPrime.val : ℝ) :=
      Real.log_nonneg (by exact_mod_cast v.resPrime.property.one_le)
    linarith
  · rw [ite_eq_right hbad]
    obtain ⟨_, _, hk_eq, hdvd_k⟩ := active_local_identities hC ha hk heq hact
    obtain ⟨_, hne5, _, hndD⟩ := gt_five_and_not_dvd_of_not_bad v.resPrime.property hbad
    rw [abv_s50_eq_one_of_ne_five C a j hne5, abv_sD0_eq_one_of_not_dvd hC ha j hndD,
      one_mul, one_mul] at hk_eq
    have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
    have hv1 : 1 ≤ padicValNat v.resPrime.val k := one_le_padicValNat_of_dvd (by omega) hdvd_k
    have h1x_eq : v.abv (1 - x0 C a j) =
        ((v.resPrime.val : ℝ) ^ (-(padicValNat v.resPrime.val k : ℤ))) ^ 2 := by
      rw [← hk_eq, map_pow, abv_natCast_eq_padicVal v (by omega)]
    have hc : placeC C a j v = 2 * (padicValNat v.resPrime.val k : ℝ) * Real.log (v.resPrime.val : ℝ) := by
      unfold placeC; rw [ite_eq_left hact, ite_eq_right hbad, h1x_eq, Real.log_pow,
        Real.log_zpow]
      simp only [Int.cast_neg, Int.cast_natCast, Nat.cast_ofNat]; ring
    have hv1R : (1 : ℝ) ≤ (padicValNat v.resPrime.val k : ℝ) := by exact_mod_cast hv1
    have hlogp : 0 ≤ Real.log (v.resPrime.val : ℝ) :=
      Real.log_nonneg (by exact_mod_cast v.resPrime.property.one_le)
    rw [hc]; nlinarith

/-- Slope pivot nonvanishing, integrality, and contact at ALL finite places `v`. -/
theorem placeSlope_integral_and_contact {C a j : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (sgn : Bool)
    (v : FinPlace (K0 C a j)) :
    (placeFlag hC ha sgn v).pivot (markP C a j sgn) ≠ 0 ∧
    v.abv ((placeFlag hC ha sgn v).slope (markP C a j sgn)) ≤ 1 ∧
    ((placeFlag hC ha sgn v).slope (markP C a j sgn) = 0 ∨
      placeC C a j v ≤ -Real.log (v.abv ((placeFlag hC ha sgn v).slope (markP C a j sgn)))) := by
  unfold placeFlag placeC
  by_cases hact : isActivePlace C a j v
  · rw [dite_eq_left hact, ite_eq_left hact]
    set m₀ := placeMuIdx hC ha sgn hact
    obtain ⟨hpiv, hgood_sl, hbad_sl⟩ := flagSix_contact_at_active hC ha sgn hact
    have hpiv_pos : 0 < v.abv ((flagSix m₀).pivot (markP C a j sgn)) := by
      rw [hpiv]
      exact lt_of_lt_of_le (inv_pos.mpr (by exact_mod_cast v.resPrime.property.pos))
        (abv_pivotConst6_bounds C a j v m₀).1
    have hpiv_ne : (flagSix m₀).pivot (markP C a j sgn) ≠ 0 :=
      fun h0 => by rw [h0, map_zero] at hpiv_pos; exact lt_irrefl 0 hpiv_pos
    by_cases hbad : isBadPrime C a j v.resPrime.val
    · rw [ite_eq_left hbad]
      have hsl_le := hbad_sl hbad
      have hp_pos : (0 : ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.property.pos
      have hp1 : (1 : ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.property.one_lt
      have h1x_le := active_abv_one_sub_x0_lt_pow hact hbad
      have hsl_le1 : v.abv ((flagSix m₀).slope (markP C a j sgn)) ≤ 1 := by
        have hpow_le : (v.resPrime.val : ℝ) ^ (-(16 + 2 * (padicValNat v.resPrime.val a : ℝ) +
            2 * (padicValNat v.resPrime.val (deltaZ C a j).natAbs : ℝ))) ≤
            (v.resPrime.val : ℝ) ^ (-2 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
          have : (0 : ℝ) ≤ padicValNat v.resPrime.val a := Nat.cast_nonneg _
          have : (0 : ℝ) ≤ padicValNat v.resPrime.val (deltaZ C a j).natAbs := Nat.cast_nonneg _
          linarith
        have hprod1 : (v.resPrime.val : ℝ) ^ 2 * (v.resPrime.val : ℝ) ^ (-2 : ℝ) = 1 := by
          rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two, sq]
          exact mul_inv_cancel₀ (mul_ne_zero hp_pos.ne' hp_pos.ne')
        calc v.abv ((flagSix m₀).slope (markP C a j sgn))
            ≤ (v.resPrime.val : ℝ) ^ 2 * v.abv (1 - x0 C a j) := hsl_le
          _ ≤ (v.resPrime.val : ℝ) ^ 2 * (v.resPrime.val : ℝ) ^ (-2 : ℝ) :=
              mul_le_mul_of_nonneg_left (h1x_le.trans hpow_le) (by positivity)
          _ = 1 := hprod1
      refine ⟨hpiv_ne, hsl_le1, ?_⟩
      by_cases hs0 : (flagSix m₀).slope (markP C a j sgn) = 0
      · exact Or.inl hs0
      · refine Or.inr ?_
        have hs_pos : 0 < v.abv ((flagSix m₀).slope (markP C a j sgn)) := v.abv.pos hs0
        have h1x_pos : 0 < v.abv (1 - x0 C a j) := lt_of_le_of_ne (v.abv.nonneg _) hact.1.symm
        have hlog := Real.log_le_log hs_pos hsl_le
        rw [Real.log_mul (pow_pos hp_pos 2).ne' h1x_pos.ne', Real.log_pow] at hlog
        push_cast at hlog; linarith
    · rw [ite_eq_right hbad]
      have hsl_eq := hgood_sl hbad
      have hlt1 : v.abv (1 - x0 C a j) < 1 := active_abv_one_sub_x0_lt_one hact
      refine ⟨hpiv_ne, by rw [hsl_eq]; exact hlt1.le, Or.inr (by rw [hsl_eq])⟩
  · rw [dite_eq_right hact, ite_eq_right hact]
    have hmax_pos := max_abv_pos_of_ne_zero v (markP_ne_zero C a j sgn)
    by_cases hle : v.abv (markP C a j sgn 1) ≤ v.abv (markP C a j sgn 0)
    · rw [ite_eq_left hle]
      have h0pos : 0 < v.abv (markP C a j sgn 0) := by rwa [max_eq_left hle] at hmax_pos
      have h0ne : markP C a j sgn 0 ≠ 0 := fun h0 => by rw [h0, map_zero] at h0pos; exact lt_irrefl 0 h0pos
      have hpiv : coordFlag0.pivot (markP C a j sgn) = markP C a j sgn 0 := by simp [coordFlag0, UnimodFlag.pivot]
      have hcross : coordFlag0.cross (markP C a j sgn) = markP C a j sgn 1 := by simp [coordFlag0, UnimodFlag.cross]
      have hsl : v.abv (coordFlag0.slope (markP C a j sgn)) ≤ 1 := by
        rw [UnimodFlag.slope, hcross, hpiv, map_div₀, div_le_one h0pos]; exact hle
      refine ⟨hpiv ▸ h0ne, hsl, ?_⟩
      by_cases hs0 : coordFlag0.slope (markP C a j sgn) = 0
      · exact Or.inl hs0
      · exact Or.inr (neg_nonneg.mpr (Real.log_nonpos (v.abv.pos hs0).le hsl))
    · rw [ite_eq_right hle]
      have hlt : v.abv (markP C a j sgn 0) < v.abv (markP C a j sgn 1) := not_le.mp hle
      have h1pos : 0 < v.abv (markP C a j sgn 1) := by rwa [max_eq_right hlt.le] at hmax_pos
      have h1ne : markP C a j sgn 1 ≠ 0 := fun h1 => by rw [h1, map_zero] at h1pos; exact lt_irrefl 0 h1pos
      have hpiv : coordFlag1.pivot (markP C a j sgn) = markP C a j sgn 1 := by simp [coordFlag1, UnimodFlag.pivot]
      have hcross : coordFlag1.cross (markP C a j sgn) = -markP C a j sgn 0 := by simp [coordFlag1, UnimodFlag.cross]
      have hsl : v.abv (coordFlag1.slope (markP C a j sgn)) ≤ 1 := by
        rw [UnimodFlag.slope, hcross, hpiv, map_div₀, v.abv.map_neg, div_le_one h1pos]; exact hlt.le
      refine ⟨hpiv ▸ h1ne, hsl, ?_⟩
      by_cases hs0 : coordFlag1.slope (markP C a j sgn) = 0
      · exact Or.inl hs0
      · exact Or.inr (neg_nonneg.mpr (Real.log_nonpos (v.abv.pos hs0).le hsl))

/-! ## Section 3 · Local Fontaine Derivative Bounds (`placeD_le_val_D`) at ALL Primes -/

section LocalDerivativeBounds

open OAI.NumberTheory.Transcendence.Arith.Local

variable {p : Nat.Primes} (F : Fontaine p)

private lemma norm_D_sum_sub_le_of_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ_[p])
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ i ∈ s, ‖f i‖ ≤ R) :
    ‖F.D (∑ i ∈ s, f i) - ∑ i ∈ s, F.D (f i)‖ ≤ R := by
  induction s using Finset.induction_on with
  | empty => simp [hR]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsum_le : ‖∑ i ∈ s', f i‖ ≤ R :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hR fun i hi =>
        hf i (Finset.mem_insert_of_mem hi)
    have hadd := F.D_add (f a) (∑ i ∈ s', f i)
    have hsplit : F.D (f a + ∑ i ∈ s', f i) - (F.D (f a) + ∑ i ∈ s', F.D (f i)) =
        (F.D (f a + ∑ i ∈ s', f i) - F.D (f a) - F.D (∑ i ∈ s', f i)) +
        (F.D (∑ i ∈ s', f i) - ∑ i ∈ s', F.D (f i)) := by ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hadd.trans (max_le (hf a (Finset.mem_insert_self a s')) hsum_le)
    · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

private lemma norm_D_add_le {a b : ℂ_[p]} {B : ℝ}
    (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (hDa : ‖F.D a‖ ≤ B) (hDb : ‖F.D b‖ ≤ B) :
    ‖F.D (a + b)‖ ≤ B := by
  have h1 := F.D_add a b
  have hrew : F.D (a + b) = (F.D (a + b) - F.D a - F.D b) + (F.D a + F.D b) := by ring
  rw [hrew]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact h1.trans (max_le ha hb)
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hDa hDb)

private lemma norm_D_neg_le {a : ℂ_[p]} {B : ℝ} (ha : ‖a‖ ≤ B) (hDa : ‖F.D a‖ ≤ B) :
    ‖F.D (-a)‖ ≤ B := by
  have h1 := TwoBand.Height.norm_D_neg_add_le F a
  have hrew : F.D (-a) = (F.D (-a) + F.D a) + (-F.D a) := by ring
  rw [hrew]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.trans ha) ?_)
  rwa [norm_neg]

private lemma norm_D_sub_le_bound {a b : ℂ_[p]} {B : ℝ}
    (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (hDa : ‖F.D a‖ ≤ B) (hDb : ‖F.D b‖ ≤ B) :
    ‖F.D (a - b)‖ ≤ B := by
  rw [sub_eq_add_neg]
  exact norm_D_add_le F ha (by rwa [norm_neg]) hDa (norm_D_neg_le F hb hDb)

private lemma norm_D_mul_le_bound {a b : ℂ_[p]} {B : ℝ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hB : 1 ≤ B) (hDa : ‖F.D a‖ ≤ B) (hDb : ‖F.D b‖ ≤ B) :
    ‖F.D (a * b)‖ ≤ B := by
  have h1 := F.D_mul a b
  have hrew : F.D (a * b) = (F.D (a * b) - a * F.D b - b * F.D a) + (a * F.D b + b * F.D a) := by
    ring
  rw [hrew]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact h1.trans (((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb).trans hB)
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hDb
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans hDa

private lemma norm_D_mul_sharp {a b : ℂ_[p]} {C : ℝ}
    (ha : ‖a‖ ≤ 1) (hDa : ‖F.D a‖ ≤ 1) (hb : ‖b‖ ≤ C) (hDb : ‖F.D b‖ ≤ C) :
    ‖F.D (a * b)‖ ≤ C := by
  have h1 := F.D_mul a b
  have hrew : F.D (a * b) = (F.D (a * b) - a * F.D b - b * F.D a) + (a * F.D b + b * F.D a) := by
    ring
  rw [hrew]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact h1.trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb)
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hDb
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hDa).trans hb

private lemma norm_D_mul_general {a b : ℂ_[p]} {M : ℝ}
    (h1 : ‖a‖ * ‖b‖ ≤ M) (h2 : ‖a‖ * ‖F.D b‖ ≤ M) (h3 : ‖b‖ * ‖F.D a‖ ≤ M) :
    ‖F.D (a * b)‖ ≤ M := by
  have hmul := F.D_mul a b
  have hrew : F.D (a * b) = (F.D (a * b) - a * F.D b - b * F.D a) + (a * F.D b + b * F.D a) := by ring
  rw [hrew]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hmul.trans h1) ?_)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact h2
  · rw [norm_mul]; exact h3

include F in
private lemma norm_intCast_le_one (z : ℤ) : ‖(z : ℂ_[p])‖ ≤ 1 := by
  cases z with
  | ofNat n => simpa using TwoBand.Height.norm_natCast_le_one F n
  | negSucc n =>
    rw [Int.cast_negSucc, norm_neg]
    simpa [Nat.cast_add, Nat.cast_one] using TwoBand.Height.norm_natCast_le_one F (n + 1)

private lemma norm_D_intCast_le_one (z : ℤ) : ‖F.D (z : ℂ_[p])‖ ≤ 1 := by
  cases z with
  | ofNat n => simpa using TwoBand.Height.norm_D_natCast_le_one F n
  | negSucc n =>
    rw [Int.cast_negSucc]
    exact norm_D_neg_le F
      (by simpa [Nat.cast_add, Nat.cast_one] using TwoBand.Height.norm_natCast_le_one F (n + 1))
      (by simpa [Nat.cast_add, Nat.cast_one] using TwoBand.Height.norm_D_natCast_le_one F (n + 1))

private lemma norm_D_prime_pow_le {j : ℕ} (hj : 1 ≤ j) :
    ‖F.D ((p.val : ℂ_[p]) ^ j)‖ ≤ (p.val : ℝ) * ‖(p.val : ℂ_[p]) ^ j‖ := by
  have hpow := TwoBand.Height.norm_D_pow_sub_le F j (p.val : ℂ_[p])
  rw [TwoBand.Height.D_p_eq_one F, mul_one] at hpow
  have hrew : F.D ((p.val : ℂ_[p]) ^ j) =
      (F.D ((p.val : ℂ_[p]) ^ j) - (j : ℂ_[p]) * (p.val : ℂ_[p]) ^ (j - 1)) +
      (j : ℂ_[p]) * (p.val : ℂ_[p]) ^ (j - 1) := by ring
  rw [hrew]
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
  have hnorm_p : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ :=
    OAI.NumberTheory.Transcendence.Arith.Local.norm_p p.val ℂ_[p]
  have hshift : ‖(p.val : ℂ_[p])‖ ^ (j - 1) = (p.val : ℝ) * ‖(p.val : ℂ_[p]) ^ j‖ := by
    rw [norm_pow, hnorm_p]
    have hj_eq : j = (j - 1) + 1 := by omega
    conv_rhs => rw [hj_eq, pow_succ]
    field_simp [hp_pos.ne']
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine hpow.trans ?_; rw [norm_pow]
    nlinarith [pow_nonneg (norm_nonneg (p.val : ℂ_[p])) j]
  · rw [norm_mul, norm_pow, hshift]
    exact mul_le_of_le_one_left (by positivity) (TwoBand.Height.norm_natCast_le_one F j)

include F in
private lemma norm_natCast_eq_one_of_not_dvd {m : ℕ} (hnd : ¬ p.val ∣ m) :
    ‖(m : ℂ_[p])‖ = 1 := by
  apply le_antisymm (TwoBand.Height.norm_natCast_le_one F m)
  have hcop : Nat.Coprime p.val m := p.prop.coprime_iff_not_dvd.mpr hnd
  have hbez : (1 : ℤ) = (p.val : ℤ) * Nat.gcdA p.val m + (m : ℤ) * Nat.gcdB p.val m := by
    simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab p.val m
  have hbezC : (1 : ℂ_[p]) = (p.val : ℂ_[p]) * (Nat.gcdA p.val m : ℂ_[p]) +
      (m : ℂ_[p]) * (Nat.gcdB p.val m : ℂ_[p]) := by exact_mod_cast hbez
  have htri := IsUltrametricDist.norm_add_le_max
    ((p.val : ℂ_[p]) * (Nat.gcdA p.val m : ℂ_[p]))
    ((m : ℂ_[p]) * (Nat.gcdB p.val m : ℂ_[p]))
  rw [← hbezC, norm_one] at htri
  have hnorm_p : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ :=
    OAI.NumberTheory.Transcendence.Arith.Local.norm_p p.val ℂ_[p]
  have hp_lt1 : ‖(p.val : ℂ_[p]) * (Nat.gcdA p.val m : ℂ_[p])‖ < 1 := by
    rw [norm_mul, hnorm_p]
    have hinv_lt : (p.val : ℝ)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; exact_mod_cast p.prop.one_lt
    calc (p.val : ℝ)⁻¹ * ‖(Nat.gcdA p.val m : ℂ_[p])‖
        ≤ (p.val : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (norm_intCast_le_one F _) (by positivity)
      _ < 1 := by linarith
  rcases le_max_iff.mp htri with hbad | hok
  · exfalso; linarith
  · rw [norm_mul] at hok
    calc (1 : ℝ) ≤ ‖(m : ℂ_[p])‖ * ‖(Nat.gcdB p.val m : ℂ_[p])‖ := hok
      _ ≤ ‖(m : ℂ_[p])‖ * 1 := mul_le_mul_of_nonneg_left (norm_intCast_le_one F _) (norm_nonneg _)
      _ = ‖(m : ℂ_[p])‖ := mul_one _

private lemma norm_D_natCast_le_p_mul {m : ℕ} (hm0 : m ≠ 0) :
    ‖F.D (m : ℂ_[p])‖ ≤ (p.val : ℝ) * ‖(m : ℂ_[p])‖ := by
  by_cases hdvd : p.val ∣ m
  · have : Fact p.val.Prime := ⟨p.prop⟩
    set j := padicValNat p.val m
    have hj1 : 1 ≤ j := one_le_padicValNat_of_dvd hm0 hdvd
    set m₀ := m / p.val ^ j
    have hfac : p.val ^ j * m₀ = m := Nat.mul_div_cancel' pow_padicValNat_dvd
    have hm₀_ndvd : ¬ p.val ∣ m₀ := by
      intro ⟨t, ht⟩
      have hpow : p.val ^ (j + 1) ∣ m := ⟨t, by
        calc m = p.val ^ j * m₀ := hfac.symm
          _ = p.val ^ j * (p.val * t) := by rw [ht]
          _ = p.val ^ (j + 1) * t := by rw [pow_succ]; ring⟩
      have hle := (padicValNat_dvd_iff_le hm0).mp hpow
      omega
    have hm₀_norm : ‖(m₀ : ℂ_[p])‖ = 1 := norm_natCast_eq_one_of_not_dvd F hm₀_ndvd
    have hcast : (m : ℂ_[p]) = (m₀ : ℂ_[p]) * (p.val : ℂ_[p]) ^ j := by
      rw [← hfac]; push_cast; ring
    rw [hcast, norm_mul, hm₀_norm, one_mul]
    have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
    exact norm_D_mul_sharp F hm₀_norm.le (TwoBand.Height.norm_D_natCast_le_one F m₀)
      (by nlinarith [norm_nonneg ((p.val : ℂ_[p]) ^ j)]) (norm_D_prime_pow_le F hj1)
  · rw [norm_natCast_eq_one_of_not_dvd F hdvd, mul_one]
    exact (TwoBand.Height.norm_D_natCast_le_one F m).trans (by exact_mod_cast p.prop.one_le)

private lemma norm_D_zeta0_le_p {C a j : ℕ} (σ : K0 C a j →+* ℂ_[p]) (hζ : ‖σ (zeta0 C a j)‖ = 1) :
    ‖F.D (σ (zeta0 C a j))‖ ≤ (p.val : ℝ) := by
  let Pζ : ℤ[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hroot : (Pζ.map (Int.castRingHom ℂ_[p])).eval (σ (zeta0 C a j)) = 0 := by
    simp only [Pζ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have := congrArg σ (zeta0_sq_add C a j); simpa using this
  have hderiv : (Pζ.derivative.map (Int.castRingHom ℂ_[p])).eval (σ (zeta0 C a j)) =
      2 * σ (zeta0 C a j) + 1 := by
    have hd : Pζ.derivative = 2 * Polynomial.X + 1 := by dsimp [Pζ]; simp [Polynomial.derivative_pow]
    rw [hd]; simp
  have h := TwoBand.Height.norm_deriv_mul_D_le_one_of_int_poly F Pζ hζ.le hroot
  rw [hderiv, norm_mul] at h
  have hsq : ‖2 * σ (zeta0 C a j) + 1‖ ^ 2 = ‖(3 : ℂ_[p])‖ := by
    have heq : (2 * σ (zeta0 C a j) + 1) ^ 2 = -(3 : ℂ_[p]) := by
      have hz := congrArg σ (zeta0_sq_add C a j)
      simp only [map_add, map_pow, map_one, map_zero] at hz
      linear_combination 4 * hz
    rw [← norm_pow, heq, norm_neg]
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
  have h3_ge : (p.val : ℝ)⁻¹ ≤ ‖(3 : ℂ_[p])‖ := by
    by_cases hp3 : p.val = 3
    · have hnorm_p : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ :=
        OAI.NumberTheory.Transcendence.Arith.Local.norm_p p.val ℂ_[p]
      have h3_eq : (3 : ℂ_[p]) = (p.val : ℂ_[p]) := by exact_mod_cast hp3.symm
      rw [h3_eq, hnorm_p]
    · have hnd3 : ¬ p.val ∣ 3 := fun hd =>
        hp3 ((Nat.prime_three.eq_one_or_self_of_dvd p.val hd).resolve_left p.prop.ne_one)
      have h3_1 : ‖(3 : ℂ_[p])‖ = 1 := by simpa using norm_natCast_eq_one_of_not_dvd F hnd3
      rw [h3_1]; exact inv_le_one_of_one_le₀ hp1
  have hge : (p.val : ℝ)⁻¹ ≤ ‖2 * σ (zeta0 C a j) + 1‖ := by
    have hinv_le : ((p.val : ℝ)⁻¹) ^ 2 ≤ (p.val : ℝ)⁻¹ := by
      rw [sq]; exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hp1)
    nlinarith [norm_nonneg (2 * σ (zeta0 C a j) + 1)]
  have hmul : (p.val : ℝ)⁻¹ * ‖F.D (σ (zeta0 C a j))‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hge (norm_nonneg _)).trans h
  have := mul_le_mul_of_nonneg_left hmul hp_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul, mul_one] at this

private lemma norm_D_zeta0_of_ne_three {C a j : ℕ} (σ : K0 C a j →+* ℂ_[p])
    (h3 : ‖(3 : ℂ_[p])‖ = 1) (hζ : ‖σ (zeta0 C a j)‖ ≤ 1) :
    ‖F.D (σ (zeta0 C a j))‖ ≤ 1 := by
  let Pζ : ℤ[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hroot : (Pζ.map (Int.castRingHom ℂ_[p])).eval (σ (zeta0 C a j)) = 0 := by
    simp only [Pζ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have := congrArg σ (zeta0_sq_add C a j); simpa using this
  have hderiv : (Pζ.derivative.map (Int.castRingHom ℂ_[p])).eval (σ (zeta0 C a j)) =
      2 * σ (zeta0 C a j) + 1 := by
    have hd : Pζ.derivative = 2 * Polynomial.X + 1 := by dsimp [Pζ]; simp [Polynomial.derivative_pow]
    rw [hd]; simp
  have hunram : ‖(Pζ.derivative.map (Int.castRingHom ℂ_[p])).eval (σ (zeta0 C a j))‖ = 1 := by
    rw [hderiv]
    have hsq : (2 * σ (zeta0 C a j) + 1) ^ 2 = -(3 : ℂ_[p]) := by
      have hz := congrArg σ (zeta0_sq_add C a j)
      simp only [map_add, map_pow, map_one, map_zero] at hz
      linear_combination 4 * hz
    have hnsq : ‖2 * σ (zeta0 C a j) + 1‖ ^ 2 = 1 := by rw [← norm_pow, hsq, norm_neg, h3]
    nlinarith [norm_nonneg (2 * σ (zeta0 C a j) + 1)]
  exact TwoBand.Height.norm_D_le_one_of_unram_int_root F Pζ hζ hroot hunram

private lemma norm_D_s50_le_p {C a j : ℕ} (σ : K0 C a j →+* ℂ_[p]) (hs5_le : ‖σ (s50 C a j)‖ ≤ 1) :
    ‖F.D (σ (s50 C a j))‖ ≤ (p.val : ℝ) := by
  let P5 : ℤ[X] := Polynomial.X ^ 2 - 5
  have hroot : (P5.map (Int.castRingHom ℂ_[p])).eval (σ (s50 C a j)) = 0 := by
    simp [P5, ← map_pow, s50_sq, map_ofNat]
  have hderiv : (P5.derivative.map (Int.castRingHom ℂ_[p])).eval (σ (s50 C a j)) =
      2 * σ (s50 C a j) := by
    have hd : P5.derivative = 2 * Polynomial.X := by dsimp [P5]; simp [Polynomial.derivative_pow]
    rw [hd]; simp
  have h := TwoBand.Height.norm_deriv_mul_D_le_one_of_int_poly F P5 hs5_le hroot
  rw [hderiv, norm_mul, norm_mul] at h
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
  have hinv_le1 : (p.val : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
  have h2s5_ge : (p.val : ℝ)⁻¹ ≤ ‖(2 : ℂ_[p])‖ * ‖σ (s50 C a j)‖ := by
    have hnorm_p : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ :=
      OAI.NumberTheory.Transcendence.Arith.Local.norm_p p.val ℂ_[p]
    by_cases hp2 : p.val = 2
    · have h2eq : (2 : ℂ_[p]) = (p.val : ℂ_[p]) := by exact_mod_cast hp2.symm
      have h51 : ‖(5 : ℂ_[p])‖ = 1 := norm_natCast_eq_one_of_not_dvd F (by rw [hp2]; decide)
      have hs51 : ‖σ (s50 C a j)‖ = 1 := by
        have hsq : ‖σ (s50 C a j)‖ ^ 2 = 1 := by rw [← norm_pow, ← map_pow, s50_sq, map_ofNat, h51]
        nlinarith [norm_nonneg (σ (s50 C a j))]
      rw [h2eq, hnorm_p, hs51, mul_one]
    · have hnd2 : ¬ p.val ∣ 2 := fun hd =>
        hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p.val hd).resolve_left p.prop.ne_one)
      have h21 : ‖(2 : ℂ_[p])‖ = 1 := norm_natCast_eq_one_of_not_dvd F hnd2
      rw [h21, one_mul]
      by_cases hp5 : p.val = 5
      · have h5eq : (5 : ℂ_[p]) = (p.val : ℂ_[p]) := by exact_mod_cast hp5.symm
        have hsq : ‖σ (s50 C a j)‖ ^ 2 = (p.val : ℝ)⁻¹ := by
          rw [← norm_pow, ← map_pow, s50_sq, map_ofNat, h5eq, hnorm_p]
        have hinv_sq : ((p.val : ℝ)⁻¹) ^ 2 ≤ (p.val : ℝ)⁻¹ := by
          rw [sq]; exact mul_le_of_le_one_right (by positivity) hinv_le1
        nlinarith [norm_nonneg (σ (s50 C a j))]
      · have hnd5 : ¬ p.val ∣ 5 := fun hd =>
          hp5 ((Nat.prime_five.eq_one_or_self_of_dvd p.val hd).resolve_left p.prop.ne_one)
        have h51 : ‖(5 : ℂ_[p])‖ = 1 := norm_natCast_eq_one_of_not_dvd F hnd5
        have hs51 : ‖σ (s50 C a j)‖ = 1 := by
          have hsq : ‖σ (s50 C a j)‖ ^ 2 = 1 := by rw [← norm_pow, ← map_pow, s50_sq, map_ofNat, h51]
          nlinarith [norm_nonneg (σ (s50 C a j))]
        rw [hs51]; exact hinv_le1
  have hmul : (p.val : ℝ)⁻¹ * ‖F.D (σ (s50 C a j))‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right h2s5_ge (norm_nonneg _)).trans h
  have := mul_le_mul_of_nonneg_left hmul hp_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul, mul_one] at this

private lemma norm_D_s50_le_one {C a j : ℕ} (σ : K0 C a j →+* ℂ_[p])
    (h2 : ‖(2 : ℂ_[p])‖ = 1) (hs5 : ‖σ (s50 C a j)‖ = 1) :
    ‖F.D (σ (s50 C a j))‖ ≤ 1 := by
  let P5 : ℤ[X] := Polynomial.X ^ 2 - 5
  have hroot : (P5.map (Int.castRingHom ℂ_[p])).eval (σ (s50 C a j)) = 0 := by
    simp [P5, ← map_pow, s50_sq, map_ofNat]
  have hderiv : (P5.derivative.map (Int.castRingHom ℂ_[p])).eval (σ (s50 C a j)) =
      2 * σ (s50 C a j) := by
    have hd : P5.derivative = 2 * Polynomial.X := by dsimp [P5]; simp [Polynomial.derivative_pow]
    rw [hd]; simp
  have hunram : ‖(P5.derivative.map (Int.castRingHom ℂ_[p])).eval (σ (s50 C a j))‖ = 1 := by
    rw [hderiv, norm_mul, h2, hs5, one_mul]
  exact TwoBand.Height.norm_D_le_one_of_unram_int_root F P5 hs5.le hroot hunram

/-- Uniform derivative bound for `phi0 ^ j` (NO `j`-dependence!):
`‖F.D (σ (phi0^j))‖ ≤ 1` when `‖σ s50‖ = 1`, and `≤ p` for ALL `p`. -/
private lemma norm_D_phi0_pow_le {C a j : ℕ} (σ : K0 C a j →+* ℂ_[p])
    (hphi : ‖σ (phi0 C a j)‖ = 1) :
    (‖σ (s50 C a j)‖ = 1 → ‖F.D (σ (phi0 C a j ^ j))‖ ≤ 1) ∧
    ‖F.D (σ (phi0 C a j ^ j))‖ ≤ (p.val : ℝ) := by
  let Pφ : ℤ[X] := Polynomial.X ^ 2 - Polynomial.X - 1
  have hroot : (Pφ.map (Int.castRingHom ℂ_[p])).eval (σ (phi0 C a j)) = 0 := by
    simp only [Pφ, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have h := congrArg σ (phi0_sq C a j)
    simp only [map_pow, map_add, map_one] at h; linear_combination h
  have hderiv : (Pφ.derivative.map (Int.castRingHom ℂ_[p])).eval (σ (phi0 C a j)) = σ (s50 C a j) := by
    have hd : Pφ.derivative = 2 * Polynomial.X - 1 := by dsimp [Pφ]; simp [Polynomial.derivative_pow]
    rw [hd]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X,
      Polynomial.map_one, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, Polynomial.eval_one]
    have h2 : (2 : K0 C a j) * phi0 C a j - 1 = s50 C a j := by unfold phi0; ring
    simpa [map_sub, map_mul, map_ofNat, map_one] using congrArg σ h2
  have hD_pow : ∀ {B : ℝ}, 1 ≤ B → ‖F.D (σ (phi0 C a j))‖ ≤ B →
      ‖F.D (σ (phi0 C a j ^ j))‖ ≤ B := fun {B} hB1 hDφ => by
    rw [map_pow]
    have hpow := TwoBand.Height.norm_D_pow_sub_le F j (σ (phi0 C a j))
    rw [hphi, one_pow] at hpow
    have hrew : F.D (σ (phi0 C a j) ^ j) =
        (F.D (σ (phi0 C a j) ^ j) - (j : ℂ_[p]) * σ (phi0 C a j) ^ (j - 1) * F.D (σ (phi0 C a j))) +
        (j : ℂ_[p]) * σ (phi0 C a j) ^ (j - 1) * F.D (σ (phi0 C a j)) := by ring
    rw [hrew]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hpow.trans hB1) ?_)
    rw [norm_mul, norm_mul, norm_pow, hphi, one_pow, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (TwoBand.Height.norm_natCast_le_one F j)).trans hDφ
  have hmul := TwoBand.Height.norm_deriv_mul_D_le_one_of_int_poly F Pφ hphi.le hroot
  rw [hderiv, norm_mul] at hmul
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
  constructor
  · intro hs5
    rw [hs5, one_mul] at hmul
    exact hD_pow le_rfl hmul
  · have hs5_ge : (p.val : ℝ)⁻¹ ≤ ‖σ (s50 C a j)‖ := by
      have hnorm_p : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ :=
        OAI.NumberTheory.Transcendence.Arith.Local.norm_p p.val ℂ_[p]
      by_cases hp5 : p.val = 5
      · have h5eq : (5 : ℂ_[p]) = (p.val : ℂ_[p]) := by exact_mod_cast hp5.symm
        have hsq : ‖σ (s50 C a j)‖ ^ 2 = (p.val : ℝ)⁻¹ := by
          rw [← norm_pow, ← map_pow, s50_sq, map_ofNat, h5eq, hnorm_p]
        have hinv_sq : ((p.val : ℝ)⁻¹) ^ 2 ≤ (p.val : ℝ)⁻¹ := by
          rw [sq]; exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hp1)
        nlinarith [norm_nonneg (σ (s50 C a j))]
      · have hnd5 : ¬ p.val ∣ 5 := fun hd =>
          hp5 ((Nat.prime_five.eq_one_or_self_of_dvd p.val hd).resolve_left p.prop.ne_one)
        have h51 : ‖(5 : ℂ_[p])‖ = 1 := norm_natCast_eq_one_of_not_dvd F hnd5
        have hs51 : ‖σ (s50 C a j)‖ = 1 := by
          have hsq : ‖σ (s50 C a j)‖ ^ 2 = 1 := by rw [← norm_pow, ← map_pow, s50_sq, map_ofNat, h51]
          nlinarith [norm_nonneg (σ (s50 C a j))]
        rw [hs51]; exact inv_le_one_of_one_le₀ hp1
    have hDφ_p : ‖F.D (σ (phi0 C a j))‖ ≤ (p.val : ℝ) := by
      have h1 : (p.val : ℝ)⁻¹ * ‖F.D (σ (phi0 C a j))‖ ≤ 1 :=
        (mul_le_mul_of_nonneg_right hs5_ge (norm_nonneg _)).trans hmul
      have h2 := mul_le_mul_of_nonneg_left h1 hp_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul, mul_one] at h2
    exact hD_pow hp1 hDφ_p

/-- Derivative bound for `R = σ (a * r0)` and `S = σ (a * s0)` from
`X² - (√5 C) X - η a² = 0`: `‖σ sD0‖ * ‖F.D R‖ ≤ B` and `‖σ sD0‖ * ‖F.D S‖ ≤ B`. -/
private lemma norm_sD0_mul_D_ar0_as0 {C a j : ℕ} (ha : 1 ≤ a) (σ : K0 C a j →+* ℂ_[p])
    (hs5_le : ‖σ (s50 C a j)‖ ≤ 1)
    (hR_le : ‖σ ((a : K0 C a j) * r0 C a j)‖ ≤ 1)
    (hS_le : ‖σ ((a : K0 C a j) * s0 C a j)‖ ≤ 1)
    {B : ℝ} (hB1 : 1 ≤ B) (hDs5 : ‖F.D (σ (s50 C a j))‖ ≤ B) :
    ‖σ (sD0 C a j)‖ * ‖F.D (σ ((a : K0 C a j) * r0 C a j))‖ ≤ B ∧
    ‖σ (sD0 C a j)‖ * ‖F.D (σ ((a : K0 C a j) * s0 C a j))‖ ≤ B := by
  have ha_ne : (a : K0 C a j) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c1 : ℂ_[p] := -(σ (s50 C a j) * (C : ℂ_[p]))
  let c0 : ℂ_[p] := -((etaZ j : ℂ_[p]) * (a : ℂ_[p]) ^ 2)
  let f : (ℂ_[p])[X] := Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0
  have hc1_norm : ‖c1‖ ≤ 1 := by
    dsimp [c1]; rw [norm_neg, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs5_le).trans (TwoBand.Height.norm_natCast_le_one F C)
  have hc0_norm : ‖c0‖ ≤ 1 := by
    have hcast : c0 = (((-(etaZ j * (a : ℤ) ^ 2) : ℤ) : ℂ_[p])) := by dsimp [c0]; push_cast; ring
    rw [hcast]; exact norm_intCast_le_one F _
  have hc1_D : ‖F.D c1‖ ≤ B := by
    dsimp [c1]
    have hmul := norm_D_mul_le_bound F hs5_le (TwoBand.Height.norm_natCast_le_one F C) hB1 hDs5
      ((TwoBand.Height.norm_D_natCast_le_one F C).trans hB1)
    have hmul_norm : ‖σ (s50 C a j) * (C : ℂ_[p])‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs5_le).trans (TwoBand.Height.norm_natCast_le_one F C)
    exact norm_D_neg_le F (hmul_norm.trans hB1) hmul
  have hc0_D : ‖F.D c0‖ ≤ B := by
    have hcast : c0 = (((-(etaZ j * (a : ℤ) ^ 2) : ℤ) : ℂ_[p])) := by dsimp [c0]; push_cast; ring
    rw [hcast]; exact (norm_D_intCast_le_one F _).trans hB1
  have hf_int : ∀ i, ‖f.coeff i‖ ≤ 1 := fun i => by
    simp only [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C]
    by_cases h0 : i = 0
    · subst h0; simp [hc0_norm]
    · by_cases h1 : i = 1
      · subst h1; simp [hc1_norm]
      · by_cases h2 : i = 2
        · subst h2; simp
        · simp [h0, h1, h2]
  have hf_D : ∀ i, ‖F.D (f.coeff i)‖ ≤ B := fun i => by
    simp only [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C]
    by_cases h0 : i = 0
    · subst h0; simpa using hc0_D
    · by_cases h1 : i = 1
      · subst h1; simpa using hc1_D
      · by_cases h2 : i = 2
        · subst h2; simpa using (TwoBand.Height.norm_D_natCast_le_one F 1).trans hB1
        · simp [h0, h1, h2]; linarith
  have hsum : (a : K0 C a j) * r0 C a j + (a : K0 C a j) * s0 C a j = s50 C a j * (C : K0 C a j) := by
    calc _ = (a : K0 C a j) * (r0 C a j + s0 C a j) := by ring
      _ = (a : K0 C a j) * (s50 C a j * (C : K0 C a j) / (a : K0 C a j)) := by rw [r0_add_s0 ha j]
      _ = s50 C a j * (C : K0 C a j) := mul_div_cancel₀ _ ha_ne
  have hprod : ((a : K0 C a j) * r0 C a j) * ((a : K0 C a j) * s0 C a j) =
      -(etaZ j : K0 C a j) * (a : K0 C a j) ^ 2 := by
    calc _ = (a : K0 C a j) ^ 2 * (r0 C a j * s0 C a j) := by ring
      _ = -(etaZ j : K0 C a j) * (a : K0 C a j) ^ 2 := by rw [r0_mul_s0 ha j]; ring
  have hdiff : (a : K0 C a j) * r0 C a j - (a : K0 C a j) * s0 C a j = sD0 C a j := by
    calc _ = (a : K0 C a j) * (r0 C a j - s0 C a j) := by ring
      _ = (a : K0 C a j) * (sD0 C a j / (a : K0 C a j)) := by rw [r0_sub_s0 ha j]
      _ = sD0 C a j := mul_div_cancel₀ _ ha_ne
  have hderiv_poly : f.derivative = 2 * Polynomial.X + Polynomial.C c1 := by
    dsimp [f]
    simp only [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_C_mul,
      Polynomial.derivative_X, Polynomial.derivative_C, mul_one, add_zero, Nat.cast_ofNat, map_ofNat]
    ring
  constructor
  · have hroot : f.eval (σ ((a : K0 C a j) * r0 C a j)) = 0 := by
      simp only [f, c1, c0, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
      have hK : ((a : K0 C a j) * r0 C a j) ^ 2 - (s50 C a j * (C : K0 C a j)) * ((a : K0 C a j) * r0 C a j) -
          (etaZ j : K0 C a j) * (a : K0 C a j) ^ 2 = 0 := by
        linear_combination ((a : K0 C a j) * r0 C a j) * hsum - hprod
      have hC := congrArg σ hK
      simp only [map_sub, map_mul, map_pow, map_natCast, map_intCast, map_zero] at hC
      simp only [map_mul, map_natCast]
      linear_combination hC
    have hd_eval : f.derivative.eval (σ ((a : K0 C a j) * r0 C a j)) = σ (sD0 C a j) := by
      rw [hderiv_poly]; simp only [c1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_C]
      have hK : 2 * ((a : K0 C a j) * r0 C a j) - s50 C a j * (C : K0 C a j) = sD0 C a j := by
        linear_combination hsum + hdiff
      have hC := congrArg σ hK
      simp only [map_sub, map_mul, map_ofNat, map_natCast] at hC
      simp only [map_mul, map_natCast]
      linear_combination hC
    have hb := TwoBand.Height.norm_deriv_mul_D_le_of_poly F f hf_int hB1 hf_D hR_le hroot
    rwa [hd_eval, norm_mul] at hb
  · have hroot : f.eval (σ ((a : K0 C a j) * s0 C a j)) = 0 := by
      simp only [f, c1, c0, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
      have hK : ((a : K0 C a j) * s0 C a j) ^ 2 - (s50 C a j * (C : K0 C a j)) * ((a : K0 C a j) * s0 C a j) -
          (etaZ j : K0 C a j) * (a : K0 C a j) ^ 2 = 0 := by
        linear_combination ((a : K0 C a j) * s0 C a j) * hsum - hprod
      have hC := congrArg σ hK
      simp only [map_sub, map_mul, map_pow, map_natCast, map_intCast, map_zero] at hC
      simp only [map_mul, map_natCast]
      linear_combination hC
    have hd_eval : f.derivative.eval (σ ((a : K0 C a j) * s0 C a j)) = -σ (sD0 C a j) := by
      rw [hderiv_poly]; simp only [c1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_C]
      have hK : 2 * ((a : K0 C a j) * s0 C a j) - s50 C a j * (C : K0 C a j) = -sD0 C a j := by
        linear_combination hsum - hdiff
      have hC := congrArg σ hK
      simp only [map_sub, map_mul, map_ofNat, map_natCast, map_neg] at hC
      simp only [map_mul, map_natCast]
      linear_combination hC
    have hb := TwoBand.Height.norm_deriv_mul_D_le_of_poly F f hf_int hB1 hf_D hS_le hroot
    rwa [hd_eval, norm_mul, norm_neg] at hb

private lemma norm_D_mu6_le {C a j : ℕ} (σ : K0 C a j →+* ℂ_[p])
    (hζ : ‖σ (zeta0 C a j)‖ = 1) {B : ℝ} (hB1 : 1 ≤ B) (hDζ : ‖F.D (σ (zeta0 C a j))‖ ≤ B)
    (m : Fin 6) : ‖F.D (σ (mu6 C a j m))‖ ≤ B := by
  have hD1 : ‖F.D (1 : ℂ_[p])‖ ≤ B :=
    (show ‖F.D (1 : ℂ_[p])‖ ≤ 1 by simpa using TwoBand.Height.norm_D_natCast_le_one F 1).trans hB1
  have hDζ2 : ‖F.D (σ (zeta0 C a j) ^ 2)‖ ≤ B := by
    rw [sq]; exact norm_D_mul_le_bound F hζ.le hζ.le hB1 hDζ hDζ
  have hζ2 : ‖σ (zeta0 C a j) ^ 2‖ ≤ 1 := by rw [norm_pow, hζ, one_pow]
  fin_cases m
  · simpa [mu6] using hD1
  · simpa [mu6] using hDζ
  · simpa [mu6] using hDζ2
  · simpa [mu6] using norm_D_neg_le F (by simp [hB1]) hD1
  · simpa [mu6] using norm_D_neg_le F (hζ.le.trans hB1) hDζ
  · simpa [mu6] using norm_D_neg_le F (hζ2.trans hB1) hDζ2

private lemma norm_D_crossCoeff6_le {C a j : ℕ} (σ : K0 C a j →+* ℂ_[p])
    (hζ : ‖σ (zeta0 C a j)‖ = 1) {B : ℝ} (hB1 : 1 ≤ B) (hDζ : ‖F.D (σ (zeta0 C a j))‖ ≤ B)
    (m : Fin 6) : ‖F.D (σ (crossCoeff6 C a j m))‖ ≤ B := by
  have hD1 : ‖F.D (1 : ℂ_[p])‖ ≤ B :=
    (show ‖F.D (1 : ℂ_[p])‖ ≤ 1 by simpa using TwoBand.Height.norm_D_natCast_le_one F 1).trans hB1
  have hDζ2 : ‖F.D (σ (zeta0 C a j) ^ 2)‖ ≤ B := by
    rw [sq]; exact norm_D_mul_le_bound F hζ.le hζ.le hB1 hDζ hDζ
  have hζ2 : ‖σ (zeta0 C a j) ^ 2‖ ≤ 1 := by rw [norm_pow, hζ, one_pow]
  fin_cases m
  · simpa [crossCoeff6] using hD1
  · simpa [crossCoeff6] using hDζ
  · simpa [crossCoeff6] using norm_D_neg_le F (hζ2.trans hB1) hDζ2
  · simpa [crossCoeff6] using norm_D_sub_le_bound F (hζ.le.trans hB1) (hζ2.trans hB1) hDζ hDζ2
  · simpa [crossCoeff6] using norm_D_sub_le_bound F (by simp [hB1]) (hζ2.trans hB1) hD1 hDζ2
  · simpa [crossCoeff6] using norm_D_sub_le_bound F (hζ.le.trans hB1) (by simp [hB1]) hDζ hD1

private lemma norm_D_pivotConst6_le {C a j : ℕ} (σ : K0 C a j →+* ℂ_[p])
    (hζ : ‖σ (zeta0 C a j)‖ = 1) {B : ℝ} (hB1 : 1 ≤ B) (hDζ : ‖F.D (σ (zeta0 C a j))‖ ≤ B)
    (m : Fin 6) : ‖F.D (σ (pivotConst6 C a j m))‖ ≤ B := by
  have hD1 : ‖F.D (1 : ℂ_[p])‖ ≤ B :=
    (show ‖F.D (1 : ℂ_[p])‖ ≤ 1 by simpa using TwoBand.Height.norm_D_natCast_le_one F 1).trans hB1
  have hDζ2 : ‖F.D (σ (zeta0 C a j) ^ 2)‖ ≤ B := by
    rw [sq]; exact norm_D_mul_le_bound F hζ.le hζ.le hB1 hDζ hDζ
  have hζ2 : ‖σ (zeta0 C a j) ^ 2‖ ≤ 1 := by rw [norm_pow, hζ, one_pow]
  fin_cases m
  · simpa [pivotConst6] using norm_D_sub_le_bound F (hζ.le.trans hB1) (hζ2.trans hB1) hDζ hDζ2
  · simpa [pivotConst6] using norm_D_sub_le_bound F (by simp [hB1]) (hζ.le.trans hB1) hD1 hDζ
  · simpa [pivotConst6] using norm_D_sub_le_bound F (by simp [hB1]) (hζ2.trans hB1) hD1 hDζ2
  · simpa [pivotConst6] using hD1
  · simpa [pivotConst6] using norm_D_neg_le F (hζ2.trans hB1) hDζ2
  · simpa [pivotConst6] using norm_D_neg_le F (hζ.le.trans hB1) hDζ

private lemma norm_D_pivotLin6_le {C a j : ℕ} (σ : K0 C a j →+* ℂ_[p])
    (hζ : ‖σ (zeta0 C a j)‖ = 1) {B : ℝ} (hB1 : 1 ≤ B) (hDζ : ‖F.D (σ (zeta0 C a j))‖ ≤ B)
    (m : Fin 6) : ‖F.D (σ (pivotLin6 C a j m))‖ ≤ B := by
  have hD1 : ‖F.D (1 : ℂ_[p])‖ ≤ B :=
    (show ‖F.D (1 : ℂ_[p])‖ ≤ 1 by simpa using TwoBand.Height.norm_D_natCast_le_one F 1).trans hB1
  have hDζ2 : ‖F.D (σ (zeta0 C a j) ^ 2)‖ ≤ B := by
    rw [sq]; exact norm_D_mul_le_bound F hζ.le hζ.le hB1 hDζ hDζ
  have hζ2 : ‖σ (zeta0 C a j) ^ 2‖ ≤ 1 := by rw [norm_pow, hζ, one_pow]
  fin_cases m
  · simpa [pivotLin6] using norm_D_neg_le F (hζ2.trans hB1) hDζ2
  · simpa [pivotLin6] using norm_D_neg_le F (by simp [hB1]) hD1
  · simpa [pivotLin6] using norm_D_neg_le F (by simp [hB1]) hD1
  · simpa [pivotLin6] using hDζ
  · simpa [pivotLin6] using norm_D_neg_le F (by simp [hB1]) hD1
  · simpa [pivotLin6] using norm_D_neg_le F (by simp [hB1]) hD1

private lemma to_νR_of_norm_D_le {a : ℂ_[p]} {B d : ℝ}
    (hle : ‖F.D a‖ ≤ B) (hd : d ≤ -Real.log B) :
    F.D a = 0 ∨ d ≤ TwoBand.Height.νR (F.D a) := by
  by_cases h0 : F.D a = 0
  · exact Or.inl h0
  · refine Or.inr (hd.trans ?_)
    unfold TwoBand.Height.νR
    exact neg_le_neg (Real.log_le_log (norm_pos_iff.mpr h0) hle)

/-- Coordinate-flag slope derivative bound at an inactive place `v`. -/
private lemma norm_D_coordFlag_slope_scaled {C a j : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (sgn : Bool)
    {v : FinPlace (K0 C a j)} {σ : K0 C a j →+* ℂ_[p]}
    (hσ : ∀ y, ‖σ y‖ = v.abv y) (hnact : ¬ isActivePlace C a j v)
    {c P0 P1 : ℂ_[p]} (hc_ne : c ≠ 0)
    (hP0_eq : P0 = c * σ (markP C a j sgn 0)) (hP1_eq : P1 = c * σ (markP C a j sgn 1))
    (hP0_le : ‖P0‖ ≤ 1) (hP1_le : ‖P1‖ ≤ 1)
    {m B : ℝ} (hm_pos : 0 < m) (hm_le : m ≤ max ‖P0‖ ‖P1‖)
    (hB1 : 1 ≤ B) (hDP0 : ‖F.D P0‖ ≤ B) (hDP1 : ‖F.D P1‖ ≤ B) :
    ‖F.D (σ ((placeFlag hC ha sgn v).slope (markP C a j sgn)))‖ ≤ B / m := by
  unfold placeFlag; rw [dite_eq_right hnact]
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  by_cases hle : v.abv (markP C a j sgn 1) ≤ v.abv (markP C a j sgn 0)
  · rw [ite_eq_left hle]
    have hP_le : ‖P1‖ ≤ ‖P0‖ := by
      rw [hP0_eq, hP1_eq, norm_mul, norm_mul, hσ, hσ]
      exact mul_le_mul_of_nonneg_left hle hc_pos.le
    have hm_P0 : m ≤ ‖P0‖ := by rwa [max_eq_left hP_le] at hm_le
    have hP0_pos : 0 < ‖P0‖ := lt_of_lt_of_le hm_pos hm_P0
    have hP0_ne : P0 ≠ 0 := norm_pos_iff.mp hP0_pos
    have ht_eq : σ (coordFlag0.slope (markP C a j sgn)) = P1 / P0 := by
      have h0 : coordFlag0.pivot (markP C a j sgn) = markP C a j sgn 0 := by simp [coordFlag0, UnimodFlag.pivot]
      have h1 : coordFlag0.cross (markP C a j sgn) = markP C a j sgn 1 := by simp [coordFlag0, UnimodFlag.cross]
      rw [UnimodFlag.slope, h0, h1, map_div₀, hP0_eq, hP1_eq, mul_div_mul_left _ _ hc_ne]
    have ht_le : ‖σ (coordFlag0.slope (markP C a j sgn))‖ ≤ 1 := by
      rw [ht_eq, norm_div, div_le_one hP0_pos]; exact hP_le
    have heq : P0 * σ (coordFlag0.slope (markP C a j sgn)) = P1 := by
      rw [ht_eq, mul_div_cancel₀ _ hP0_ne]
    have hq := TwoBand.Height.norm_mul_D_quotient_le F hP0_le ht_le heq
    have hrew : P0 * F.D (σ (coordFlag0.slope (markP C a j sgn))) =
        (P0 * F.D (σ (coordFlag0.slope (markP C a j sgn))) -
          (F.D P1 - σ (coordFlag0.slope (markP C a j sgn)) * F.D P0)) +
        (F.D P1 - σ (coordFlag0.slope (markP C a j sgn)) * F.D P0) := by ring
    have hle_mul : ‖P0 * F.D (σ (coordFlag0.slope (markP C a j sgn)))‖ ≤ B := by
      rw [hrew]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hq.trans hB1) ?_)
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hDP1 ?_)
      rw [norm_neg, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht_le).trans hDP0
    rw [norm_mul] at hle_mul
    rw [le_div_iff₀ hm_pos]
    calc ‖F.D (σ (coordFlag0.slope (markP C a j sgn)))‖ * m
        ≤ ‖F.D (σ (coordFlag0.slope (markP C a j sgn)))‖ * ‖P0‖ :=
          mul_le_mul_of_nonneg_left hm_P0 (norm_nonneg _)
      _ = ‖P0‖ * ‖F.D (σ (coordFlag0.slope (markP C a j sgn)))‖ := mul_comm _ _
      _ ≤ B := hle_mul
  · rw [ite_eq_right hle]
    have hlt : v.abv (markP C a j sgn 0) < v.abv (markP C a j sgn 1) := not_le.mp hle
    have hP_lt : ‖P0‖ < ‖P1‖ := by
      rw [hP0_eq, hP1_eq, norm_mul, norm_mul, hσ, hσ]
      exact mul_lt_mul_of_pos_left hlt hc_pos
    have hm_P1 : m ≤ ‖P1‖ := by rwa [max_eq_right hP_lt.le] at hm_le
    have hP1_pos : 0 < ‖P1‖ := lt_of_lt_of_le hm_pos hm_P1
    have hP1_ne : P1 ≠ 0 := norm_pos_iff.mp hP1_pos
    have ht_eq : σ (coordFlag1.slope (markP C a j sgn)) = -P0 / P1 := by
      have h0 : coordFlag1.pivot (markP C a j sgn) = markP C a j sgn 1 := by simp [coordFlag1, UnimodFlag.pivot]
      have h1 : coordFlag1.cross (markP C a j sgn) = -markP C a j sgn 0 := by simp [coordFlag1, UnimodFlag.cross]
      rw [UnimodFlag.slope, h0, h1, map_div₀, map_neg, hP0_eq, hP1_eq,
        show -(c * σ (markP C a j sgn 0)) = c * -σ (markP C a j sgn 0) by ring,
        mul_div_mul_left _ _ hc_ne]
    have ht_le : ‖σ (coordFlag1.slope (markP C a j sgn))‖ ≤ 1 := by
      rw [ht_eq, norm_div, norm_neg, div_le_one hP1_pos]; exact hP_lt.le
    have heq : P1 * σ (coordFlag1.slope (markP C a j sgn)) = -P0 := by
      rw [ht_eq, mul_div_cancel₀ _ hP1_ne]
    have hq := TwoBand.Height.norm_mul_D_quotient_le F hP1_le ht_le heq
    have hDneg0 : ‖F.D (-P0)‖ ≤ B := norm_D_neg_le F (hP0_le.trans hB1) hDP0
    have hrew : P1 * F.D (σ (coordFlag1.slope (markP C a j sgn))) =
        (P1 * F.D (σ (coordFlag1.slope (markP C a j sgn))) -
          (F.D (-P0) - σ (coordFlag1.slope (markP C a j sgn)) * F.D P1)) +
        (F.D (-P0) - σ (coordFlag1.slope (markP C a j sgn)) * F.D P1) := by ring
    have hle_mul : ‖P1 * F.D (σ (coordFlag1.slope (markP C a j sgn)))‖ ≤ B := by
      rw [hrew]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hq.trans hB1) ?_)
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hDneg0 ?_)
      rw [norm_neg, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht_le).trans hDP1
    rw [norm_mul] at hle_mul
    rw [le_div_iff₀ hm_pos]
    calc ‖F.D (σ (coordFlag1.slope (markP C a j sgn)))‖ * m
        ≤ ‖F.D (σ (coordFlag1.slope (markP C a j sgn)))‖ * ‖P1‖ :=
          mul_le_mul_of_nonneg_left hm_P1 (norm_nonneg _)
      _ = ‖P1‖ * ‖F.D (σ (coordFlag1.slope (markP C a j sgn)))‖ := mul_comm _ _
      _ ≤ B := hle_mul

/-- Taylor step for `y = σ (uSgn - mu6 m₀)`: given `‖F.D (σ (1 - x0))‖ ≤ L * ‖y‖` with `B ≤ L`,
deduce `‖6‖ * ‖F.D y‖ ≤ L * ‖y‖`. -/
private lemma norm_six_mul_D_y_of_D_one_sub_x0 {C a j : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (sgn : Bool)
    {v : FinPlace (K0 C a j)} (hact : isActivePlace C a j v)
    (σ : K0 C a j →+* ℂ_[p]) (hσ : ∀ y, ‖σ y‖ = v.abv y)
    (hζ_norm : ‖σ (zeta0 C a j)‖ = 1) {B L : ℝ} (hB1 : 1 ≤ B) (hBL : B ≤ L)
    (hDζ : ‖F.D (σ (zeta0 C a j))‖ ≤ B)
    (hD1x : ‖F.D (σ (1 - x0 C a j))‖ ≤ L * ‖σ (uSgn C a j sgn - mu6 C a j (placeMuIdx hC ha sgn hact))‖) :
    ‖(6 : ℂ_[p])‖ * ‖F.D (σ (uSgn C a j sgn - mu6 C a j (placeMuIdx hC ha sgn hact)))‖ ≤
      L * ‖σ (uSgn C a j sgn - mu6 C a j (placeMuIdx hC ha sgn hact))‖ := by
  set m₀ := placeMuIdx hC ha sgn hact
  set ω : ℂ_[p] := σ (mu6 C a j m₀)
  set y : ℂ_[p] := σ (uSgn C a j sgn - mu6 C a j m₀)
  have hy_lt1 : ‖y‖ < 1 := by
    rw [hσ]
    have hm₀ := placeMuIdx_spec hC ha sgn hact
    have hth : muThresh C a j v ≤ 1 := by
      unfold muThresh; split_ifs
      · exact inv_le_one_of_one_le₀ (by exact_mod_cast v.resPrime.property.one_le)
      · exact le_rfl
    exact hm₀.trans_le hth
  have hω_norm : ‖ω‖ = 1 := by rw [hσ]; exact abv_mu6_eq_one C a j v m₀
  have hU_norm : ‖σ (uSgn C a j sgn)‖ = 1 := by
    have hUω : σ (uSgn C a j sgn) = ω + y := by dsimp [ω, y]; rw [map_sub]; ring
    rw [hUω]
    apply le_antisymm
    · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hω_norm.le hy_lt1.le)
    · have hback : ω = (ω + y) + (-y) := by ring
      have htri := IsUltrametricDist.norm_add_le_max (ω + y) (-y)
      rw [← hback, hω_norm, norm_neg] at htri
      rcases le_max_iff.mp htri with hok | hbad
      · exact hok
      · linarith
  have hDω : ‖F.D ω‖ ≤ B := norm_D_mu6_le F σ hζ_norm hB1 hDζ m₀
  have hDω_pow : ∀ m : ℕ, ‖F.D (ω ^ m)‖ ≤ B := fun m => by
    induction m with
    | zero => simpa using (TwoBand.Height.norm_D_natCast_le_one F 1).trans hB1
    | succ n ih =>
      rw [pow_succ]
      exact norm_D_mul_le_bound F (by rw [norm_pow, hω_norm, one_pow]) hω_norm.le hB1 ih hDω
  let coeffQ : ℕ → ℂ_[p] := fun m => ((Nat.choose 6 m : ℕ) : ℂ_[p]) * ω ^ (6 - m)
  have hcoeffQ_norm : ∀ m, ‖coeffQ m‖ ≤ 1 := fun m => by
    dsimp [coeffQ]; rw [norm_mul, norm_pow, hω_norm, one_pow, mul_one]
    exact TwoBand.Height.norm_natCast_le_one F _
  have hcoeffQ_D : ∀ m, ‖F.D (coeffQ m)‖ ≤ B := fun m => by
    dsimp [coeffQ]
    exact norm_D_mul_le_bound F (TwoBand.Height.norm_natCast_le_one F _)
      (by rw [norm_pow, hω_norm, one_pow]) hB1
      ((TwoBand.Height.norm_D_natCast_le_one F _).trans hB1) (hDω_pow _)
  have hQ_eq : ∑ m ∈ Finset.Icc 1 6, coeffQ m * y ^ m = -σ (1 - x0 C a j) := by
    have hUω : σ (uSgn C a j sgn) = y + ω := by dsimp [y, ω]; rw [map_sub]; ring
    have h6 : (y + ω) ^ 6 - 1 = -σ (1 - x0 C a j) := by
      rw [← hUω, ← map_pow, uSgn_pow_six hC ha j sgn, map_sub, map_one]; ring
    have hω6 : ω ^ 6 = 1 := by dsimp [ω]; rw [← map_pow, mu6_pow_six, map_one]
    rw [← h6, add_pow, Finset.sum_range_succ']
    have h0 : y ^ 0 * ω ^ (6 - 0) * (Nat.choose 6 0 : ℂ_[p]) = 1 := by simp [hω6]
    rw [h0, add_sub_cancel_right]
    have hset : Finset.Icc 1 6 = (Finset.range 6).map ⟨Nat.succ, Nat.succ_injective⟩ := by decide
    rw [hset, Finset.sum_map]
    refine Finset.sum_congr rfl fun m _ => by dsimp [coeffQ]; ring
  have hQ_deriv : ∑ m ∈ Finset.Icc 1 6, coeffQ m * ((m : ℂ_[p]) * y ^ (m - 1) * F.D y) =
      6 * σ (uSgn C a j sgn) ^ 5 * F.D y := by
    have hUω : σ (uSgn C a j sgn) = y + ω := by dsimp [y, ω]; rw [map_sub]; ring
    have hset : Finset.Icc 1 6 = (Finset.range 6).map ⟨Nat.succ, Nat.succ_injective⟩ := by decide
    rw [hset, Finset.sum_map, hUω, add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm5 : m ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    dsimp [coeffQ]
    have hbin : (Nat.choose 6 (m + 1) * (m + 1) : ℕ) = 6 * Nat.choose 5 m := by
      have := Nat.add_one_mul_choose_eq 5 m; linarith
    have hbinC : ((Nat.choose 6 (m + 1) : ℂ_[p]) * ((m + 1 : ℕ) : ℂ_[p])) =
        6 * (Nat.choose 5 m : ℂ_[p]) := by exact_mod_cast hbin
    rw [show 6 - (m + 1) = 5 - m by omega]
    linear_combination (ω ^ (5 - m) * y ^ m * F.D y) * hbinC
  have hQ_err : ‖F.D (-σ (1 - x0 C a j)) - 6 * σ (uSgn C a j sgn) ^ 5 * F.D y‖ ≤ B * ‖y‖ := by
    rw [← hQ_eq, ← hQ_deriv]
    have hB_nn : 0 ≤ B := zero_le_one.trans hB1
    have hsum_err := norm_D_sum_sub_le_of_le F (Finset.Icc 1 6) (fun m => coeffQ m * y ^ m)
      (mul_nonneg hB_nn (norm_nonneg y)) (fun m hm => by
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        rw [norm_mul, norm_pow]
        calc ‖coeffQ m‖ * ‖y‖ ^ m ≤ 1 * ‖y‖ ^ 1 :=
              mul_le_mul (hcoeffQ_norm m) (pow_le_pow_of_le_one (norm_nonneg y) hy_lt1.le hm1)
                (pow_nonneg (norm_nonneg y) m) zero_le_one
          _ = ‖y‖ := by simp
          _ ≤ B * ‖y‖ := le_mul_of_one_le_left (norm_nonneg y) hB1)
    have hterm_err : ∀ m ∈ Finset.Icc 1 6,
        ‖F.D (coeffQ m * y ^ m) - coeffQ m * ((m : ℂ_[p]) * y ^ (m - 1) * F.D y)‖ ≤ B * ‖y‖ := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hpow_le : ‖y‖ ^ m ≤ ‖y‖ := by simpa using pow_le_pow_of_le_one (norm_nonneg y) hy_lt1.le hm1
      have hrew : F.D (coeffQ m * y ^ m) - coeffQ m * ((m : ℂ_[p]) * y ^ (m - 1) * F.D y) =
          ((F.D (coeffQ m * y ^ m) - coeffQ m * F.D (y ^ m) - y ^ m * F.D (coeffQ m)) +
           coeffQ m * (F.D (y ^ m) - (m : ℂ_[p]) * y ^ (m - 1) * F.D y)) +
          y ^ m * F.D (coeffQ m) := by ring
      rw [hrew]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · exact (F.D_mul (coeffQ m) (y ^ m)).trans (by
            rw [norm_pow]
            exact ((mul_le_of_le_one_left (pow_nonneg (norm_nonneg y) m) (hcoeffQ_norm m)).trans hpow_le).trans
              (le_mul_of_one_le_left (norm_nonneg y) hB1))
        · rw [norm_mul]
          exact ((mul_le_of_le_one_left (norm_nonneg _) (hcoeffQ_norm m)).trans
            ((TwoBand.Height.norm_D_pow_sub_le F m y).trans hpow_le)).trans
            (le_mul_of_one_le_left (norm_nonneg y) hB1)
      · rw [norm_mul, norm_pow, mul_comm]
        exact mul_le_mul (hcoeffQ_D m) hpow_le (pow_nonneg (norm_nonneg y) m) hB_nn
    have hsplit :
        F.D (∑ m ∈ Finset.Icc 1 6, coeffQ m * y ^ m) -
          ∑ m ∈ Finset.Icc 1 6, coeffQ m * ((m : ℂ_[p]) * y ^ (m - 1) * F.D y) =
        (F.D (∑ m ∈ Finset.Icc 1 6, coeffQ m * y ^ m) -
          ∑ m ∈ Finset.Icc 1 6, F.D (coeffQ m * y ^ m)) +
        ∑ m ∈ Finset.Icc 1 6, (F.D (coeffQ m * y ^ m) -
          coeffQ m * ((m : ℂ_[p]) * y ^ (m - 1) * F.D y)) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hsum_err
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hB_nn (norm_nonneg y)) hterm_err))
  have h1x_le_y : ‖σ (1 - x0 C a j)‖ ≤ ‖y‖ := by
    rw [hσ, ← abv_uSgn_sub_mu6_mul_six hC ha sgn hact, ← hσ]
    exact mul_le_of_le_one_right (norm_nonneg _) (v.abv_le_one (6 : 𝓞 (K0 C a j)))
  have hDneg1x : ‖F.D (-σ (1 - x0 C a j))‖ ≤ L * ‖y‖ :=
    norm_D_neg_le F (h1x_le_y.trans (le_mul_of_one_le_left (norm_nonneg y) (hB1.trans hBL))) hD1x
  have hrew : (6 : ℂ_[p]) * σ (uSgn C a j sgn) ^ 5 * F.D y =
      F.D (-σ (1 - x0 C a j)) - (F.D (-σ (1 - x0 C a j)) - 6 * σ (uSgn C a j sgn) ^ 5 * F.D y) := by
    ring
  have hle : ‖(6 : ℂ_[p]) * σ (uSgn C a j sgn) ^ 5 * F.D y‖ ≤ L * ‖y‖ := by
    rw [hrew, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hDneg1x ?_)
    rw [norm_neg]; exact hQ_err.trans (mul_le_mul_of_nonneg_right hBL (norm_nonneg y))
  rwa [norm_mul, norm_mul, norm_pow, hU_norm, one_pow, mul_one] at hle

set_option maxHeartbeats 800000 in
/-- **Unified Local Fontaine Derivative Bound at ALL Finite Places `v` of `K0 C a j`**
for ALL `1 ≤ C, 1 ≤ a, 1 ≤ k`, `k² + C = a * Nat.fib j`, and BOTH `sgn : Bool`. -/
theorem placeD_le_val_D {C a j k : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (hk : 1 ≤ k) (sgn : Bool)
    (heq : k ^ 2 + C = a * Nat.fib j)
    (v : FinPlace (K0 C a j)) (hv : v.resPrime = p)
    (σ : K0 C a j →+* ℂ_[p]) (hσ : ∀ y, ‖σ y‖ = v.abv y) :
    F.D (σ ((placeFlag hC ha sgn v).slope (markP C a j sgn))) = 0 ∨
      placeD C a j v ≤ TwoBand.Height.νR (F.D (σ ((placeFlag hC ha sgn v).slope (markP C a j sgn)))) := by
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
  have hζ_norm : ‖σ (zeta0 C a j)‖ = 1 := by rw [hσ]; exact abv_zeta0_eq_one C a j v
  have hphi_norm : ‖σ (phi0 C a j)‖ = 1 := by rw [hσ]; exact abv_phi0_eq_one C a j v
  have hs5_le : ‖σ (s50 C a j)‖ ≤ 1 := by rw [hσ]; exact abv_s50_le_one C a j v
  have hR_le : ‖σ ((a : K0 C a j) * r0 C a j)‖ ≤ 1 := by
    rw [hσ]; exact (abv_a_mul_r0_and_s0_le_one ha j v).1
  have hS_le : ‖σ ((a : K0 C a j) * s0 C a j)‖ ≤ 1 := by
    rw [hσ]; exact (abv_a_mul_r0_and_s0_le_one ha j v).2
  set eA : ℕ := padicValNat p.val a
  set eD : ℕ := padicValNat p.val (deltaZ C a j).natAbs
  have ha_norm : ‖(a : ℂ_[p])‖ = ((p.val : ℝ) ^ eA)⁻¹ := by
    have h1 : ‖σ (a : K0 C a j)‖ = (p.val : ℝ) ^ (-(eA : ℤ)) := by
      rw [hσ, abv_natCast_eq_padicVal v (by omega), hv]
    simpa [map_natCast, zpow_neg, zpow_natCast] using h1
  have hsD_sq : ‖σ (sD0 C a j)‖ ^ 2 = ((p.val : ℝ) ^ eD)⁻¹ := by
    have h1 := abv_sD0_sq hC ha j v
    rw [← hσ, hv, zpow_neg, zpow_natCast] at h1; exact h1
  have hsD_le : ‖σ (sD0 C a j)‖ ≤ 1 := by rw [hσ]; exact abv_sD0_le_one C a j v
  have hsD_pos : 0 < ‖σ (sD0 C a j)‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr (sD0_ne_zero hC ha j))
  have h6_ge : (p.val : ℝ)⁻¹ ≤ ‖(6 : ℂ_[p])‖ := by
    simpa [← hσ, map_ofNat, hv] using (abv_small_nat_ge_inv C a j v).2.2
  have hs5_ge : (p.val : ℝ)⁻¹ ≤ ‖σ (s50 C a j)‖ := by
    have hinv_le1 : (p.val : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
    have hinv_sq : ((p.val : ℝ)⁻¹) ^ 2 ≤ (p.val : ℝ)⁻¹ := by
      rw [sq]; exact mul_le_of_le_one_right (by positivity) hinv_le1
    have h5_ge : (p.val : ℝ)⁻¹ ≤ ‖(5 : ℂ_[p])‖ := by
      by_cases hp5 : p.val = 5
      · have h5eq : (5 : ℂ_[p]) = (p.val : ℂ_[p]) := by exact_mod_cast hp5.symm
        rw [h5eq, OAI.NumberTheory.Transcendence.Arith.Local.norm_p p.val ℂ_[p]]
      · have hnd5 : ¬ p.val ∣ 5 := fun hd =>
          hp5 ((Nat.prime_five.eq_one_or_self_of_dvd p.val hd).resolve_left p.prop.ne_one)
        have h5_1 : ‖(5 : ℂ_[p])‖ = 1 := by simpa using norm_natCast_eq_one_of_not_dvd F hnd5
        rw [h5_1]; exact hinv_le1
    have h5sq : ‖σ (s50 C a j)‖ ^ 2 = ‖(5 : ℂ_[p])‖ := by rw [← norm_pow, ← map_pow, s50_sq, map_ofNat]
    nlinarith [norm_nonneg (σ (s50 C a j))]
  by_cases hact : isActivePlace C a j v
  · -- ACTIVE PLACE (`isActivePlace C a j v`): good active vs bad active.
    set m₀ := placeMuIdx hC ha sgn hact
    have hfl : placeFlag hC ha sgn v = flagSix m₀ := by unfold placeFlag; rw [dite_eq_left hact]
    obtain ⟨hr1, hphi_s, hk_eq, hdvd_k⟩ := active_local_identities hC ha hk heq hact
    obtain ⟨hpiv_v, hgood_sl, _⟩ := flagSix_contact_at_active hC ha sgn hact
    set y : ℂ_[p] := σ (uSgn C a j sgn - mu6 C a j m₀)
    set Q : ℂ_[p] := σ ((a : K0 C a j) * r0 C a j) * σ ((a : K0 C a j) * (phi0 C a j ^ j - s0 C a j))
    set N : ℂ_[p] := -((a : ℂ_[p]) * σ (s50 C a j) * σ (phi0 C a j ^ j) * ((k : ℂ_[p]) ^ 2))
    have hQN : Q * σ (1 - x0 C a j) = N := by
      have hid := congrArg (fun z => σ ((a : K0 C a j) * z)) (one_sub_x0_eq ha heq)
      simp only [map_mul, map_sub, map_neg, map_pow, map_natCast, map_one] at hid
      dsimp [Q, N]; simp only [map_mul, map_sub, map_one, map_natCast, map_pow]; linear_combination hid
    have hQ_norm : ‖Q‖ = ((p.val : ℝ) ^ eA)⁻¹ * ‖σ (sD0 C a j)‖ := by
      dsimp [Q]; rw [norm_mul, hσ, map_mul, hr1, mul_one, ← hσ, map_natCast, ha_norm, hσ, hphi_s, ← hσ]
    have hQ_le1 : ‖Q‖ ≤ 1 := by
      rw [hQ_norm]
      have h1 : ((p.val : ℝ) ^ eA)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp1)
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hsD_le
    have h1x_le1 : ‖σ (1 - x0 C a j)‖ ≤ 1 := by
      rw [hσ]; exact (active_abv_one_sub_x0_lt_one hact).le
    have h1x_pos : 0 < ‖σ (1 - x0 C a j)‖ := by
      rw [hσ]; exact lt_of_le_of_ne (v.abv.nonneg _) hact.1.symm
    have hksq_norm : ‖σ (s50 C a j)‖ * ‖(k : ℂ_[p]) ^ 2‖ = ‖σ (sD0 C a j)‖ * ‖σ (1 - x0 C a j)‖ := by
      simpa [← hσ, map_pow, map_natCast] using hk_eq
    have hDk2 : ‖F.D ((k : ℂ_[p]) ^ 2)‖ ≤ (p.val : ℝ) * ‖(k : ℂ_[p]) ^ 2‖ := by
      have hcast : ((k : ℂ_[p]) ^ 2) = (((k ^ 2 : ℕ) : ℂ_[p])) := by push_cast; rfl
      rw [hcast]; exact norm_D_natCast_le_p_mul F (pow_ne_zero 2 (by omega))
    have hmul6 : ‖y‖ * ‖(6 : ℂ_[p])‖ = ‖σ (1 - x0 C a j)‖ := by
      dsimp [y]; simpa [← hσ, map_ofNat] using abv_uSgn_sub_mu6_mul_six hC ha sgn hact
    have h1x_le_y : ‖σ (1 - x0 C a j)‖ ≤ ‖y‖ := by
      rw [← hmul6]; exact mul_le_of_le_one_right (norm_nonneg _) (TwoBand.Height.norm_natCast_le_one F 6)
    have hy_lt1 : ‖y‖ < 1 := by
      rw [hσ]
      have hth : muThresh C a j v ≤ 1 := by
        unfold muThresh; split_ifs
        · exact inv_le_one_of_one_le₀ (by exact_mod_cast v.resPrime.property.one_le)
        · exact le_rfl
      exact (placeMuIdx_spec hC ha sgn hact).trans_le hth
    by_cases hbad : isBadPrime C a j v.resPrime.val
    · -- CASE 1B: BAD ACTIVE PLACE!
      have hDζ : ‖F.D (σ (zeta0 C a j))‖ ≤ (p.val : ℝ) := norm_D_zeta0_le_p F σ hζ_norm
      have hDs5 : ‖F.D (σ (s50 C a j))‖ ≤ (p.val : ℝ) := norm_D_s50_le_p F σ hs5_le
      have hDphij : ‖F.D (σ (phi0 C a j ^ j))‖ ≤ (p.val : ℝ) := (norm_D_phi0_pow_le F σ hphi_norm).2
      obtain ⟨hDR, hDS⟩ := norm_sD0_mul_D_ar0_as0 F ha σ hs5_le hR_le hS_le hp1 hDs5
      -- Bound `‖σ sD0‖ * ‖F.D Q‖ ≤ p`:
      have hD_aphi_S : ‖σ (sD0 C a j)‖ * ‖F.D (σ ((a : K0 C a j) * (phi0 C a j ^ j - s0 C a j)))‖ ≤ (p.val : ℝ) := by
        have hrew : σ ((a : K0 C a j) * (phi0 C a j ^ j - s0 C a j)) =
            (a : ℂ_[p]) * σ (phi0 C a j ^ j) - σ ((a : K0 C a j) * s0 C a j) := by
          simp only [map_mul, map_sub, map_natCast]; ring
        rw [hrew]
        have haphi_le1 : ‖(a : ℂ_[p]) * σ (phi0 C a j ^ j)‖ ≤ 1 := by
          rw [norm_mul, map_pow, norm_pow, hphi_norm, one_pow, mul_one]
          exact TwoBand.Height.norm_natCast_le_one F a
        have hDaphi : ‖F.D ((a : ℂ_[p]) * σ (phi0 C a j ^ j))‖ ≤ (p.val : ℝ) :=
          norm_D_mul_le_bound F (TwoBand.Height.norm_natCast_le_one F a)
            (by rw [map_pow, norm_pow, hphi_norm, one_pow]) hp1
            ((TwoBand.Height.norm_D_natCast_le_one F a).trans hp1) hDphij
        have hBpos : 0 < (p.val : ℝ) / ‖σ (sD0 C a j)‖ := div_pos hp_pos hsD_pos
        have hp_le_div : (p.val : ℝ) ≤ (p.val : ℝ) / ‖σ (sD0 C a j)‖ := by
          rw [le_div_iff₀ hsD_pos]; exact mul_le_of_le_one_right hp_pos.le hsD_le
        have hDsub : ‖F.D ((a : ℂ_[p]) * σ (phi0 C a j ^ j) - σ ((a : K0 C a j) * s0 C a j))‖ ≤
            (p.val : ℝ) / ‖σ (sD0 C a j)‖ :=
          norm_D_sub_le_bound F (haphi_le1.trans (hp1.trans hp_le_div))
            (hS_le.trans (hp1.trans hp_le_div)) (hDaphi.trans hp_le_div)
            ((le_div_iff₀ hsD_pos).mpr (by rw [mul_comm]; exact hDS))
        have := mul_le_mul_of_nonneg_left hDsub hsD_pos.le
        rwa [mul_div_cancel₀ _ hsD_pos.ne'] at this
      have hDQ : ‖σ (sD0 C a j)‖ * ‖F.D Q‖ ≤ (p.val : ℝ) := by
        have h1le : 1 ≤ (p.val : ℝ) / ‖σ (sD0 C a j)‖ := by
          rw [le_div_iff₀ hsD_pos, one_mul]; exact hsD_le.trans hp1
        have hphi_s_le1 : ‖σ ((a : K0 C a j) * (phi0 C a j ^ j - s0 C a j))‖ ≤ 1 := by
          rw [hσ, hphi_s]; exact abv_sD0_le_one C a j v
        have hD := norm_D_mul_le_bound F hR_le hphi_s_le1 h1le
          ((le_div_iff₀ hsD_pos).mpr (by rw [mul_comm]; exact hDR))
          ((le_div_iff₀ hsD_pos).mpr (by rw [mul_comm]; exact hD_aphi_S))
        have := mul_le_mul_of_nonneg_left hD hsD_pos.le
        rwa [mul_div_cancel₀ _ hsD_pos.ne'] at this
      -- Bound `‖σ sD0‖ * ‖F.D N‖ ≤ p^2 * ‖σ (1 - x0)‖`:
      have hDN : ‖σ (sD0 C a j)‖ * ‖F.D N‖ ≤ (p.val : ℝ) ^ 2 * ‖σ (1 - x0 C a j)‖ := by
        set M : ℂ_[p] := -((a : ℂ_[p]) * (σ (s50 C a j) * σ (phi0 C a j ^ j)))
        have hN_eq : N = M * ((k : ℂ_[p]) ^ 2) := by dsimp [N, M]; ring
        have hM_norm : ‖M‖ = ((p.val : ℝ) ^ eA)⁻¹ * ‖σ (s50 C a j)‖ := by
          dsimp [M]; rw [norm_neg, norm_mul, norm_mul, ha_norm, map_pow, norm_pow, hphi_norm,
            one_pow, mul_one]
        have hD_s5phi : ‖F.D (σ (s50 C a j) * σ (phi0 C a j ^ j))‖ ≤ (p.val : ℝ) :=
          norm_D_mul_le_bound F hs5_le (by rw [map_pow, norm_pow, hphi_norm, one_pow]) hp1
            hDs5 hDphij
        have hDa : ‖F.D (a : ℂ_[p])‖ ≤ (p.val : ℝ) * ((p.val : ℝ) ^ eA)⁻¹ := by
          rw [← ha_norm]; exact norm_D_natCast_le_p_mul F (by omega)
        have hDM : ‖F.D M‖ ≤ (p.val : ℝ) * ((p.val : ℝ) ^ eA)⁻¹ := by
          have hDM_pos : ‖F.D ((a : ℂ_[p]) * (σ (s50 C a j) * σ (phi0 C a j ^ j)))‖ ≤
              (p.val : ℝ) * ((p.val : ℝ) ^ eA)⁻¹ := by
            have hs5phi_le1 : ‖σ (s50 C a j) * σ (phi0 C a j ^ j)‖ ≤ 1 := by
              rw [norm_mul, map_pow, norm_pow, hphi_norm, one_pow, mul_one]; exact hs5_le
            refine norm_D_mul_general F ?_ ?_ ?_
            · rw [ha_norm]
              exact (mul_le_of_le_one_right (by positivity) hs5phi_le1).trans
                (le_mul_of_one_le_left (by positivity) hp1)
            · rw [ha_norm, mul_comm]; exact mul_le_mul_of_nonneg_right hD_s5phi (by positivity)
            · exact (mul_le_of_le_one_left (norm_nonneg _) hs5phi_le1).trans hDa
          have hM_le : ‖(a : ℂ_[p]) * (σ (s50 C a j) * σ (phi0 C a j ^ j))‖ ≤
              (p.val : ℝ) * ((p.val : ℝ) ^ eA)⁻¹ := by
            rw [norm_mul, norm_mul, ha_norm, map_pow, norm_pow, hphi_norm, one_pow, mul_one]
            exact (mul_le_of_le_one_right (by positivity) hs5_le).trans
              (le_mul_of_one_le_left (by positivity) hp1)
          exact norm_D_neg_le F hM_le hDM_pos
        have hk2_le : ‖(k : ℂ_[p]) ^ 2‖ ≤ (p.val : ℝ) * ‖σ (sD0 C a j)‖ * ‖σ (1 - x0 C a j)‖ := by
          have h1 : (p.val : ℝ)⁻¹ * ‖(k : ℂ_[p]) ^ 2‖ ≤ ‖σ (sD0 C a j)‖ * ‖σ (1 - x0 C a j)‖ := by
            rw [← hksq_norm]; exact mul_le_mul_of_nonneg_right hs5_ge (norm_nonneg _)
          have h2 := mul_le_mul_of_nonneg_left h1 hp_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul, ← mul_assoc] at h2
        have hM_k2 : ‖M‖ * ‖(k : ℂ_[p]) ^ 2‖ = ((p.val : ℝ) ^ eA)⁻¹ * ‖σ (sD0 C a j)‖ * ‖σ (1 - x0 C a j)‖ := by
          rw [hM_norm, mul_assoc, hksq_norm, ← mul_assoc]
        have hDN_raw : ‖F.D N‖ ≤ (p.val : ℝ) ^ 2 * ((p.val : ℝ) ^ eA)⁻¹ * ‖σ (sD0 C a j)‖ * ‖σ (1 - x0 C a j)‖ := by
          rw [hN_eq]
          refine norm_D_mul_general F ?_ ?_ ?_
          · rw [hM_k2]
            have hp2 : (1 : ℝ) ≤ (p.val : ℝ) ^ 2 := one_le_pow₀ hp1
            rw [mul_assoc ((p.val : ℝ) ^ 2), mul_assoc ((p.val : ℝ) ^ 2)]
            exact le_mul_of_one_le_left (by positivity) hp2
          · calc ‖M‖ * ‖F.D ((k : ℂ_[p]) ^ 2)‖
                ≤ ‖M‖ * ((p.val : ℝ) * ‖(k : ℂ_[p]) ^ 2‖) := mul_le_mul_of_nonneg_left hDk2 (norm_nonneg _)
              _ = (p.val : ℝ) * (‖M‖ * ‖(k : ℂ_[p]) ^ 2‖) := by ring
              _ = (p.val : ℝ) * (((p.val : ℝ) ^ eA)⁻¹ * ‖σ (sD0 C a j)‖ * ‖σ (1 - x0 C a j)‖) := by rw [hM_k2]
              _ ≤ (p.val : ℝ) ^ 2 * (((p.val : ℝ) ^ eA)⁻¹ * ‖σ (sD0 C a j)‖ * ‖σ (1 - x0 C a j)‖) := by
                  have hp_sq : (p.val : ℝ) ≤ (p.val : ℝ) ^ 2 := by nlinarith only [hp1]
                  exact mul_le_mul_of_nonneg_right hp_sq (by positivity)
              _ = (p.val : ℝ) ^ 2 * ((p.val : ℝ) ^ eA)⁻¹ * ‖σ (sD0 C a j)‖ * ‖σ (1 - x0 C a j)‖ := by ring
          · calc ‖(k : ℂ_[p]) ^ 2‖ * ‖F.D M‖
                ≤ ((p.val : ℝ) * ‖σ (sD0 C a j)‖ * ‖σ (1 - x0 C a j)‖) * ((p.val : ℝ) * ((p.val : ℝ) ^ eA)⁻¹) :=
                  mul_le_mul hk2_le hDM (norm_nonneg _) (by positivity)
              _ = (p.val : ℝ) ^ 2 * ((p.val : ℝ) ^ eA)⁻¹ * ‖σ (sD0 C a j)‖ * ‖σ (1 - x0 C a j)‖ := by ring
        have h1 : ((p.val : ℝ) ^ eA)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp1)
        have h2 : ‖σ (sD0 C a j)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hsD_le
        calc ‖σ (sD0 C a j)‖ * ‖F.D N‖
            ≤ ‖σ (sD0 C a j)‖ * ((p.val : ℝ) ^ 2 * ((p.val : ℝ) ^ eA)⁻¹ * ‖σ (sD0 C a j)‖ * ‖σ (1 - x0 C a j)‖) :=
              mul_le_mul_of_nonneg_left hDN_raw (norm_nonneg _)
          _ = ((p.val : ℝ) ^ eA)⁻¹ * ‖σ (sD0 C a j)‖ ^ 2 * ((p.val : ℝ) ^ 2 * ‖σ (1 - x0 C a j)‖) := by ring
          _ ≤ 1 * 1 * ((p.val : ℝ) ^ 2 * ‖σ (1 - x0 C a j)‖) :=
              mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (sq_nonneg _) zero_le_one) (by positivity)
          _ = (p.val : ℝ) ^ 2 * ‖σ (1 - x0 C a j)‖ := by ring
      -- Extract `‖F.D (σ (1 - x0))‖ ≤ p^(2 + eA + eD) * ‖σ (1 - x0)‖`:
      have hD1x : ‖F.D (σ (1 - x0 C a j))‖ ≤ (p.val : ℝ) ^ (2 + eA + eD) * ‖σ (1 - x0 C a j)‖ := by
        have hmul := F.D_mul Q (σ (1 - x0 C a j))
        rw [hQN] at hmul
        have hrew : Q * F.D (σ (1 - x0 C a j)) =
            (F.D N - σ (1 - x0 C a j) * F.D Q) -
              (F.D N - Q * F.D (σ (1 - x0 C a j)) - σ (1 - x0 C a j) * F.D Q) := by ring
        have hQ_D : ‖σ (sD0 C a j)‖ * ‖Q * F.D (σ (1 - x0 C a j))‖ ≤
            (p.val : ℝ) ^ 2 * ‖σ (1 - x0 C a j)‖ := by
          rw [hrew, sub_eq_add_neg, ← norm_mul, mul_add]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · rw [sub_eq_add_neg, mul_add]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
            · rw [norm_mul]; exact hDN
            · rw [norm_mul, norm_neg, norm_mul, show ‖σ (sD0 C a j)‖ * (‖σ (1 - x0 C a j)‖ * ‖F.D Q‖) =
                ‖σ (1 - x0 C a j)‖ * (‖σ (sD0 C a j)‖ * ‖F.D Q‖) by ring]
              calc ‖σ (1 - x0 C a j)‖ * (‖σ (sD0 C a j)‖ * ‖F.D Q‖)
                  ≤ ‖σ (1 - x0 C a j)‖ * (p.val : ℝ) := mul_le_mul_of_nonneg_left hDQ (norm_nonneg _)
                _ ≤ ‖σ (1 - x0 C a j)‖ * (p.val : ℝ) ^ 2 :=
                    mul_le_mul_of_nonneg_left (by nlinarith only [hp1]) (norm_nonneg _)
                _ = (p.val : ℝ) ^ 2 * ‖σ (1 - x0 C a j)‖ := mul_comm _ _
          · rw [norm_mul, norm_neg]
            calc ‖σ (sD0 C a j)‖ * ‖F.D N - Q * F.D (σ (1 - x0 C a j)) - σ (1 - x0 C a j) * F.D Q‖
                ≤ 1 * (‖Q‖ * ‖σ (1 - x0 C a j)‖) := mul_le_mul hsD_le hmul (norm_nonneg _) zero_le_one
              _ ≤ 1 * (1 * ‖σ (1 - x0 C a j)‖) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ_le1 (norm_nonneg _)) zero_le_one
              _ = 1 * ‖σ (1 - x0 C a j)‖ := by ring
              _ ≤ (p.val : ℝ) ^ 2 * ‖σ (1 - x0 C a j)‖ :=
                  mul_le_mul_of_nonneg_right (one_le_pow₀ hp1) (norm_nonneg _)
        rw [norm_mul, hQ_norm] at hQ_D
        have hLHS : ‖σ (sD0 C a j)‖ * (((p.val : ℝ) ^ eA)⁻¹ * ‖σ (sD0 C a j)‖ * ‖F.D (σ (1 - x0 C a j))‖) =
            ((p.val : ℝ) ^ (eA + eD))⁻¹ * ‖F.D (σ (1 - x0 C a j))‖ := by
          rw [show ‖σ (sD0 C a j)‖ * (((p.val : ℝ) ^ eA)⁻¹ * ‖σ (sD0 C a j)‖ * ‖F.D (σ (1 - x0 C a j))‖) =
              ((p.val : ℝ) ^ eA)⁻¹ * ‖σ (sD0 C a j)‖ ^ 2 * ‖F.D (σ (1 - x0 C a j))‖ by ring,
            hsD_sq, ← mul_inv, ← pow_add]
        rw [hLHS] at hQ_D
        have hmul_p := mul_le_mul_of_nonneg_left hQ_D (pow_nonneg hp_pos.le (eA + eD))
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp_pos.ne'), one_mul, ← mul_assoc,
          ← pow_add, show eA + eD + 2 = 2 + eA + eD by omega] at hmul_p
        exact hmul_p
      -- Taylor step: `‖F.D y‖ ≤ p^(3 + eA + eD) * ‖y‖`:
      have hD1x_y : ‖F.D (σ (1 - x0 C a j))‖ ≤ (p.val : ℝ) ^ (2 + eA + eD) * ‖y‖ :=
        hD1x.trans (mul_le_mul_of_nonneg_left h1x_le_y (by positivity))
      have hp_le_pow : (p.val : ℝ) ≤ (p.val : ℝ) ^ (2 + eA + eD) := by
        simpa [pow_one] using pow_le_pow_right₀ hp1 (show 1 ≤ 2 + eA + eD by omega)
      have h6Dy := norm_six_mul_D_y_of_D_one_sub_x0 F hC ha sgn hact σ hσ hζ_norm hp1 hp_le_pow hDζ hD1x_y
      have hDy : ‖F.D y‖ ≤ (p.val : ℝ) ^ (3 + eA + eD) * ‖y‖ := by
        have h1 : (p.val : ℝ)⁻¹ * ‖F.D y‖ ≤ (p.val : ℝ) ^ (2 + eA + eD) * ‖y‖ :=
          (mul_le_mul_of_nonneg_right h6_ge (norm_nonneg _)).trans h6Dy
        have h2 := mul_le_mul_of_nonneg_left h1 hp_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul, ← mul_assoc, ← pow_succ',
          show 2 + eA + eD + 1 = 3 + eA + eD by omega] at h2
        exact h2
      -- Pass from `y` to `slope = A / B`:
      set A : ℂ_[p] := σ ((flagSix m₀).cross (markP C a j sgn))
      set B : ℂ_[p] := σ ((flagSix m₀).pivot (markP C a j sgn))
      set t : ℂ_[p] := σ ((flagSix m₀).slope (markP C a j sgn))
      have hDc := norm_D_crossCoeff6_le F σ hζ_norm hp1 hDζ m₀
      have hDu := norm_D_pivotConst6_le F σ hζ_norm hp1 hDζ m₀
      have hDv := norm_D_pivotLin6_le F σ hζ_norm hp1 hDζ m₀
      have hc_le : ‖σ (crossCoeff6 C a j m₀)‖ ≤ 1 := by rw [hσ]; exact (abv_crossCoeff6_bounds C a j v m₀).2
      have hu_le : ‖σ (pivotConst6 C a j m₀)‖ ≤ 1 := by rw [hσ]; exact (abv_pivotConst6_bounds C a j v m₀).2
      have hlin_norm : ‖σ (pivotLin6 C a j m₀)‖ = 1 := by rw [hσ]; exact abv_pivotLin6_eq_one C a j v m₀
      have hB_ge : (p.val : ℝ)⁻¹ ≤ ‖B‖ := by
        rw [hσ, hpiv_v, ← hv]; exact (abv_pivotConst6_bounds C a j v m₀).1
      have hB_le : ‖B‖ ≤ 1 := by rw [hσ, hpiv_v]; exact (abv_pivotConst6_bounds C a j v m₀).2
      have hA_le : ‖A‖ ≤ ‖y‖ := by
        have hAeq : A = σ (crossCoeff6 C a j m₀) * y := by dsimp [A, y]; rw [flagSix_cross_markP, map_mul]
        rw [hAeq, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hc_le
      have hBtA : B * t = A := by
        dsimp [A, B, t]
        rw [← map_mul, UnimodFlag.slope, mul_div_cancel₀ _ (by
          intro h0; have hpos : 0 < ‖B‖ := lt_of_lt_of_le (inv_pos.mpr hp_pos) hB_ge
          dsimp [B] at hpos; rw [h0, map_zero, norm_zero] at hpos; exact lt_irrefl 0 hpos)]
      have ht_le_py : ‖t‖ ≤ (p.val : ℝ) * ‖y‖ := by
        have h1 : (p.val : ℝ)⁻¹ * ‖t‖ ≤ ‖y‖ := by
          calc (p.val : ℝ)⁻¹ * ‖t‖ ≤ ‖B‖ * ‖t‖ := mul_le_mul_of_nonneg_right hB_ge (norm_nonneg _)
            _ = ‖B * t‖ := (norm_mul _ _).symm
            _ = ‖A‖ := by rw [hBtA]
            _ ≤ ‖y‖ := hA_le
        have h2 := mul_le_mul_of_nonneg_left h1 hp_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul] at h2
      have hp_le_3 : (p.val : ℝ) ≤ (p.val : ℝ) ^ (3 + eA + eD) := by
        simpa [pow_one] using pow_le_pow_right₀ hp1 (show 1 ≤ 3 + eA + eD by omega)
      have h1_le_3 : (1 : ℝ) ≤ (p.val : ℝ) ^ (3 + eA + eD) := one_le_pow₀ hp1
      have hDA : ‖F.D A‖ ≤ (p.val : ℝ) ^ (3 + eA + eD) * ‖y‖ := by
        have hAeq : A = σ (crossCoeff6 C a j m₀) * y := by dsimp [A, y]; rw [flagSix_cross_markP, map_mul]
        rw [hAeq]
        refine norm_D_mul_general F ?_ ?_ ?_
        · exact (mul_le_of_le_one_left (norm_nonneg _) hc_le).trans
            (le_mul_of_one_le_left (norm_nonneg _) h1_le_3)
        · exact (mul_le_of_le_one_left (norm_nonneg _) hc_le).trans hDy
        · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hDc.trans hp_le_3) (norm_nonneg _)
      -- Also `p^(3 + eA + eD) * ‖y‖ ≤ 1` because `‖y‖ ≤ p * ‖1 - x0‖ ≤ p^{-(15 + 2eA + 2eD)}`!
      have hy_le_p1x : ‖y‖ ≤ (p.val : ℝ) * ‖σ (1 - x0 C a j)‖ := by
        have h1 : (p.val : ℝ)⁻¹ * ‖y‖ ≤ ‖σ (1 - x0 C a j)‖ := by
          rw [← hmul6, mul_comm (p.val : ℝ)⁻¹]; exact mul_le_mul_of_nonneg_left h6_ge (norm_nonneg y)
        have h2 := mul_le_mul_of_nonneg_left h1 hp_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul] at h2
      have hprod_le1 : (p.val : ℝ) ^ (3 + eA + eD) * ‖y‖ ≤ 1 := by
        have h1x_pow := active_abv_one_sub_x0_lt_pow hact hbad
        rw [← hσ, hv] at h1x_pow
        have h1 : (p.val : ℝ) ^ (3 + eA + eD) * ‖y‖ ≤
            (p.val : ℝ) ^ (4 + eA + eD) * ‖σ (1 - x0 C a j)‖ := by
          calc (p.val : ℝ) ^ (3 + eA + eD) * ‖y‖
              ≤ (p.val : ℝ) ^ (3 + eA + eD) * ((p.val : ℝ) * ‖σ (1 - x0 C a j)‖) :=
                mul_le_mul_of_nonneg_left hy_le_p1x (by positivity)
            _ = (p.val : ℝ) ^ (4 + eA + eD) * ‖σ (1 - x0 C a j)‖ := by
                rw [← mul_assoc, show 4 + eA + eD = (3 + eA + eD) + 1 by omega, pow_succ]
        refine h1.trans ?_
        have h2 : (p.val : ℝ) ^ (4 + eA + eD) * ‖σ (1 - x0 C a j)‖ ≤
            (p.val : ℝ) ^ ((4 + eA + eD : ℕ) : ℝ) *
              (p.val : ℝ) ^ (-(16 + 2 * (eA : ℝ) + 2 * (eD : ℝ))) := by
          rw [Real.rpow_natCast]; exact mul_le_mul_of_nonneg_left h1x_pow (by positivity)
        refine h2.trans ?_
        rw [← Real.rpow_add hp_pos]
        exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by push_cast; linarith)
      have hDB : ‖F.D B‖ ≤ (p.val : ℝ) := by
        have hBeq : B = σ (pivotConst6 C a j m₀) + σ (pivotLin6 C a j m₀) * y := by
          dsimp [B, y]; rw [flagSix_pivot_markP, map_add, map_mul]
        rw [hBeq]
        have hDly : ‖F.D (σ (pivotLin6 C a j m₀) * y)‖ ≤ (p.val : ℝ) := by
          have h1 : ‖F.D (σ (pivotLin6 C a j m₀) * y)‖ ≤ (p.val : ℝ) ^ (3 + eA + eD) * ‖y‖ := by
            refine norm_D_mul_general F ?_ ?_ ?_
            · rw [hlin_norm, one_mul]; exact le_mul_of_one_le_left (norm_nonneg _) h1_le_3
            · rw [hlin_norm, one_mul]; exact hDy
            · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hDv.trans hp_le_3) (norm_nonneg _)
          exact h1.trans (hprod_le1.trans hp1)
        have hly_le : ‖σ (pivotLin6 C a j m₀) * y‖ ≤ 1 := by
          rw [norm_mul, hlin_norm, one_mul]; exact hy_lt1.le
        exact norm_D_add_le F (hu_le.trans hp1) (hly_le.trans hp1) hDu hDly
      have hDt : ‖F.D t‖ ≤ (p.val : ℝ) ^ (5 + eA + eD) * ‖σ (1 - x0 C a j)‖ := by
        have hmul := F.D_mul B t
        rw [hBtA] at hmul
        have hrew : B * F.D t = (F.D A - t * F.D B) - (F.D A - B * F.D t - t * F.D B) := by ring
        have hB_Dt : ‖B * F.D t‖ ≤ (p.val : ℝ) ^ (3 + eA + eD) * ‖y‖ := by
          rw [hrew, sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · rw [sub_eq_add_neg]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hDA ?_)
            rw [norm_neg, norm_mul]
            have hp2_le : (p.val : ℝ) ^ 2 ≤ (p.val : ℝ) ^ (3 + eA + eD) :=
              pow_le_pow_right₀ hp1 (by omega)
            calc ‖t‖ * ‖F.D B‖ ≤ ((p.val : ℝ) * ‖y‖) * (p.val : ℝ) :=
                  mul_le_mul ht_le_py hDB (norm_nonneg _) (by positivity)
              _ = (p.val : ℝ) ^ 2 * ‖y‖ := by ring
              _ ≤ (p.val : ℝ) ^ (3 + eA + eD) * ‖y‖ := mul_le_mul_of_nonneg_right hp2_le (norm_nonneg _)
          · rw [norm_neg]
            calc ‖F.D A - B * F.D t - t * F.D B‖
                ≤ ‖B‖ * ‖t‖ := hmul
              _ = ‖A‖ := by rw [← norm_mul, hBtA]
              _ ≤ ‖y‖ := hA_le
              _ ≤ (p.val : ℝ) ^ (3 + eA + eD) * ‖y‖ := le_mul_of_one_le_left (norm_nonneg _) h1_le_3
        rw [norm_mul] at hB_Dt
        have h1 : (p.val : ℝ)⁻¹ * ‖F.D t‖ ≤ (p.val : ℝ) ^ (3 + eA + eD) * ‖y‖ :=
          (mul_le_mul_of_nonneg_right hB_ge (norm_nonneg _)).trans hB_Dt
        have h2 := mul_le_mul_of_nonneg_left h1 hp_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul, ← mul_assoc, ← pow_succ',
          show 3 + eA + eD + 1 = 4 + eA + eD by omega] at h2
        calc ‖F.D t‖ ≤ (p.val : ℝ) ^ (4 + eA + eD) * ‖y‖ := h2
          _ ≤ (p.val : ℝ) ^ (4 + eA + eD) * ((p.val : ℝ) * ‖σ (1 - x0 C a j)‖) :=
              mul_le_mul_of_nonneg_left hy_le_p1x (by positivity)
          _ = (p.val : ℝ) ^ (5 + eA + eD) * ‖σ (1 - x0 C a j)‖ := by
              rw [← mul_assoc, show 5 + eA + eD = (4 + eA + eD) + 1 by omega, pow_succ]
      rw [hfl]
      refine to_νR_of_norm_D_le F hDt ?_
      rw [Real.log_mul (pow_pos hp_pos _).ne' h1x_pos.ne', Real.log_pow, hσ]
      unfold placeD placeC lamBad
      rw [ite_eq_left hact, ite_eq_left hbad, ite_eq_left hact, ite_eq_left hbad, hv]
      have hlogp : 0 ≤ Real.log (p.val : ℝ) := Real.log_nonneg hp1
      dsimp [eA, eD]; push_cast; nlinarith
    · -- CASE 1A: GOOD ACTIVE PLACE!
      obtain ⟨hp3, hne5, hnda, hndD⟩ := gt_five_and_not_dvd_of_not_bad v.resPrime.property hbad
      obtain ⟨h2v, h3v, h6v⟩ := abv_two_and_three_eq_one_of_gt_three C a j hp3
      have h2_norm : ‖(2 : ℂ_[p])‖ = 1 := by simpa [← hσ, map_ofNat] using h2v
      have h3_norm : ‖(3 : ℂ_[p])‖ = 1 := by simpa [← hσ, map_ofNat] using h3v
      have h6_norm : ‖(6 : ℂ_[p])‖ = 1 := by simpa [← hσ, map_ofNat] using h6v
      have hs5_norm : ‖σ (s50 C a j)‖ = 1 := by rw [hσ]; exact abv_s50_eq_one_of_ne_five C a j hne5
      have hsD_norm : ‖σ (sD0 C a j)‖ = 1 := by rw [hσ]; exact abv_sD0_eq_one_of_not_dvd hC ha j hndD
      have ha_eq1 : ‖(a : ℂ_[p])‖ = 1 := by
        simpa [← hσ, map_natCast] using abv_natCast_eq_one_of_not_dvd v hnda
      have hQ_eq1 : ‖Q‖ = 1 := by
        dsimp [Q]; rw [norm_mul, hσ, map_mul, hr1, mul_one, ← hσ, map_natCast, ha_eq1, one_mul,
          hσ, hphi_s, ← hσ, hsD_norm]
      have hDζ : ‖F.D (σ (zeta0 C a j))‖ ≤ 1 := norm_D_zeta0_of_ne_three F σ h3_norm hζ_norm.le
      have hDs5 : ‖F.D (σ (s50 C a j))‖ ≤ 1 := norm_D_s50_le_one F σ h2_norm hs5_norm
      have hDphij : ‖F.D (σ (phi0 C a j ^ j))‖ ≤ 1 := (norm_D_phi0_pow_le F σ hphi_norm).1 hs5_norm
      obtain ⟨hDR, hDS⟩ := norm_sD0_mul_D_ar0_as0 F ha σ hs5_le hR_le hS_le le_rfl hDs5
      rw [hsD_norm, one_mul] at hDR hDS
      have hDQ : ‖F.D Q‖ ≤ 1 := by
        have hD_aphi : ‖F.D ((a : ℂ_[p]) * σ (phi0 C a j ^ j))‖ ≤ 1 :=
          norm_D_mul_le_bound F ha_eq1.le (by rw [map_pow, norm_pow, hphi_norm, one_pow]) le_rfl
            (TwoBand.Height.norm_D_natCast_le_one F a) hDphij
        have hrew : σ ((a : K0 C a j) * (phi0 C a j ^ j - s0 C a j)) =
            (a : ℂ_[p]) * σ (phi0 C a j ^ j) - σ ((a : K0 C a j) * s0 C a j) := by
          simp only [map_mul, map_sub, map_natCast]; ring
        have hD2 : ‖F.D (σ ((a : K0 C a j) * (phi0 C a j ^ j - s0 C a j)))‖ ≤ 1 := by
          rw [hrew]
          exact norm_D_sub_le_bound F (by rw [norm_mul, ha_eq1, map_pow, norm_pow, hphi_norm]; norm_num)
            hS_le hD_aphi hDS
        exact norm_D_mul_le_bound F hR_le (by rw [hσ, hphi_s, ← hσ, hsD_norm]) le_rfl hDR hD2
      have hk2_eq : ‖(k : ℂ_[p]) ^ 2‖ = ‖σ (1 - x0 C a j)‖ := by
        rw [hs5_norm, hsD_norm, one_mul, one_mul] at hksq_norm; exact hksq_norm
      have hDN : ‖F.D N‖ ≤ (p.val : ℝ) * ‖σ (1 - x0 C a j)‖ := by
        set M : ℂ_[p] := -((a : ℂ_[p]) * (σ (s50 C a j) * σ (phi0 C a j ^ j)))
        have hN_eq : N = M * ((k : ℂ_[p]) ^ 2) := by dsimp [N, M]; ring
        have hM_norm : ‖M‖ = 1 := by
          dsimp [M]; rw [norm_neg, norm_mul, norm_mul, ha_eq1, hs5_norm, map_pow, norm_pow,
            hphi_norm, one_pow, one_mul, one_mul]
        have hDM : ‖F.D M‖ ≤ 1 := by
          have h1 : ‖F.D (σ (s50 C a j) * σ (phi0 C a j ^ j))‖ ≤ 1 :=
            norm_D_mul_le_bound F hs5_norm.le (by rw [map_pow, norm_pow, hphi_norm, one_pow]) le_rfl
              hDs5 hDphij
          have h2 : ‖F.D ((a : ℂ_[p]) * (σ (s50 C a j) * σ (phi0 C a j ^ j)))‖ ≤ 1 :=
            norm_D_mul_le_bound F ha_eq1.le (by rw [norm_mul, hs5_norm, map_pow, norm_pow, hphi_norm]; norm_num)
              le_rfl (TwoBand.Height.norm_D_natCast_le_one F a) h1
          exact norm_D_neg_le F (by rw [norm_mul, norm_mul, ha_eq1, hs5_norm, map_pow, norm_pow, hphi_norm]; norm_num) h2
        rw [hN_eq]
        exact norm_D_mul_sharp F hM_norm.le hDM
          (by rw [hk2_eq]; exact le_mul_of_one_le_left (norm_nonneg _) hp1) (by rw [← hk2_eq]; exact hDk2)
      have hD1x : ‖F.D (σ (1 - x0 C a j))‖ ≤ (p.val : ℝ) * ‖σ (1 - x0 C a j)‖ := by
        have hmul := F.D_mul Q (σ (1 - x0 C a j))
        rw [hQN, hQ_eq1, one_mul] at hmul
        have hrew : Q * F.D (σ (1 - x0 C a j)) =
            (F.D N - σ (1 - x0 C a j) * F.D Q) -
              (F.D N - Q * F.D (σ (1 - x0 C a j)) - σ (1 - x0 C a j) * F.D Q) := by ring
        have hle : ‖Q * F.D (σ (1 - x0 C a j))‖ ≤ (p.val : ℝ) * ‖σ (1 - x0 C a j)‖ := by
          rw [hrew, sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · rw [sub_eq_add_neg]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hDN ?_)
            rw [norm_neg, norm_mul]
            exact (mul_le_of_le_one_right (norm_nonneg _) hDQ).trans
              (le_mul_of_one_le_left (norm_nonneg _) hp1)
          · rw [norm_neg]; exact hmul.trans (le_mul_of_one_le_left (norm_nonneg _) hp1)
        rwa [norm_mul, hQ_eq1, one_mul] at hle
      have hy_eq : ‖y‖ = ‖σ (1 - x0 C a j)‖ := by rw [← hmul6, h6_norm, mul_one]
      have hDy : ‖F.D y‖ ≤ (p.val : ℝ) * ‖y‖ := by
        have h := norm_six_mul_D_y_of_D_one_sub_x0 F hC ha sgn hact σ hσ hζ_norm le_rfl hp1 hDζ
          (by rwa [hy_eq])
        rwa [h6_norm, one_mul] at h
      -- Pass from `y` to `slope = A / B` with `‖B‖ = 1`:
      set A : ℂ_[p] := σ ((flagSix m₀).cross (markP C a j sgn))
      set B : ℂ_[p] := σ ((flagSix m₀).pivot (markP C a j sgn))
      set t : ℂ_[p] := σ ((flagSix m₀).slope (markP C a j sgn))
      obtain ⟨hcc1, hpc1⟩ := abv_crossCoeff6_and_pivotConst6_eq_one_of_gt_three C a j hp3 m₀
      have hDc := norm_D_crossCoeff6_le F σ hζ_norm le_rfl hDζ m₀
      have hDu := norm_D_pivotConst6_le F σ hζ_norm le_rfl hDζ m₀
      have hDv := norm_D_pivotLin6_le F σ hζ_norm le_rfl hDζ m₀
      have hc_norm : ‖σ (crossCoeff6 C a j m₀)‖ = 1 := by rw [hσ]; exact hcc1
      have hu_norm : ‖σ (pivotConst6 C a j m₀)‖ = 1 := by rw [hσ]; exact hpc1
      have hlin_norm : ‖σ (pivotLin6 C a j m₀)‖ = 1 := by rw [hσ]; exact abv_pivotLin6_eq_one C a j v m₀
      have hB_norm : ‖B‖ = 1 := by rw [hσ, hpiv_v, hpc1]
      have ht_norm : ‖t‖ = ‖y‖ := by rw [hσ, hgood_sl hbad, ← hσ, hy_eq]
      have hy_le_py : ‖y‖ ≤ (p.val : ℝ) * ‖y‖ := le_mul_of_one_le_left (norm_nonneg y) hp1
      have hDA : ‖F.D A‖ ≤ (p.val : ℝ) * ‖y‖ := by
        have hAeq : A = σ (crossCoeff6 C a j m₀) * y := by dsimp [A, y]; rw [flagSix_cross_markP, map_mul]
        rw [hAeq]; exact norm_D_mul_sharp F hc_norm.le hDc hy_le_py hDy
      have hDB : ‖F.D B‖ ≤ max 1 ((p.val : ℝ) * ‖y‖) := by
        have hBeq : B = σ (pivotConst6 C a j m₀) + σ (pivotLin6 C a j m₀) * y := by
          dsimp [B, y]; rw [flagSix_pivot_markP, map_add, map_mul]
        rw [hBeq]
        have hDly := norm_D_mul_sharp F hlin_norm.le hDv hy_le_py hDy
        have hprod_le : ‖σ (pivotLin6 C a j m₀) * y‖ ≤ 1 := by
          rw [norm_mul, hlin_norm, one_mul]; exact hy_lt1.le
        exact norm_D_add_le F (hu_norm.le.trans (le_max_left _ _))
          (hprod_le.trans (le_max_left _ _)) (hDu.trans (le_max_left _ _)) (hDly.trans (le_max_right _ _))
      have hBtA : B * t = A := by
        dsimp [A, B, t]
        rw [← map_mul, UnimodFlag.slope, mul_div_cancel₀ _ (by
          intro h0; dsimp [B] at hB_norm; rw [h0, map_zero, norm_zero] at hB_norm; norm_num at hB_norm)]
      have hDt : ‖F.D t‖ ≤ (p.val : ℝ) * ‖σ (1 - x0 C a j)‖ := by
        have hmul := F.D_mul B t
        rw [hBtA, hB_norm, ht_norm, one_mul] at hmul
        have hrew : B * F.D t = (F.D A - t * F.D B) - (F.D A - B * F.D t - t * F.D B) := by ring
        have hle : ‖B * F.D t‖ ≤ (p.val : ℝ) * ‖y‖ := by
          rw [hrew, sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · rw [sub_eq_add_neg]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hDA ?_)
            rw [norm_neg, norm_mul, ht_norm]
            refine (mul_le_mul_of_nonneg_left hDB (norm_nonneg _)).trans ?_
            rw [mul_max_of_nonneg _ _ (norm_nonneg _)]
            refine max_le (by rw [mul_one]; exact hy_le_py) ?_
            rw [show ‖y‖ * ((p.val : ℝ) * ‖y‖) = ((p.val : ℝ) * ‖y‖) * ‖y‖ by ring]
            exact mul_le_of_le_one_right (by positivity) hy_lt1.le
          · rw [norm_neg]; exact hmul.trans hy_le_py
        rw [norm_mul, hB_norm, one_mul, hy_eq] at hle; exact hle
      rw [hfl]
      refine to_νR_of_norm_D_le F hDt ?_
      rw [Real.log_mul hp_pos.ne' h1x_pos.ne', hσ]
      unfold placeD placeC
      rw [ite_eq_left hact, ite_eq_right hbad, ite_eq_left hact, ite_eq_right hbad, hv]
      ring_nf; exact le_rfl
  · -- INACTIVE PLACE (`¬ isActivePlace C a j v`): bad inactive vs good inactive.
    have hu6_rel : σ ((a : K0 C a j) * r0 C a j) * σ (uSgn C a j sgn) ^ 6 =
        (a : ℂ_[p]) * σ (phi0 C a j ^ j) := by
      have hK : ((a : K0 C a j) * r0 C a j) * uSgn C a j sgn ^ 6 = (a : K0 C a j) * phi0 C a j ^ j := by
        rw [uSgn_pow_six hC ha j sgn]; unfold x0; field_simp [r0_ne_zero ha j]
      have hC := congrArg σ hK
      simpa [map_mul, map_pow, map_natCast] using hC
    have hu_ne : σ (uSgn C a j sgn) ≠ 0 :=
      (map_ne_zero_iff σ σ.injective).mpr (uSgn_ne_zero hC ha j sgn)
    by_cases hbad : isBadPrime C a j v.resPrime.val
    · -- CASE 2B: BAD INACTIVE PLACE (`placeD = -LBad p = -(4 + 2 eA + eD) * log p`).
      have hDζ : ‖F.D (σ (zeta0 C a j))‖ ≤ (p.val : ℝ) := norm_D_zeta0_le_p F σ hζ_norm
      have hDs5 : ‖F.D (σ (s50 C a j))‖ ≤ (p.val : ℝ) := norm_D_s50_le_p F σ hs5_le
      have hDphij : ‖F.D (σ (phi0 C a j ^ j))‖ ≤ (p.val : ℝ) := (norm_D_phi0_pow_le F σ hphi_norm).2
      obtain ⟨hDR_sD, _⟩ := norm_sD0_mul_D_ar0_as0 F ha σ hs5_le hR_le hS_le hp1 hDs5
      have hsD_ge : ((p.val : ℝ) ^ eD)⁻¹ ≤ ‖σ (sD0 C a j)‖ := by
        have h1 : (((p.val : ℝ) ^ eD)⁻¹) ^ 2 ≤ ((p.val : ℝ) ^ eD)⁻¹ := by
          rw [sq]; exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hp1))
        nlinarith [norm_nonneg (σ (sD0 C a j)), hsD_sq]
      have hDR : ‖F.D (σ ((a : K0 C a j) * r0 C a j))‖ ≤ (p.val : ℝ) ^ (1 + eD) := by
        have h1 : ((p.val : ℝ) ^ eD)⁻¹ * ‖F.D (σ ((a : K0 C a j) * r0 C a j))‖ ≤ (p.val : ℝ) :=
          (mul_le_mul_of_nonneg_right hsD_ge (norm_nonneg _)).trans hDR_sD
        have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hp_pos.le eD)
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp_pos.ne'), one_mul] at h2
        rwa [show 1 + eD = eD + 1 by omega, pow_succ]
      have hD_aphi : ‖F.D ((a : ℂ_[p]) * σ (phi0 C a j ^ j))‖ ≤ (p.val : ℝ) ^ (1 + eD) := by
        have h1 : ‖F.D ((a : ℂ_[p]) * σ (phi0 C a j ^ j))‖ ≤ (p.val : ℝ) :=
          norm_D_mul_le_bound F (TwoBand.Height.norm_natCast_le_one F a)
            (by rw [map_pow, norm_pow, hphi_norm, one_pow]) hp1
            ((TwoBand.Height.norm_D_natCast_le_one F a).trans hp1) hDphij
        exact h1.trans (by simpa [pow_one] using pow_le_pow_right₀ hp1 (show 1 ≤ 1 + eD by omega))
      have hzz2_ge : (p.val : ℝ)⁻¹ ≤ ‖σ (zeta0 C a j ^ 2 - zeta0 C a j)‖ := by
        have h1 := (abv_pivotConst6_bounds C a j v ⟨0, by decide⟩).1
        simp only [pivotConst6] at h1
        rw [show zeta0 C a j ^ 2 - zeta0 C a j = -(zeta0 C a j - zeta0 C a j ^ 2) by ring,
          map_neg, norm_neg, hσ, ← hv]
        exact h1
      have hB1_eD : (1 : ℝ) ≤ (p.val : ℝ) ^ (1 + eD) := one_le_pow₀ hp1
      have haphi_le1 : ‖(a : ℂ_[p]) * σ (phi0 C a j ^ j)‖ ≤ 1 := by
        rw [norm_mul, map_pow, norm_pow, hphi_norm, one_pow, mul_one]
        exact TwoBand.Height.norm_natCast_le_one F a
      have hDt : ‖F.D (σ ((placeFlag hC ha sgn v).slope (markP C a j sgn)))‖ ≤
          (p.val : ℝ) ^ (4 + 2 * eA + eD) := by
        by_cases hu_le1 : ‖σ (uSgn C a j sgn)‖ ≤ 1
        · -- Subcase 1: `‖σ uSgn‖ ≤ 1`. Use `f₁(X) = R * X^6 - a * phi0^j`.
          set W : ℂ_[p] := σ (uSgn C a j sgn)
          let f₁ : (ℂ_[p])[X] := Polynomial.C (σ ((a : K0 C a j) * r0 C a j)) * Polynomial.X ^ 6 -
            Polynomial.C ((a : ℂ_[p]) * σ (phi0 C a j ^ j))
          have hf1_int : ∀ i, ‖f₁.coeff i‖ ≤ 1 := fun i => by
            simp only [f₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
            by_cases h0 : i = 0
            · subst h0
              simp only [ite_true, show (0 : ℕ) ≠ 6 by decide, ite_false, zero_sub, norm_neg]
              exact haphi_le1
            · by_cases h6 : i = 6
              · subst h6
                simp only [ite_true, show (6 : ℕ) ≠ 0 by decide, ite_false, sub_zero]
                exact hR_le
              · simp [h0, h6]
          have hf1_D : ∀ i, ‖F.D (f₁.coeff i)‖ ≤ (p.val : ℝ) ^ (1 + eD) := fun i => by
            simp only [f₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
            by_cases h0 : i = 0
            · subst h0; simpa using norm_D_neg_le F (haphi_le1.trans hB1_eD) hD_aphi
            · by_cases h6 : i = 6
              · subst h6; simpa using hDR
              · simp [h0, h6]
          have hf1_root : f₁.eval W = 0 := by
            simp only [f₁, W, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_X, Polynomial.eval_C]
            rw [hu6_rel, sub_self]
          have hf1_deriv : f₁.derivative.eval W = 6 * σ ((a : K0 C a j) * r0 C a j) * W ^ 5 := by
            have hd : f₁.derivative = Polynomial.C (6 * σ ((a : K0 C a j) * r0 C a j)) * Polynomial.X ^ 5 := by
              dsimp [f₁]
              rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
                Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
              simp only [Nat.cast_ofNat, map_mul, map_ofNat]
              ring
            rw [hd]; simp [mul_assoc]
          have hRW5_ge : ((p.val : ℝ) ^ eA)⁻¹ ≤ ‖σ ((a : K0 C a j) * r0 C a j) * W ^ 5‖ := by
            have hprod : ‖σ ((a : K0 C a j) * r0 C a j) * W ^ 5‖ * ‖W‖ = ((p.val : ℝ) ^ eA)⁻¹ := by
              rw [← norm_mul, show σ ((a : K0 C a j) * r0 C a j) * W ^ 5 * W =
                  σ ((a : K0 C a j) * r0 C a j) * W ^ 6 by ring, hu6_rel, norm_mul, ha_norm,
                map_pow, norm_pow, hphi_norm, one_pow, mul_one]
            calc ((p.val : ℝ) ^ eA)⁻¹ = ‖σ ((a : K0 C a j) * r0 C a j) * W ^ 5‖ * ‖W‖ := hprod.symm
              _ ≤ ‖σ ((a : K0 C a j) * r0 C a j) * W ^ 5‖ * 1 :=
                  mul_le_mul_of_nonneg_left hu_le1 (norm_nonneg _)
              _ = ‖σ ((a : K0 C a j) * r0 C a j) * W ^ 5‖ := mul_one _
          have hDW_mul := TwoBand.Height.norm_deriv_mul_D_le_of_poly F f₁ hf1_int hB1_eD hf1_D hu_le1 hf1_root
          rw [hf1_deriv, show 6 * σ ((a : K0 C a j) * r0 C a j) * W ^ 5 =
              6 * (σ ((a : K0 C a j) * r0 C a j) * W ^ 5) by ring, norm_mul, norm_mul] at hDW_mul
          have hDW : ‖F.D W‖ ≤ (p.val : ℝ) ^ (2 + eA + eD) := by
            have h1 : (p.val : ℝ)⁻¹ * ((p.val : ℝ) ^ eA)⁻¹ * ‖F.D W‖ ≤ (p.val : ℝ) ^ (1 + eD) :=
              (mul_le_mul_of_nonneg_right (mul_le_mul h6_ge hRW5_ge (by positivity) (norm_nonneg _))
                (norm_nonneg _)).trans hDW_mul
            have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hp_pos.le (pow_nonneg hp_pos.le eA))
            have hcancel : (p.val : ℝ) * (p.val : ℝ) ^ eA * ((p.val : ℝ)⁻¹ * ((p.val : ℝ) ^ eA)⁻¹ * ‖F.D W‖) =
                ‖F.D W‖ := by
              field_simp [hp_pos.ne', pow_ne_zero eA hp_pos.ne']
            rw [hcancel] at h2
            calc ‖F.D W‖ ≤ (p.val : ℝ) * (p.val : ℝ) ^ eA * (p.val : ℝ) ^ (1 + eD) := h2
              _ = (p.val : ℝ) ^ (2 + eA + eD) := by
                  rw [← pow_succ', ← pow_add, show eA + 1 + (1 + eD) = 2 + eA + eD by omega]
          set BW : ℝ := (p.val : ℝ) ^ (2 + eA + eD)
          have hBW_ge1 : (1 : ℝ) ≤ BW := one_le_pow₀ hp1
          have hBW_ge_p : (p.val : ℝ) ≤ BW := by
            simpa [pow_one] using pow_le_pow_right₀ hp1 (show 1 ≤ 2 + eA + eD by omega)
          have hP0_eq : (1 - W) = 1 * σ (markP C a j sgn 0) := by simp [markP, W]
          have hP1_eq : (σ (zeta0 C a j) - σ (zeta0 C a j) ^ 2 * W) = 1 * σ (markP C a j sgn 1) := by
            simp [markP, W]
          have hP0_le : ‖1 - W‖ ≤ 1 := by
            rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans
              (max_le (by simp) (by rw [norm_neg]; exact hu_le1))
          have hP1_le : ‖σ (zeta0 C a j) - σ (zeta0 C a j) ^ 2 * W‖ ≤ 1 := by
            rw [sub_eq_add_neg]; refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hζ_norm.le ?_)
            rw [norm_neg, norm_mul, norm_pow, hζ_norm, one_pow, one_mul]; exact hu_le1
          have hmax_ge : (p.val : ℝ)⁻¹ ≤ max ‖1 - W‖ ‖σ (zeta0 C a j) - σ (zeta0 C a j) ^ 2 * W‖ := by
            have hrel : σ (zeta0 C a j) ^ 2 * (1 - W) - (σ (zeta0 C a j) - σ (zeta0 C a j) ^ 2 * W) =
                σ (zeta0 C a j ^ 2 - zeta0 C a j) := by rw [map_sub, map_pow]; ring
            refine hzz2_ge.trans ?_
            rw [← hrel, sub_eq_add_neg]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
            · rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul]; exact le_max_left _ _
            · rw [norm_neg]; exact le_max_right _ _
          have hD1_B : ‖F.D (1 : ℂ_[p])‖ ≤ BW :=
            (show ‖F.D (1 : ℂ_[p])‖ ≤ 1 by simpa using TwoBand.Height.norm_D_natCast_le_one F 1).trans hBW_ge1
          have hDζ_B : ‖F.D (σ (zeta0 C a j))‖ ≤ BW := hDζ.trans hBW_ge_p
          have hDζ2_B : ‖F.D (σ (zeta0 C a j) ^ 2)‖ ≤ BW := by
            rw [sq]; exact norm_D_mul_le_bound F hζ_norm.le hζ_norm.le hBW_ge1 hDζ_B hDζ_B
          have hDP0 : ‖F.D (1 - W)‖ ≤ BW :=
            norm_D_sub_le_bound F (by rw [norm_one]; exact hBW_ge1) (hu_le1.trans hBW_ge1) hD1_B hDW
          have hDP1 : ‖F.D (σ (zeta0 C a j) - σ (zeta0 C a j) ^ 2 * W)‖ ≤ BW := by
            have hDprod := norm_D_mul_le_bound F (by rw [norm_pow, hζ_norm, one_pow]) hu_le1 hBW_ge1 hDζ2_B hDW
            have hple : ‖σ (zeta0 C a j) ^ 2 * W‖ ≤ 1 := by
              rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul]; exact hu_le1
            exact norm_D_sub_le_bound F (hζ_norm.le.trans hBW_ge1) (hple.trans hBW_ge1) hDζ_B hDprod
          have hsl := norm_D_coordFlag_slope_scaled F hC ha sgn hσ hact one_ne_zero hP0_eq hP1_eq
            hP0_le hP1_le (inv_pos.mpr hp_pos) hmax_ge hBW_ge1 hDP0 hDP1
          rw [div_inv_eq_mul] at hsl
          calc ‖F.D (σ ((placeFlag hC ha sgn v).slope (markP C a j sgn)))‖
              ≤ (p.val : ℝ) ^ (2 + eA + eD) * (p.val : ℝ) := hsl
            _ = (p.val : ℝ) ^ (3 + eA + eD) := by rw [← pow_succ, show 2 + eA + eD + 1 = 3 + eA + eD by omega]
            _ ≤ (p.val : ℝ) ^ (4 + 2 * eA + eD) := pow_le_pow_right₀ hp1 (by omega)
        · -- Subcase 2: `1 < ‖σ uSgn‖`. Use `W = (σ uSgn)⁻¹` (`‖W‖ < 1`) and `f₂(X) = a * phi0^j * X^6 - R`.
          push Not at hu_le1
          set W : ℂ_[p] := (σ (uSgn C a j sgn))⁻¹
          have hW_lt1 : ‖W‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hu_le1
          have hW_ne : W ≠ 0 := inv_ne_zero hu_ne
          have hW6_rel : ((a : ℂ_[p]) * σ (phi0 C a j ^ j)) * W ^ 6 = σ ((a : K0 C a j) * r0 C a j) := by
            dsimp [W]; rw [← hu6_rel, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 6 hu_ne), mul_one]
          let f₂ : (ℂ_[p])[X] := Polynomial.C ((a : ℂ_[p]) * σ (phi0 C a j ^ j)) * Polynomial.X ^ 6 -
            Polynomial.C (σ ((a : K0 C a j) * r0 C a j))
          have hf2_int : ∀ i, ‖f₂.coeff i‖ ≤ 1 := fun i => by
            simp only [f₂, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
            by_cases h0 : i = 0
            · subst h0
              simp only [ite_true, show (0 : ℕ) ≠ 6 by decide, ite_false, zero_sub, norm_neg]
              exact hR_le
            · by_cases h6 : i = 6
              · subst h6
                simp only [ite_true, show (6 : ℕ) ≠ 0 by decide, ite_false, sub_zero]
                exact haphi_le1
              · simp [h0, h6]
          have hf2_D : ∀ i, ‖F.D (f₂.coeff i)‖ ≤ (p.val : ℝ) ^ (1 + eD) := fun i => by
            simp only [f₂, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
            by_cases h0 : i = 0
            · subst h0; simpa using norm_D_neg_le F (hR_le.trans hB1_eD) hDR
            · by_cases h6 : i = 6
              · subst h6; simpa using hD_aphi
              · simp [h0, h6]
          have hf2_root : f₂.eval W = 0 := by
            simp only [f₂, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_X, Polynomial.eval_C]
            rw [hW6_rel, sub_self]
          have hf2_deriv : f₂.derivative.eval W = 6 * ((a : ℂ_[p]) * σ (phi0 C a j ^ j)) * W ^ 5 := by
            have hd : f₂.derivative = Polynomial.C (6 * ((a : ℂ_[p]) * σ (phi0 C a j ^ j))) * Polynomial.X ^ 5 := by
              dsimp [f₂]
              rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
                Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
              simp only [Nat.cast_ofNat, map_mul, map_ofNat]
              ring
            rw [hd]; simp [mul_assoc]
          have hR_ge : ((p.val : ℝ) ^ (2 * eA))⁻¹ ≤ ‖σ ((a : K0 C a j) * r0 C a j)‖ := by
            have hprod : ‖σ ((a : K0 C a j) * r0 C a j)‖ * ‖σ ((a : K0 C a j) * s0 C a j)‖ =
                ((p.val : ℝ) ^ (2 * eA))⁻¹ := by
              rw [← norm_mul, ← map_mul]
              have hK : ((a : K0 C a j) * r0 C a j) * ((a : K0 C a j) * s0 C a j) =
                  -(etaZ j : K0 C a j) * (a : K0 C a j) ^ 2 := by
                calc _ = (a : K0 C a j) ^ 2 * (r0 C a j * s0 C a j) := by ring
                  _ = -(etaZ j : K0 C a j) * (a : K0 C a j) ^ 2 := by rw [r0_mul_s0 ha j]; ring
              rw [hK, map_mul, map_neg, map_intCast, map_pow, map_natCast, norm_mul, norm_neg,
                norm_pow, ha_norm]
              have heta1 : ‖(etaZ j : ℂ_[p])‖ = 1 := by unfold etaZ; split_ifs <;> simp
              rw [heta1, one_mul, inv_pow, ← pow_mul, mul_comm eA 2]
            calc ((p.val : ℝ) ^ (2 * eA))⁻¹
                = ‖σ ((a : K0 C a j) * r0 C a j)‖ * ‖σ ((a : K0 C a j) * s0 C a j)‖ := hprod.symm
              _ ≤ ‖σ ((a : K0 C a j) * r0 C a j)‖ * 1 := mul_le_mul_of_nonneg_left hS_le (norm_nonneg _)
              _ = ‖σ ((a : K0 C a j) * r0 C a j)‖ := mul_one _
          have hAW5_ge : ((p.val : ℝ) ^ (2 * eA))⁻¹ ≤ ‖((a : ℂ_[p]) * σ (phi0 C a j ^ j)) * W ^ 5‖ := by
            have hprod : ‖((a : ℂ_[p]) * σ (phi0 C a j ^ j)) * W ^ 5‖ * ‖W‖ =
                ‖σ ((a : K0 C a j) * r0 C a j)‖ := by
              rw [← norm_mul, show ((a : ℂ_[p]) * σ (phi0 C a j ^ j)) * W ^ 5 * W =
                  ((a : ℂ_[p]) * σ (phi0 C a j ^ j)) * W ^ 6 by ring, hW6_rel]
            calc ((p.val : ℝ) ^ (2 * eA))⁻¹ ≤ ‖σ ((a : K0 C a j) * r0 C a j)‖ := hR_ge
              _ = ‖((a : ℂ_[p]) * σ (phi0 C a j ^ j)) * W ^ 5‖ * ‖W‖ := hprod.symm
              _ ≤ ‖((a : ℂ_[p]) * σ (phi0 C a j ^ j)) * W ^ 5‖ * 1 :=
                  mul_le_mul_of_nonneg_left hW_lt1.le (norm_nonneg _)
              _ = ‖((a : ℂ_[p]) * σ (phi0 C a j ^ j)) * W ^ 5‖ := mul_one _
          have hDW_mul := TwoBand.Height.norm_deriv_mul_D_le_of_poly F f₂ hf2_int hB1_eD hf2_D hW_lt1.le hf2_root
          rw [hf2_deriv, show 6 * ((a : ℂ_[p]) * σ (phi0 C a j ^ j)) * W ^ 5 =
              6 * (((a : ℂ_[p]) * σ (phi0 C a j ^ j)) * W ^ 5) by ring, norm_mul, norm_mul] at hDW_mul
          have hDW : ‖F.D W‖ ≤ (p.val : ℝ) ^ (2 + 2 * eA + eD) := by
            have h1 : (p.val : ℝ)⁻¹ * ((p.val : ℝ) ^ (2 * eA))⁻¹ * ‖F.D W‖ ≤ (p.val : ℝ) ^ (1 + eD) :=
              (mul_le_mul_of_nonneg_right (mul_le_mul h6_ge hAW5_ge (by positivity) (norm_nonneg _))
                (norm_nonneg _)).trans hDW_mul
            have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hp_pos.le (pow_nonneg hp_pos.le (2 * eA)))
            have hcancel : (p.val : ℝ) * (p.val : ℝ) ^ (2 * eA) *
                ((p.val : ℝ)⁻¹ * ((p.val : ℝ) ^ (2 * eA))⁻¹ * ‖F.D W‖) = ‖F.D W‖ := by
              field_simp [hp_pos.ne', pow_ne_zero (2 * eA) hp_pos.ne']
            rw [hcancel] at h2
            calc ‖F.D W‖ ≤ (p.val : ℝ) * (p.val : ℝ) ^ (2 * eA) * (p.val : ℝ) ^ (1 + eD) := h2
              _ = (p.val : ℝ) ^ (2 + 2 * eA + eD) := by
                  rw [← pow_succ', ← pow_add, show 2 * eA + 1 + (1 + eD) = 2 + 2 * eA + eD by omega]
          set BW : ℝ := (p.val : ℝ) ^ (2 + 2 * eA + eD)
          have hBW_ge1 : (1 : ℝ) ≤ BW := one_le_pow₀ hp1
          have hBW_ge_p : (p.val : ℝ) ≤ BW := by
            simpa [pow_one] using pow_le_pow_right₀ hp1 (show 1 ≤ 2 + 2 * eA + eD by omega)
          set P0 : ℂ_[p] := W - 1
          set P1 : ℂ_[p] := σ (zeta0 C a j) * W - σ (zeta0 C a j) ^ 2
          have hP0_eq : P0 = W * σ (markP C a j sgn 0) := by
            dsimp [P0, W]; simp only [markP, Matrix.cons_val_zero, map_sub, map_one]
            rw [mul_sub, mul_one, inv_mul_cancel₀ hu_ne]
          have hP1_eq : P1 = W * σ (markP C a j sgn 1) := by
            dsimp [P1, W]; simp only [markP, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, map_mul, map_pow]
            rw [mul_sub, show (σ (uSgn C a j sgn))⁻¹ * (σ (zeta0 C a j) ^ 2 * σ (uSgn C a j sgn)) =
              σ (zeta0 C a j) ^ 2 * ((σ (uSgn C a j sgn))⁻¹ * σ (uSgn C a j sgn)) by ring,
              inv_mul_cancel₀ hu_ne, mul_one, mul_comm]
          have hP0_eq1 : ‖P0‖ = 1 := by
            apply le_antisymm
            · dsimp [P0]; rw [sub_eq_add_neg]
              exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hW_lt1.le (by simp))
            · have h1 : (1 : ℂ_[p]) = W - P0 := by dsimp [P0]; ring
              have htri := IsUltrametricDist.norm_add_le_max W (-P0)
              rw [← sub_eq_add_neg, ← h1, norm_one, norm_neg] at htri
              rcases le_max_iff.mp htri with hbad' | hok
              · linarith
              · exact hok
          have hP1_le : ‖P1‖ ≤ 1 := by
            dsimp [P1]; rw [sub_eq_add_neg]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
            · rw [norm_mul, hζ_norm, one_mul]; exact hW_lt1.le
            · rw [norm_neg, norm_pow, hζ_norm, one_pow]
          have hmax_ge : (1 : ℝ) ≤ max ‖P0‖ ‖P1‖ := hP0_eq1 ▸ le_max_left _ _
          have hD1_B : ‖F.D (1 : ℂ_[p])‖ ≤ BW :=
            (show ‖F.D (1 : ℂ_[p])‖ ≤ 1 by simpa using TwoBand.Height.norm_D_natCast_le_one F 1).trans hBW_ge1
          have hDζ_B : ‖F.D (σ (zeta0 C a j))‖ ≤ BW := hDζ.trans hBW_ge_p
          have hDζ2_B : ‖F.D (σ (zeta0 C a j) ^ 2)‖ ≤ BW := by
            rw [sq]; exact norm_D_mul_le_bound F hζ_norm.le hζ_norm.le hBW_ge1 hDζ_B hDζ_B
          have hDP0 : ‖F.D P0‖ ≤ BW :=
            norm_D_sub_le_bound F (hW_lt1.le.trans hBW_ge1) (by rw [norm_one]; exact hBW_ge1) hDW hD1_B
          have hDP1 : ‖F.D P1‖ ≤ BW := by
            have hDprod := norm_D_mul_le_bound F hζ_norm.le hW_lt1.le hBW_ge1 hDζ_B hDW
            have hple : ‖σ (zeta0 C a j) * W‖ ≤ 1 := by rw [norm_mul, hζ_norm, one_mul]; exact hW_lt1.le
            have hζ2_le : ‖σ (zeta0 C a j) ^ 2‖ ≤ 1 := by rw [norm_pow, hζ_norm, one_pow]
            exact norm_D_sub_le_bound F (hple.trans hBW_ge1) (hζ2_le.trans hBW_ge1) hDprod hDζ2_B
          have hsl := norm_D_coordFlag_slope_scaled F hC ha sgn hσ hact hW_ne hP0_eq hP1_eq
            hP0_eq1.le hP1_le zero_lt_one hmax_ge hBW_ge1 hDP0 hDP1
          rw [div_one] at hsl
          exact hsl.trans (pow_le_pow_right₀ hp1 (by omega))
      refine to_νR_of_norm_D_le F hDt ?_
      rw [Real.log_pow]
      unfold placeD LBad
      rw [ite_eq_right hact, ite_eq_left hbad, hv]
      dsimp [eA, eD]; push_cast; ring_nf; exact le_rfl
    · -- CASE 2A: GOOD INACTIVE PLACE (`placeD = 0`).
      obtain ⟨hp3, hne5, hnda, hndD⟩ := gt_five_and_not_dvd_of_not_bad v.resPrime.property hbad
      obtain ⟨h2v, h3v, h6v⟩ := abv_two_and_three_eq_one_of_gt_three C a j hp3
      have h2_norm : ‖(2 : ℂ_[p])‖ = 1 := by simpa [← hσ, map_ofNat] using h2v
      have h3_norm : ‖(3 : ℂ_[p])‖ = 1 := by simpa [← hσ, map_ofNat] using h3v
      have h6_norm : ‖(6 : ℂ_[p])‖ = 1 := by simpa [← hσ, map_ofNat] using h6v
      have hs5_norm : ‖σ (s50 C a j)‖ = 1 := by rw [hσ]; exact abv_s50_eq_one_of_ne_five C a j hne5
      have hsD_norm : ‖σ (sD0 C a j)‖ = 1 := by rw [hσ]; exact abv_sD0_eq_one_of_not_dvd hC ha j hndD
      have ha_eq1 : ‖(a : ℂ_[p])‖ = 1 := by
        simpa [← hσ, map_natCast] using abv_natCast_eq_one_of_not_dvd v hnda
      have hU_norm : ‖σ (uSgn C a j sgn)‖ = 1 := by
        rw [hσ]; exact abv_uSgn_eq_one_of_not_dvd hC ha j sgn hnda
      have hR_eq1 : ‖σ ((a : K0 C a j) * r0 C a j)‖ = 1 := by
        rw [hσ, map_mul, abv_natCast_eq_one_of_not_dvd v hnda, (abv_r0_eq_one_of_not_dvd ha j hnda).1,
          one_mul]
      have hDζ : ‖F.D (σ (zeta0 C a j))‖ ≤ 1 := norm_D_zeta0_of_ne_three F σ h3_norm hζ_norm.le
      have hDs5 : ‖F.D (σ (s50 C a j))‖ ≤ 1 := norm_D_s50_le_one F σ h2_norm hs5_norm
      have hDphij : ‖F.D (σ (phi0 C a j ^ j))‖ ≤ 1 := (norm_D_phi0_pow_le F σ hphi_norm).1 hs5_norm
      obtain ⟨hDR, _⟩ := norm_sD0_mul_D_ar0_as0 F ha σ hs5_le hR_le hS_le le_rfl hDs5
      rw [hsD_norm, one_mul] at hDR
      have hD_aphi : ‖F.D ((a : ℂ_[p]) * σ (phi0 C a j ^ j))‖ ≤ 1 :=
        norm_D_mul_le_bound F ha_eq1.le (by rw [map_pow, norm_pow, hphi_norm, one_pow]) le_rfl
          (TwoBand.Height.norm_D_natCast_le_one F a) hDphij
      have haphi_eq1 : ‖(a : ℂ_[p]) * σ (phi0 C a j ^ j)‖ = 1 := by
        rw [norm_mul, ha_eq1, map_pow, norm_pow, hphi_norm, one_pow, one_mul]
      -- From `f₁(X) = R * X^6 - a * phi0^j`, get `‖F.D (σ uSgn)‖ ≤ 1`.
      let f₁ : (ℂ_[p])[X] := Polynomial.C (σ ((a : K0 C a j) * r0 C a j)) * Polynomial.X ^ 6 -
        Polynomial.C ((a : ℂ_[p]) * σ (phi0 C a j ^ j))
      have hf1_int : ∀ i, ‖f₁.coeff i‖ ≤ 1 := fun i => by
        simp only [f₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
        by_cases h0 : i = 0
        · subst h0
          simp only [ite_true, show (0 : ℕ) ≠ 6 by decide, ite_false, zero_sub, norm_neg]
          exact haphi_eq1.le
        · by_cases h6 : i = 6
          · subst h6
            simp only [ite_true, show (6 : ℕ) ≠ 0 by decide, ite_false, sub_zero]
            exact hR_eq1.le
          · simp [h0, h6]
      have hf1_D : ∀ i, ‖F.D (f₁.coeff i)‖ ≤ 1 := fun i => by
        simp only [f₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
        by_cases h0 : i = 0
        · subst h0; simpa using norm_D_neg_le F haphi_eq1.le hD_aphi
        · by_cases h6 : i = 6
          · subst h6; simpa using hDR
          · simp [h0, h6]
      have hf1_root : f₁.eval (σ (uSgn C a j sgn)) = 0 := by
        simp only [f₁, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C]
        rw [hu6_rel, sub_self]
      have hf1_deriv : ‖f₁.derivative.eval (σ (uSgn C a j sgn))‖ = 1 := by
        have hd : f₁.derivative = Polynomial.C (6 * σ ((a : K0 C a j) * r0 C a j)) * Polynomial.X ^ 5 := by
          dsimp [f₁]
          rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
            Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
          simp only [Nat.cast_ofNat, map_mul, map_ofNat]
          ring
        rw [hd, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          norm_mul, norm_mul, norm_pow, h6_norm, hR_eq1, hU_norm]; norm_num
      have hDU : ‖F.D (σ (uSgn C a j sgn))‖ ≤ 1 := by
        have h := TwoBand.Height.norm_deriv_mul_D_le_of_poly F f₁ hf1_int le_rfl hf1_D hU_norm.le hf1_root
        rwa [norm_mul, hf1_deriv, one_mul] at h
      have hP0_eq : σ (markP C a j sgn 0) = 1 - σ (uSgn C a j sgn) := by simp [markP]
      have hP1_eq : σ (markP C a j sgn 1) = σ (zeta0 C a j) - σ (zeta0 C a j) ^ 2 * σ (uSgn C a j sgn) := by
        simp [markP]
      have hP0_le : ‖σ (markP C a j sgn 0)‖ ≤ 1 := by
        rw [hP0_eq, sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) (by rw [norm_neg]; exact hU_norm.le))
      have hP1_le : ‖σ (markP C a j sgn 1)‖ ≤ 1 := by
        rw [hP1_eq, sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hζ_norm.le ?_)
        rw [norm_neg, norm_mul, norm_pow, hζ_norm, one_pow, one_mul]; exact hU_norm.le
      have hDP0 : ‖F.D (σ (markP C a j sgn 0))‖ ≤ 1 := by
        rw [hP0_eq]
        exact norm_D_sub_le_bound F (by simp) hU_norm.le
          (by simpa using TwoBand.Height.norm_D_natCast_le_one F 1) hDU
      have hDP1 : ‖F.D (σ (markP C a j sgn 1))‖ ≤ 1 := by
        rw [hP1_eq]
        have hDζ2 : ‖F.D (σ (zeta0 C a j) ^ 2)‖ ≤ 1 := by
          rw [sq]; exact norm_D_mul_le_bound F hζ_norm.le hζ_norm.le le_rfl hDζ hDζ
        have hDprod : ‖F.D (σ (zeta0 C a j) ^ 2 * σ (uSgn C a j sgn))‖ ≤ 1 :=
          norm_D_mul_le_bound F (by rw [norm_pow, hζ_norm, one_pow]) hU_norm.le le_rfl hDζ2 hDU
        exact norm_D_sub_le_bound F hζ_norm.le
          (by rw [norm_mul, norm_pow, hζ_norm, hU_norm]; norm_num) hDζ hDprod
      have hmax_ge : (1 : ℝ) ≤ max ‖σ (markP C a j sgn 0)‖ ‖σ (markP C a j sgn 1)‖ := by
        have hrel : σ (zeta0 C a j) ^ 2 * σ (markP C a j sgn 0) - σ (markP C a j sgn 1) =
            σ (zeta0 C a j ^ 2 - zeta0 C a j) := by
          rw [hP0_eq, hP1_eq, map_sub, map_pow]; ring
        have hzz1 : ‖σ (zeta0 C a j ^ 2 - zeta0 C a j)‖ = 1 := by
          have h1 := (abv_crossCoeff6_and_pivotConst6_eq_one_of_gt_three C a j hp3 ⟨0, by decide⟩).2
          simp only [pivotConst6] at h1
          rw [show zeta0 C a j ^ 2 - zeta0 C a j = -(zeta0 C a j - zeta0 C a j ^ 2) by ring,
            map_neg, norm_neg, hσ]; exact h1
        rw [← hzz1, ← hrel, sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul]; exact le_max_left _ _
        · rw [norm_neg]; exact le_max_right _ _
      have hDt := norm_D_coordFlag_slope_scaled F hC ha sgn hσ hact one_ne_zero
        (one_mul _).symm (one_mul _).symm hP0_le hP1_le zero_lt_one hmax_ge le_rfl hDP0 hDP1
      rw [div_one] at hDt
      refine to_νR_of_norm_D_le F hDt ?_
      unfold placeD; rw [ite_eq_right hact, ite_eq_right hbad, Real.log_one, neg_zero]

end LocalDerivativeBounds

/-! ## Section 4 · Finite Prime Set, Bad-Prime Totals, and Half-Mass Stability -/

/-- Finite set of primes dividing `30 * a * |Δ| * k`. Outside this set, every finite place is
good and inactive (`placeWeight = placeC = placeD = 0`). -/
def badPrimesA245046 (C a j k : ℕ) : Finset Nat.Primes :=
  let P : Finset ℕ := (30 * a * (deltaZ C a j).natAbs * k).primeFactors
  (P.filter Nat.Prime).attach.image fun q => ⟨q.1, (Finset.mem_filter.mp q.2).2⟩

lemma not_mem_badPrimesA245046_iff {C a j k : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (hk : 1 ≤ k)
    {q : Nat.Primes} (hq : q ∉ badPrimesA245046 C a j k) :
    ¬ isBadPrime C a j q.val ∧ ¬ q.val ∣ k := by
  have hM_ne : 30 * a * (deltaZ C a j).natAbs * k ≠ 0 := by
    have hD_ne : (deltaZ C a j).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (deltaZ_ne_zero hC ha j)
    positivity
  have hmem : ∀ h : q.val ∣ 30 * a * (deltaZ C a j).natAbs * k, q ∈ badPrimesA245046 C a j k := fun h =>
    Finset.mem_image.mpr ⟨⟨q.val, Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨q.property, h, hM_ne⟩, q.property⟩⟩,
      Finset.mem_attach _ _, Subtype.ext rfl⟩
  exact ⟨fun h1 => hq (hmem (dvd_mul_of_dvd_left h1 k)),
         fun h2 => hq (hmem (dvd_mul_of_dvd_right h2 _))⟩

lemma not_active_of_not_mem_badPrimes {C a j k : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (hk : 1 ≤ k)
    (heq : k ^ 2 + C = a * Nat.fib j) {v : FinPlace (K0 C a j)}
    (hv : v.resPrime ∉ badPrimesA245046 C a j k) :
    ¬ isBadPrime C a j v.resPrime.val ∧ ¬ isActivePlace C a j v := by
  obtain ⟨hnbad, hndk⟩ := not_mem_badPrimesA245046_iff hC ha hk hv
  refine ⟨hnbad, fun hact => ?_⟩
  exact hndk (active_local_identities hC ha hk heq hact).2.2.2

/-- Total active contact mass `Z_act = ∑ᶠ v, n_v * placeC v`. -/
def Z_act (C a j : ℕ) : ℝ :=
  ∑ᶠ v : FinPlace (K0 C a j), v.place.weight * placeC C a j v

/-- Bad-prime threshold sum `BadSum = ∑_{p ∣ 30 a |Δ|} (2 * lamBad p + 4 * log p)`. -/
def BadSum (C a j : ℕ) : ℝ :=
  ∑ q ∈ (30 * a * (deltaZ C a j).natAbs).primeFactors,
    (2 * lamBad C a j q + 4 * Real.log (q : ℝ))

/-- Bad-prime inactive derivative loss sum `LBadSum = ∑_{p ∣ 30 a |Δ|} LBad p`. -/
def LBadSum (C a j : ℕ) : ℝ :=
  ∑ q ∈ (30 * a * (deltaZ C a j).natAbs).primeFactors, LBad C a j q

lemma hasFiniteSupport_placeC {C a j k : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (hk : 1 ≤ k)
    (heq : k ^ 2 + C = a * Nat.fib j) :
    Function.HasFiniteSupport (fun v : FinPlace (K0 C a j) => v.place.weight * placeC C a j v) := by
  let V : Finset (FinPlace (K0 C a j)) :=
    (badPrimesA245046 C a j k).biUnion fun q => pPlaces (K0 C a j) q.val
  refine V.finite_toSet.subset fun v hv => ?_
  simp only [Function.mem_support, ne_eq] at hv
  have hmem : v.resPrime ∈ badPrimesA245046 C a j k := by
    by_contra hnot
    have hnact := (not_active_of_not_mem_badPrimes hC ha hk heq hnot).2
    have hc0 : placeC C a j v = 0 := by unfold placeC; rw [ite_eq_right hnact]
    exact hv (by rw [hc0, mul_zero])
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v.resPrime, hmem, mem_pPlaces.mpr rfl⟩)

lemma hasFiniteSupport_placeWeight {C a j k : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (hk : 1 ≤ k)
    (sgn : Bool) (heq : k ^ 2 + C = a * Nat.fib j) :
    Function.HasFiniteSupport (fun v : FinPlace (K0 C a j) =>
      v.place.weight * placeWeight hC ha sgn v) := by
  refine (hasFiniteSupport_placeC hC ha hk heq).subset fun v hv => ?_
  simp only [Function.mem_support, ne_eq] at hv ⊢
  intro h0
  have hc0 : placeC C a j v = 0 := (mul_eq_zero.mp h0).resolve_left v.place.weight_pos.ne'
  have hw0 : placeWeight hC ha sgn v = 0 := by
    unfold placeWeight; split_ifs <;> simp [hc0]
  exact hv (by rw [hw0, mul_zero])

/-- Difference between `Z(1 - x₀)` and `Z_act` is bounded by `BadSum`. -/
theorem Z_one_sub_x0_sub_Z_act_le {C a j k : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (hk : 1 ≤ k)
    (heq : k ^ 2 + C = a * Nat.fib j) :
    Z_one_sub_x0 C a j - Z_act C a j ≤ BadSum C a j := by
  have hne : 1 - x0 C a j ≠ 0 := one_sub_x0_ne_zero ha hk heq
  have hM_ne : 30 * a * (deltaZ C a j).natAbs ≠ 0 := by
    have hD_ne : (deltaZ C a j).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (deltaZ_ne_zero hC ha j)
    positivity
  let P_bad : Finset ℕ := (30 * a * (deltaZ C a j).natAbs).primeFactors
  let V_bad : Finset (FinPlace (K0 C a j)) := P_bad.biUnion fun q => pPlaces (K0 C a j) q
  have hsupp_rhs : Function.HasFiniteSupport (fun v : FinPlace (K0 C a j) =>
      if isBadPrime C a j v.resPrime.val then
        v.place.weight * (2 * lamBad C a j v.resPrime.val + 4 * Real.log (v.resPrime.val : ℝ))
      else 0) := by
    refine V_bad.finite_toSet.subset fun v hv => ?_
    simp only [Function.mem_support, ne_eq] at hv
    have hbad : isBadPrime C a j v.resPrime.val := by by_contra hn; exact hv (ite_eq_right hn)
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨v.resPrime.val, Nat.mem_primeFactors.mpr ⟨v.resPrime.property, hbad, hM_ne⟩, mem_pPlaces.mpr rfl⟩)
  have hpt : ∀ v : FinPlace (K0 C a j),
      (if v.abv (1 - x0 C a j) < 1 then v.place.weight * (-Real.log (v.abv (1 - x0 C a j))) else 0) -
        v.place.weight * placeC C a j v ≤
      if isBadPrime C a j v.resPrime.val then
        v.place.weight * (2 * lamBad C a j v.resPrime.val + 4 * Real.log (v.resPrime.val : ℝ))
      else 0 := by
    intro v
    have h1x_ne : v.abv (1 - x0 C a j) ≠ 0 := (v.abv.pos hne).ne'
    have hlam_nn := lamBad_nonneg C a j v.resPrime.property
    have hlogp_nn : 0 ≤ Real.log (v.resPrime.val : ℝ) :=
      Real.log_nonneg (by exact_mod_cast v.resPrime.property.one_le)
    by_cases hbad : isBadPrime C a j v.resPrime.val
    · rw [ite_eq_left hbad]
      by_cases hact : isActivePlace C a j v
      · have hlt1 : v.abv (1 - x0 C a j) < 1 := active_abv_one_sub_x0_lt_one hact
        rw [ite_eq_left hlt1]
        unfold placeC; rw [ite_eq_left hact, ite_eq_left hbad]
        have hwn := v.place.weight_pos.le
        nlinarith
      · have hc0 : placeC C a j v = 0 := by unfold placeC; rw [ite_eq_right hact]
        rw [hc0, mul_zero, sub_zero]
        by_cases hlt1 : v.abv (1 - x0 C a j) < 1
        · rw [ite_eq_left hlt1]
          have hnot_ge : ¬ (2 * lamBad C a j v.resPrime.val + 4 * Real.log (v.resPrime.val : ℝ) ≤
              -Real.log (v.abv (1 - x0 C a j))) := fun h =>
            hact ⟨h1x_ne, by rw [ite_eq_left hbad]; exact h⟩
          push Not at hnot_ge
          exact mul_le_mul_of_nonneg_left hnot_ge.le v.place.weight_pos.le
        · rw [ite_eq_right hlt1]
          exact mul_nonneg v.place.weight_pos.le (by linarith)
    · rw [ite_eq_right hbad]
      by_cases hlt1 : v.abv (1 - x0 C a j) < 1
      · have hact : isActivePlace C a j v := ⟨h1x_ne, by rw [ite_eq_right hbad]; exact hlt1⟩
        rw [ite_eq_left hlt1]
        unfold placeC; rw [ite_eq_left hact, ite_eq_right hbad]; linarith
      · have hnact : ¬ isActivePlace C a j v := fun h => by
          have h2 := h.2; rw [ite_eq_right hbad] at h2; exact hlt1 h2
        rw [ite_eq_right hlt1]
        unfold placeC; rw [ite_eq_right hnact]; norm_num
  unfold Z_one_sub_x0 Z_act
  rw [← finsum_sub_distrib (hasFiniteSupport_Z_one_sub_x0 hne) (hasFiniteSupport_placeC hC ha hk heq)]
  refine (finsum_le_finsum ((hasFiniteSupport_Z_one_sub_x0 hne).sub
    (hasFiniteSupport_placeC hC ha hk heq)) hsupp_rhs hpt).trans (le_of_eq ?_)
  rw [finsum_eq_sum_of_support_subset _ (s := V_bad)]
  · rw [Finset.sum_biUnion]
    · unfold BadSum
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have : Fact q.Prime := ⟨hqp⟩
      have hqbad : isBadPrime C a j q := Nat.dvd_of_mem_primeFactors hq
      have hinner : ∑ v ∈ pPlaces (K0 C a j) q,
          (if isBadPrime C a j v.resPrime.val then
            v.place.weight * (2 * lamBad C a j v.resPrime.val + 4 * Real.log (v.resPrime.val : ℝ))
          else 0) =
          (∑ v ∈ pPlaces (K0 C a j) q, v.place.weight) *
            (2 * lamBad C a j q + 4 * Real.log (q : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v hv => by rw [mem_pPlaces.mp hv, ite_eq_left hqbad]
      rw [hinner, sum_weight_pPlaces, one_mul]
    · intro q₁ _ q₂ _ hne'
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne' ((mem_pPlaces.mp hv₁).symm.trans (mem_pPlaces.mp hv₂))
  · intro v hv
    simp only [Function.mem_support, ne_eq] at hv
    have hbad : isBadPrime C a j v.resPrime.val := by by_contra hn; exact hv (ite_eq_right hn)
    exact Finset.mem_biUnion.mpr
      ⟨v.resPrime.val, Nat.mem_primeFactors.mpr ⟨v.resPrime.property, hbad, hM_ne⟩, mem_pPlaces.mpr rfl⟩

/-- Explicit upper bounds on `BadSum` and `LBadSum` in terms of `log 30`, `log a`, `log |Δ|`. -/
lemma BadSum_and_LBadSum_le {C a j : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) :
    BadSum C a j ≤ 16 * Real.log 30 + 18 * Real.log (a : ℝ) + 18 * Real.log ((deltaZ C a j).natAbs : ℝ) ∧
    LBadSum C a j ≤ 4 * Real.log 30 + 6 * Real.log (a : ℝ) + 5 * Real.log ((deltaZ C a j).natAbs : ℝ) := by
  have hD_ne : (deltaZ C a j).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (deltaZ_ne_zero hC ha j)
  have hM_ne : 30 * a * (deltaZ C a j).natAbs ≠ 0 := by positivity
  set P := (30 * a * (deltaZ C a j).natAbs).primeFactors
  have hsum_log : ∑ q ∈ P, Real.log (q : ℝ) ≤
      Real.log 30 + Real.log (a : ℝ) + Real.log ((deltaZ C a j).natAbs : ℝ) := by
    have hle : ∑ q ∈ P, Real.log (q : ℝ) ≤
        ∑ q ∈ P, (padicValNat q (30 * a * (deltaZ C a j).natAbs) : ℝ) * Real.log (q : ℝ) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
      have h1 : (1 : ℝ) ≤ (padicValNat q (30 * a * (deltaZ C a j).natAbs) : ℝ) := by
        exact_mod_cast one_le_padicValNat_of_dvd hM_ne (Nat.dvd_of_mem_primeFactors hq)
      have hlog : 0 ≤ Real.log (q : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le)
      nlinarith
    rw [← log_nat_eq_sum_primeFactors hM_ne] at hle
    have hsplit : Real.log ((30 * a * (deltaZ C a j).natAbs : ℕ) : ℝ) =
        Real.log 30 + Real.log (a : ℝ) + Real.log ((deltaZ C a j).natAbs : ℝ) := by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hsum_a : ∑ q ∈ P, (padicValNat q a : ℝ) * Real.log (q : ℝ) = Real.log (a : ℝ) := by
    rw [log_nat_eq_sum_primeFactors (by omega)]
    refine (Finset.sum_subset (fun q hq => ?_) (fun q hq hnot => ?_)).symm
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) 30) _, hM_ne⟩
    · have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
      have hnd : ¬ q ∣ a := fun hd => hnot (Nat.mem_primeFactors.mpr ⟨Fact.out, hd, by omega⟩)
      rw [padicValNat.eq_zero_of_not_dvd hnd]; simp
  have hsum_D : ∑ q ∈ P, (padicValNat q (deltaZ C a j).natAbs : ℝ) * Real.log (q : ℝ) =
      Real.log ((deltaZ C a j).natAbs : ℝ) := by
    rw [log_nat_eq_sum_primeFactors hD_ne]
    refine (Finset.sum_subset (fun q hq => ?_) (fun q hq hnot => ?_)).symm
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
        dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) _, hM_ne⟩
    · have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
      have hnd : ¬ q ∣ (deltaZ C a j).natAbs :=
        fun hd => hnot (Nat.mem_primeFactors.mpr ⟨Fact.out, hd, hD_ne⟩)
      rw [padicValNat.eq_zero_of_not_dvd hnd]; simp
  constructor
  · have hrew : BadSum C a j =
        16 * (∑ q ∈ P, Real.log (q : ℝ)) +
        2 * (∑ q ∈ P, (padicValNat q a : ℝ) * Real.log (q : ℝ)) +
        2 * (∑ q ∈ P, (padicValNat q (deltaZ C a j).natAbs : ℝ) * Real.log (q : ℝ)) := by
      unfold BadSum lamBad
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hrew, hsum_a, hsum_D]; linarith
  · have hrew : LBadSum C a j =
        4 * (∑ q ∈ P, Real.log (q : ℝ)) +
        2 * (∑ q ∈ P, (padicValNat q a : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ P, (padicValNat q (deltaZ C a j).natAbs : ℝ) * Real.log (q : ℝ)) := by
      unfold LBadSum LBad
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hrew, hsum_a, hsum_D]; linarith

lemma deltaZ_natAbs_le {C a j : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) :
    (deltaZ C a j).natAbs ≤ 9 * C ^ 2 * a ^ 2 := by
  have h1 : (deltaZ C a j).natAbs ≤ 5 * C ^ 2 + 4 * a ^ 2 := by
    unfold deltaZ etaZ
    have hZ : |5 * (C : ℤ) ^ 2 + 4 * (if j % 2 = 0 then (1 : ℤ) else -1) * (a : ℤ) ^ 2| ≤
        5 * (C : ℤ) ^ 2 + 4 * (a : ℤ) ^ 2 := by
      split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg (C : ℤ), sq_nonneg (a : ℤ)]
    have hcast : ((deltaZ C a j).natAbs : ℤ) = |deltaZ C a j| := Int.natCast_natAbs _
    unfold deltaZ etaZ at hcast
    have : ((deltaZ C a j).natAbs : ℤ) ≤ 5 * (C : ℤ) ^ 2 + 4 * (a : ℤ) ^ 2 := by
      unfold deltaZ etaZ; linarith
    exact_mod_cast this
  have hC1 : 1 ≤ C ^ 2 := by nlinarith
  have ha1 : 1 ≤ a ^ 2 := by nlinarith
  nlinarith

/-- **Global Half-Mass Stability for `A245046`** (uniform in `sgn : Bool`), with explicit
positive slope margin `7 / 160` on `j * log φ`. -/
theorem half_mass_stability {C a j k : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (hk : 1 ≤ k) (sgn : Bool)
    (heq : k ^ 2 + C = a * Nat.fib j)
    (hlarge : 2 * R_C C ≤ phiR ^ j)
    (hstab : (1 / 16 : ℝ) * Real.log (a : ℝ) + (1 / 16 : ℝ) * Real.log (R_C C) +
      (3 / 40 : ℝ) * Real.log (4 * R_C C) + (3 / 20 : ℝ) * BadSum C a j + 3 ≤
      (7 / 160 : ℝ) * (j : ℝ) * Real.log phiR)
    (z : Fin 2 → K0 C a j) (hz : z ≠ 0) :
    (∑ᶠ v : FinPlace (K0 C a j),
      if (placeFlag hC ha sgn v).cross z = 0 then v.place.weight * placeWeight hC ha sgn v else 0) +
      nestedBandsD.markMass ≤
      (∑ᶠ v : FinPlace (K0 C a j), v.place.weight * placeWeight hC ha sgn v) / 2 := by
  have hne : 1 - x0 C a j ≠ 0 := one_sub_x0_ne_zero ha hk heq
  have hZ_ge := Z_one_sub_x0_ge hC ha j hne hlarge
  have hZ_diff := Z_one_sub_x0_sub_Z_act_le hC ha hk heq
  -- Step 1: Total flag mass `≥ (3/10) * Z_act`.
  have htot_ge : lamLong * Z_act C a j ≤
      ∑ᶠ v : FinPlace (K0 C a j), v.place.weight * placeWeight hC ha sgn v := by
    unfold Z_act
    rw [mul_finsum]
    refine finsum_le_finsum ((hasFiniteSupport_placeC hC ha hk heq).subset fun v hv => by
        simp only [Function.mem_support, ne_eq] at hv ⊢; intro h0; exact hv (by rw [h0, mul_zero]))
      (hasFiniteSupport_placeWeight hC ha hk sgn heq) fun v => ?_
    have h1 := lamLong_mul_placeC_le_placeWeight hC ha sgn v
    have hwn := v.place.weight_pos.le
    nlinarith
  -- Step 2: Aligned weight `≤ (3/8) * (hHex markP + 1)`.
  have haligned_le :
      (∑ᶠ v : FinPlace (K0 C a j),
        if (placeFlag hC ha sgn v).cross z = 0 then v.place.weight * placeWeight hC ha sgn v else 0) ≤
      ((j : ℝ) / 32) * Real.log phiR + (1 / 16 : ℝ) * Real.log (a : ℝ) +
        (1 / 16 : ℝ) * Real.log (R_C C) + 3 / 4 := by
    by_cases hex : ∃ m : Fin 6, (flagSix m).cross z = 0
    · obtain ⟨m₀, hm₀⟩ := hex
      have hz_prop : ∃ lam : K0 C a j, lam ≠ 0 ∧ z = lam • (flagSix m₀).alphaK (K0 C a j) := by
        refine ⟨(flagSix m₀).pivot z, ?_, ?_⟩
        · intro hp0; apply hz; funext i
          rw [(flagSix m₀).coords z i, hp0, hm₀, zero_mul, zero_mul, add_zero]; rfl
        · funext i; rw [(flagSix m₀).coords z i, hm₀, zero_mul, add_zero]; rfl
      obtain ⟨lam, hlam_ne, hzeq⟩ := hz_prop
      have hcross_ne : (flagSix m₀).cross (markP C a j sgn) ≠ 0 :=
        flagSix_cross_markP_ne_zero hC ha sgn hne m₀
      have hdet_ne : markP C a j sgn 0 * (flagSix m₀).alphaK (K0 C a j) 1 -
          markP C a j sgn 1 * (flagSix m₀).alphaK (K0 C a j) 0 ≠ 0 := by
        have hrew : markP C a j sgn 0 * (flagSix m₀).alphaK (K0 C a j) 1 -
            markP C a j sgn 1 * (flagSix m₀).alphaK (K0 C a j) 0 =
            -((flagSix m₀).cross (markP C a j sgn)) := by
          unfold UnimodFlag.alphaK UnimodFlag.cross; ring
        rw [hrew, neg_ne_zero]; exact hcross_ne
      have hterm_le : ∀ v : FinPlace (K0 C a j),
          (if (placeFlag hC ha sgn v).cross z = 0 then v.place.weight * placeWeight hC ha sgn v else 0) ≤
          lamShort * (v.place.weight * localContact v (markP C a j sgn) ((flagSix m₀).alphaK (K0 C a j))) := by
        intro v
        have hlc_nn := localContact_nonneg v hdet_ne
        have hls_nn : 0 ≤ lamShort := by unfold lamShort; norm_num
        by_cases hcz : (placeFlag hC ha sgn v).cross z = 0
        · rw [ite_eq_left hcz]
          by_cases hact : isActivePlace C a j v
          · have hfl : placeFlag hC ha sgn v = flagSix (placeMuIdx hC ha sgn hact) := by
              unfold placeFlag; rw [dite_eq_left hact]
            have hcross_eq0 : (flagSix (placeMuIdx hC ha sgn hact)).cross
                ((flagSix m₀).alphaK (K0 C a j)) = 0 := by
              rw [hfl, hzeq] at hcz
              have hsmul : (flagSix (placeMuIdx hC ha sgn hact)).cross
                  (lam • (flagSix m₀).alphaK (K0 C a j)) =
                  lam * (flagSix (placeMuIdx hC ha sgn hact)).cross ((flagSix m₀).alphaK (K0 C a j)) := by
                unfold UnimodFlag.cross; simp; ring
              rw [hsmul] at hcz
              exact (mul_eq_zero.mp hcz).resolve_left hlam_ne
            have hidx_eq : placeMuIdx hC ha sgn hact = m₀ := by
              by_contra hne'
              have hint_det : ((flagSix (placeMuIdx hC ha sgn hact)).α 0 * (flagSix m₀).α 1 -
                  (flagSix (placeMuIdx hC ha sgn hact)).α 1 * (flagSix m₀).α 0 : ℤ) ≠ 0 := by
                generalize placeMuIdx hC ha sgn hact = idx at hne' ⊢
                fin_cases idx <;> fin_cases m₀ <;> first | exact absurd rfl hne' | decide
              have hcast0 : (((flagSix (placeMuIdx hC ha sgn hact)).α 0 * (flagSix m₀).α 1 -
                  (flagSix (placeMuIdx hC ha sgn hact)).α 1 * (flagSix m₀).α 0 : ℤ) : K0 C a j) = 0 := by
                simpa [UnimodFlag.cross, UnimodFlag.alphaK] using hcross_eq0
              exact hint_det (Int.cast_eq_zero.mp hcast0)
            have hpc_le_lc : placeC C a j v ≤ localContact v (markP C a j sgn) ((flagSix m₀).alphaK (K0 C a j)) := by
              obtain ⟨hpiv_ne, hsl_le, hcont⟩ := placeSlope_integral_and_contact hC ha sgn v
              rw [hfl, hidx_eq] at hpiv_ne hsl_le hcont
              have hlc_u := localContact_unimodFlag v (flagSix m₀) hpiv_ne hcross_ne hsl_le
              rw [hlc_u]
              rcases hcont with hsl0 | hge
              · exfalso; rw [UnimodFlag.slope] at hsl0
                exact hcross_ne ((div_eq_zero_iff.mp hsl0).resolve_right hpiv_ne)
              · exact hge
            have hw_le := placeWeight_le_lamShort_mul_placeC hC ha sgn v
            have hwn := v.place.weight_pos.le
            calc v.place.weight * placeWeight hC ha sgn v
                ≤ v.place.weight * (lamShort * placeC C a j v) :=
                  mul_le_mul_of_nonneg_left hw_le hwn
              _ = lamShort * (v.place.weight * placeC C a j v) := by ring
              _ ≤ lamShort * (v.place.weight * localContact v (markP C a j sgn) ((flagSix m₀).alphaK (K0 C a j))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpc_le_lc hwn) hls_nn
          · have hw0 : placeWeight hC ha sgn v = 0 := by unfold placeWeight; rw [dite_eq_right hact]
            rw [hw0, mul_zero]; exact mul_nonneg hls_nn (mul_nonneg v.place.weight_pos.le hlc_nn)
        · rw [ite_eq_right hcz]; exact mul_nonneg hls_nn (mul_nonneg v.place.weight_pos.le hlc_nn)
      have hsupp_lhs : Function.HasFiniteSupport (fun v : FinPlace (K0 C a j) =>
          if (placeFlag hC ha sgn v).cross z = 0 then v.place.weight * placeWeight hC ha sgn v else 0) :=
        (hasFiniteSupport_placeWeight hC ha hk sgn heq).subset fun v hv => by
          simp only [Function.mem_support, ne_eq] at hv ⊢; intro h0; apply hv; split_ifs <;> simp [h0]
      have hsupp_rhs : Function.HasFiniteSupport (fun v : FinPlace (K0 C a j) =>
          v.place.weight * localContact v (markP C a j sgn) ((flagSix m₀).alphaK (K0 C a j))) := by
        have hX := hasFiniteSupport_fin_log_max (markP_ne_zero C a j sgn)
        have hA_ne : (flagSix m₀).alphaK (K0 C a j) ≠ 0 := fun h => hdet_ne (by simp [h])
        have hA := hasFiniteSupport_fin_log_max hA_ne
        have hDsupp : Function.HasFiniteSupport (fun v : FinPlace (K0 C a j) =>
            v.place.weight * Real.log (v.abv (markP C a j sgn 0 * (flagSix m₀).alphaK (K0 C a j) 1 -
              markP C a j sgn 1 * (flagSix m₀).alphaK (K0 C a j) 0))) := by
          refine ((Place.hasFiniteMulSupport hdet_ne).preimage Place.fin_injective.injOn).subset fun v hv => ?_
          simp only [Function.mem_support, ne_eq] at hv
          intro h1; change v.abv _ = 1 at h1; exact hv (by rw [h1, Real.log_one, mul_zero])
        refine ((hX.union hA).union hDsupp).subset fun v hv => ?_
        simp only [Function.mem_support, ne_eq] at hv
        by_contra hnot
        simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not] at hnot
        exact hv (by unfold localContact; linarith [hnot.1.1, hnot.1.2, hnot.2])
      have hsum_le :
          (∑ᶠ v : FinPlace (K0 C a j),
            if (placeFlag hC ha sgn v).cross z = 0 then v.place.weight * placeWeight hC ha sgn v else 0) ≤
          lamShort * (hHex (markP C a j sgn) + hHex ((flagSix m₀).alphaK (K0 C a j))) := by
        have h1 := finsum_le_finsum hsupp_lhs (hsupp_rhs.subset fun v hv => by
            simp only [Function.mem_support, ne_eq] at hv ⊢; intro h0; exact hv (by rw [h0, mul_zero])) hterm_le
        rw [← mul_finsum] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (sum_localContact_le_hHex_add hdet_ne)
          (by unfold lamShort; norm_num))
      have hmark := hHex_markP_le hC ha j sgn
      have hflag := hHex_flagSix_lt_one (K0 C a j) m₀
      unfold lamShort at hsum_le
      linarith
    · have hall0 : ∀ v : FinPlace (K0 C a j),
          (if (placeFlag hC ha sgn v).cross z = 0 then v.place.weight * placeWeight hC ha sgn v else 0) = 0 := by
        intro v
        by_cases hact : isActivePlace C a j v
        · have hne' : (placeFlag hC ha sgn v).cross z ≠ 0 := by
            unfold placeFlag; rw [dite_eq_left hact]
            exact fun h0 => hex ⟨placeMuIdx hC ha sgn hact, h0⟩
          rw [ite_eq_right hne']
        · have hw0 : placeWeight hC ha sgn v = 0 := by unfold placeWeight; rw [dite_eq_right hact]
          split_ifs <;> simp [hw0]
      simp only [hall0, finsum_zero]
      have ha_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha)
      have hR_nn : 0 ≤ Real.log (R_C C) := Real.log_nonneg (one_lt_R_C hC).le
      have hphi_nn : 0 ≤ Real.log phiR := Real.log_nonneg one_lt_phiR.le
      positivity
  rw [markMass_nestedBandsD]
  unfold lamLong at htot_ge
  linarith

end TwoBand.A245046
