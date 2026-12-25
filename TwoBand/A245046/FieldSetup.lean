import TwoBand.Core.TwoBandSpec
import TwoBand.Height.LocalLayers
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A245046 · Galois Number Field Setup and Rational Galois Group

For any integers `C ≥ 1`, `a ≥ 1`, `j ≥ 1`, let `η = (-1)^j ∈ {+1, -1}` and
`Δ = 5 C² + 4 η a² ∈ ℤ \ {0}`.
This file constructs the Galois base field
  `K0 C a j = ℚ(i, ζ₃, √5, √Δ, β, u) ⊆ ℂ`
where `β = φ^{1/3}` (`φ = (1 + √5)/2`), `r = (√5 C + √Δ) / (2a)`, `x = φ^j / r`, and `u^6 = x`,
and proves:
1. Exact algebraic identities (`r * s = -η`, `r + s = √5 C / a`, `a (φ^j - r)(φ^j - s) = √5 φ^j k²`
   whenever `k² + C = a * Nat.fib j`), and explicit degree-24 rational splitting polynomial `P_u ∈ ℚ[X]`.
2. `FiniteDimensional ℚ (K0 C a j)`, `NumberField (K0 C a j)`, `IsSplittingField`, `IsGalois`.
3. Complex conjugation `conjAut : K0 C a j ≃ₐ[ℚ] K0 C a j` (using `conj(u) = u` when `Δ > 0`,
   and `conj(u) = β^j u⁻¹` when `Δ < 0`).
4. Abstract group-theoretic rationality theorem `isRationalGroup_of_central_inv_three` plus
   the 5-adic non-degeneracy lemma (`Δ ∉ {±3 m², ±15 m²}` for ALL `C, a ≥ 1`), proving
   `TwoBand.Volume.IsRationalGroup (K0 C a j ≃ₐ[ℚ] K0 C a j)` whenever
   `j % 2 = 0 ∨ ∀ m : ℕ, 5 * C ^ 2 ≠ 4 * a ^ 2 + 5 * m ^ 2`, and packaging
   `rationalBaseField : TwoBand.Core.RationalBaseField`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.A245046

open scoped BigOperators Classical Polynomial Real
open NumberField OAI.NumberTheory.Transcendence.Arith TwoBand.Core TwoBand.Volume

/-! ## Section 1 · Discriminant `Δ = 5 C² + 4 η a²` and 5-adic Non-Degeneracy -/

/-- Parity sign `η(j) = (-1)^j ∈ ℤ`. -/
def etaZ (j : ℕ) : ℤ := if j % 2 = 0 then 1 else -1

lemma etaZ_sq (j : ℕ) : etaZ j ^ 2 = 1 := by
  unfold etaZ; split_ifs <;> norm_num

lemma etaZ_eq_neg_one_pow (j : ℕ) : etaZ j = (-1 : ℤ) ^ j := by
  unfold etaZ
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · simp [pow_mul]
  · simp [pow_add, pow_mul]

/-- Discriminant `Δ(C, a, j) = 5 C² + 4 η(j) a² ∈ ℤ`. -/
def deltaZ (C a j : ℕ) : ℤ := 5 * (C : ℤ) ^ 2 + 4 * etaZ j * (a : ℤ) ^ 2

lemma deltaZ_pos_of_even {C a j : ℕ} (hC : 1 ≤ C) (hj : j % 2 = 0) : 0 < deltaZ C a j := by
  unfold deltaZ etaZ
  rw [ite_eq_left hj]
  have hC1 : (1 : ℤ) ≤ C := by exact_mod_cast hC
  nlinarith [sq_nonneg (a : ℤ)]

private lemma dvd_five_of_sq_mod5_zero {z : ℤ} (h : z ^ 2 % 5 = 0) : (5 : ℤ) ∣ z := by
  have hz : z % 5 = 0 ∨ z % 5 = 1 ∨ z % 5 = 2 ∨ z % 5 = 3 ∨ z % 5 = 4 := by omega
  rcases hz with hr | hr | hr | hr | hr
  · exact Int.dvd_of_emod_eq_zero hr
  · exfalso; rw [sq, Int.mul_emod, hr] at h; norm_num at h
  · exfalso; rw [sq, Int.mul_emod, hr] at h; norm_num at h
  · exfalso; rw [sq, Int.mul_emod, hr] at h; norm_num at h
  · exfalso; rw [sq, Int.mul_emod, hr] at h; norm_num at h

private lemma sq_mod5_cases (z : ℤ) : z ^ 2 % 5 = 0 ∨ z ^ 2 % 5 = 1 ∨ z ^ 2 % 5 = 4 := by
  have hz : z % 5 = 0 ∨ z % 5 = 1 ∨ z % 5 = 2 ∨ z % 5 = 3 ∨ z % 5 = 4 := by omega
  rcases hz with hr | hr | hr | hr | hr
  · left; rw [sq, Int.mul_emod, hr]; norm_num
  · right; left; rw [sq, Int.mul_emod, hr]; norm_num
  · right; right; rw [sq, Int.mul_emod, hr]; norm_num
  · right; right; rw [sq, Int.mul_emod, hr]; norm_num
  · right; left; rw [sq, Int.mul_emod, hr]; norm_num

private lemma mod5_mul_sq (k z : ℤ) : (k * z ^ 2) % 5 = (k * (z ^ 2 % 5)) % 5 := by
  rw [Int.mul_emod, Int.mul_emod k (z ^ 2 % 5), Int.emod_emod]

/-- For any `C ≥ 1` and `a ≥ 1`, `5 * C² + 4 * η * a² ≠ 0` (via 5-adic descent). -/
lemma deltaZ_ne_zero {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ) : deltaZ C a j ≠ 0 := by
  intro h0
  have h5eq : 5 * (C : ℤ) ^ 2 = -(4 * etaZ j * (a : ℤ) ^ 2) := by
    unfold deltaZ at h0; linarith
  have hnat : 5 * C ^ 2 = 4 * a ^ 2 := by
    have habs := congrArg Int.natAbs h5eq
    have h1 : (5 * (C : ℤ) ^ 2).natAbs = 5 * C ^ 2 := by
      have : (0 : ℤ) ≤ 5 * (C : ℤ) ^ 2 := by positivity
      exact_mod_cast Int.natAbs_of_nonneg this
    have h2 : (-(4 * etaZ j * (a : ℤ) ^ 2)).natAbs = 4 * a ^ 2 := by
      rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul]
      have heta : (etaZ j).natAbs = 1 := by unfold etaZ; split_ifs <;> decide
      rw [heta, mul_one]
      have ha2 : ((a : ℤ) ^ 2).natAbs = a ^ 2 := by
        exact_mod_cast Int.natAbs_of_nonneg (sq_nonneg (a : ℤ))
      rw [ha2]; rfl
    rw [h1, h2] at habs
    exact habs
  suffices h : ∀ (N : ℕ) (C₀ a₀ : ℕ), C₀ ≤ N → 1 ≤ C₀ → 1 ≤ a₀ → 5 * C₀ ^ 2 ≠ 4 * a₀ ^ 2 from
    h C C a le_rfl hC ha hnat
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro C₀ a₀ hN hC₀ ha₀ hrel
    have hrelZ : 5 * (C₀ : ℤ) ^ 2 = 4 * (a₀ : ℤ) ^ 2 := by exact_mod_cast hrel
    have ha5_mod : (4 * (a₀ : ℤ) ^ 2) % 5 = 0 := by omega
    have ha5_sq : (a₀ : ℤ) ^ 2 % 5 = 0 := by
      rcases sq_mod5_cases (a₀ : ℤ) with h1 | h1 | h1
      · exact h1
      all_goals
        exfalso
        rw [mod5_mul_sq, h1] at ha5_mod
        norm_num at ha5_mod
    obtain ⟨a₁, ha₁⟩ := dvd_five_of_sq_mod5_zero ha5_sq
    have hC5_sq : (C₀ : ℤ) ^ 2 % 5 = 0 := by
      have h25 : (C₀ : ℤ) ^ 2 = 5 * (4 * a₁ ^ 2) := by rw [ha₁] at hrelZ; linarith
      omega
    obtain ⟨C₁, hC₁⟩ := dvd_five_of_sq_mod5_zero hC5_sq
    have hC₁_pos : 0 < C₁ := by omega
    have ha₁_pos : 0 < a₁ := by omega
    have hrel' : 5 * C₁.toNat ^ 2 = 4 * a₁.toNat ^ 2 := by
      have : 5 * (C₁.toNat : ℤ) ^ 2 = 4 * (a₁.toNat : ℤ) ^ 2 := by
        rw [Int.toNat_of_nonneg hC₁_pos.le, Int.toNat_of_nonneg ha₁_pos.le]
        rw [hC₁, ha₁] at hrelZ; linarith
      exact_mod_cast this
    exact ih C₁.toNat (by omega) C₁.toNat a₁.toNat le_rfl (by omega) (by omega) hrel'

/-- Key 5-adic non-degeneracy: `5 C² + 4 η a²` can NEVER equal `±3 q²` or `±15 q²`
for any `C, a ≥ 1` and any rational `q : ℚ`. -/
lemma deltaZ_ne_three_or_fifteen_rat_sq {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ)
    (d : ℤ) (hd : d = 3 ∨ d = -3 ∨ d = 15 ∨ d = -15) (q : ℚ) :
    (deltaZ C a j : ℚ) ≠ (d : ℚ) * q ^ 2 := by
  intro hq
  -- Clear denominators: write `q = q.num / q.den`, get `5 (C*den)² + 4 η (a*den)² = d * num²`.
  have hden_pos : 0 < q.den := q.pos
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  rw [hq_eq, div_pow] at hq
  have hden2_ne : ((q.den : ℚ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hden_pos.ne')
  have hclear : (deltaZ C a j : ℚ) * (q.den : ℚ) ^ 2 = (d : ℚ) * (q.num : ℚ) ^ 2 := by
    field_simp [hden2_ne] at hq; linarith
  have hint : 5 * ((C * q.den : ℕ) : ℤ) ^ 2 + 4 * etaZ j * ((a * q.den : ℕ) : ℤ) ^ 2 =
      d * q.num ^ 2 := by
    have h1 : (deltaZ C a j : ℤ) * (q.den : ℤ) ^ 2 = d * q.num ^ 2 := by exact_mod_cast hclear
    unfold deltaZ at h1
    push_cast
    linarith
  have hC' : 1 ≤ C * q.den := Nat.mul_pos hC hden_pos
  have ha' : 1 ≤ a * q.den := Nat.mul_pos ha hden_pos
  -- Now prove by strong induction on `C₀ + a₀` that `5 C₀² + 4 η a₀² ≠ d m²` for all `C₀, a₀ ≥ 1`.
  suffices h : ∀ (N : ℕ) (C₀ a₀ : ℕ) (m : ℤ), C₀ + a₀ ≤ N → 1 ≤ C₀ → 1 ≤ a₀ →
      5 * (C₀ : ℤ) ^ 2 + 4 * etaZ j * (a₀ : ℤ) ^ 2 ≠ d * m ^ 2 from
    h (C * q.den + a * q.den) (C * q.den) (a * q.den) q.num le_rfl hC' ha' hint
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro C₀ a₀ m hN hC₀ ha₀ hrel
    rcases hd with rfl | rfl | rfl | rfl
    · -- d = 3: 4 η a₀² ≡ 3 m² (mod 5) => 5 ∣ a₀, 5 ∣ m, 5 ∣ C₀
      have hmod : (4 * etaZ j * (a₀ : ℤ) ^ 2) % 5 = (3 * m ^ 2) % 5 := by omega
      have h5am : (a₀ : ℤ) ^ 2 % 5 = 0 ∧ m ^ 2 % 5 = 0 := by
        rcases sq_mod5_cases (a₀ : ℤ) with h1 | h1 | h1 <;>
        rcases sq_mod5_cases m with h2 | h2 | h2
        · exact ⟨h1, h2⟩
        all_goals
          exfalso
          rw [mod5_mul_sq (4 * etaZ j), mod5_mul_sq 3, h1, h2] at hmod
          unfold etaZ at hmod; split_ifs at hmod <;> norm_num at hmod
      obtain ⟨a₁, ha₁⟩ := dvd_five_of_sq_mod5_zero h5am.1
      obtain ⟨m₁, hm₁⟩ := dvd_five_of_sq_mod5_zero h5am.2
      have h5C : (C₀ : ℤ) ^ 2 % 5 = 0 := by
        have h25 : 5 * (C₀ : ℤ) ^ 2 = 25 * (3 * m₁ ^ 2 - 4 * etaZ j * a₁ ^ 2) := by
          rw [ha₁, hm₁] at hrel; linarith
        omega
      obtain ⟨C₁, hC₁⟩ := dvd_five_of_sq_mod5_zero h5C
      have hC₁_pos : 0 < C₁ := by omega
      have ha₁_pos : 0 < a₁ := by omega
      have hrel' : 5 * (C₁.toNat : ℤ) ^ 2 + 4 * etaZ j * (a₁.toNat : ℤ) ^ 2 = 3 * m₁ ^ 2 := by
        rw [Int.toNat_of_nonneg hC₁_pos.le, Int.toNat_of_nonneg ha₁_pos.le]
        rw [hC₁, ha₁, hm₁] at hrel; linarith
      exact ih (C₁.toNat + a₁.toNat) (by omega) C₁.toNat a₁.toNat m₁ le_rfl (by omega) (by omega) hrel'
    · -- d = -3
      have hmod : (4 * etaZ j * (a₀ : ℤ) ^ 2) % 5 = (-3 * m ^ 2) % 5 := by omega
      have h5am : (a₀ : ℤ) ^ 2 % 5 = 0 ∧ m ^ 2 % 5 = 0 := by
        rcases sq_mod5_cases (a₀ : ℤ) with h1 | h1 | h1 <;>
        rcases sq_mod5_cases m with h2 | h2 | h2
        · exact ⟨h1, h2⟩
        all_goals
          exfalso
          rw [mod5_mul_sq (4 * etaZ j), mod5_mul_sq (-3), h1, h2] at hmod
          unfold etaZ at hmod; split_ifs at hmod <;> norm_num at hmod
      obtain ⟨a₁, ha₁⟩ := dvd_five_of_sq_mod5_zero h5am.1
      obtain ⟨m₁, hm₁⟩ := dvd_five_of_sq_mod5_zero h5am.2
      have h5C : (C₀ : ℤ) ^ 2 % 5 = 0 := by
        have h25 : 5 * (C₀ : ℤ) ^ 2 = 25 * (-3 * m₁ ^ 2 - 4 * etaZ j * a₁ ^ 2) := by
          rw [ha₁, hm₁] at hrel; linarith
        omega
      obtain ⟨C₁, hC₁⟩ := dvd_five_of_sq_mod5_zero h5C
      have hC₁_pos : 0 < C₁ := by omega
      have ha₁_pos : 0 < a₁ := by omega
      have hrel' : 5 * (C₁.toNat : ℤ) ^ 2 + 4 * etaZ j * (a₁.toNat : ℤ) ^ 2 = -3 * m₁ ^ 2 := by
        rw [Int.toNat_of_nonneg hC₁_pos.le, Int.toNat_of_nonneg ha₁_pos.le]
        rw [hC₁, ha₁, hm₁] at hrel; linarith
      exact ih (C₁.toNat + a₁.toNat) (by omega) C₁.toNat a₁.toNat m₁ le_rfl (by omega) (by omega) hrel'
    · -- d = 15: first 5 ∣ a₀, then C₀² ≡ 3 m² (mod 5) => 5 ∣ C₀, 5 ∣ m
      have ha5_mod : (4 * etaZ j * (a₀ : ℤ) ^ 2) % 5 = 0 := by omega
      have ha5_sq : (a₀ : ℤ) ^ 2 % 5 = 0 := by
        rcases sq_mod5_cases (a₀ : ℤ) with h1 | h1 | h1
        · exact h1
        all_goals
          exfalso
          rw [mod5_mul_sq (4 * etaZ j), h1] at ha5_mod
          unfold etaZ at ha5_mod; split_ifs at ha5_mod <;> norm_num at ha5_mod
      obtain ⟨a₁, ha₁⟩ := dvd_five_of_sq_mod5_zero ha5_sq
      have hdiv5 : (C₀ : ℤ) ^ 2 + 20 * etaZ j * a₁ ^ 2 = 3 * m ^ 2 := by
        rw [ha₁] at hrel; linarith
      have hmod : (C₀ : ℤ) ^ 2 % 5 = (3 * m ^ 2) % 5 := by
        have : 3 * m ^ 2 = (C₀ : ℤ) ^ 2 + 5 * (4 * etaZ j * a₁ ^ 2) := by linarith
        omega
      have h5Cm : (C₀ : ℤ) ^ 2 % 5 = 0 ∧ m ^ 2 % 5 = 0 := by
        rcases sq_mod5_cases (C₀ : ℤ) with h1 | h1 | h1 <;>
        rcases sq_mod5_cases m with h2 | h2 | h2
        · exact ⟨h1, h2⟩
        all_goals
          exfalso
          rw [mod5_mul_sq 3, h1, h2] at hmod; norm_num at hmod
      obtain ⟨C₁, hC₁⟩ := dvd_five_of_sq_mod5_zero h5Cm.1
      obtain ⟨m₁, hm₁⟩ := dvd_five_of_sq_mod5_zero h5Cm.2
      have hC₁_pos : 0 < C₁ := by omega
      have ha₁_pos : 0 < a₁ := by omega
      have hrel' : 5 * (C₁.toNat : ℤ) ^ 2 + 4 * etaZ j * (a₁.toNat : ℤ) ^ 2 = 15 * m₁ ^ 2 := by
        rw [Int.toNat_of_nonneg hC₁_pos.le, Int.toNat_of_nonneg ha₁_pos.le]
        rw [hC₁, hm₁] at hdiv5; linarith
      exact ih (C₁.toNat + a₁.toNat) (by omega) C₁.toNat a₁.toNat m₁ le_rfl (by omega) (by omega) hrel'
    · -- d = -15: first 5 ∣ a₀, then C₀² ≡ -3 m² (mod 5) => 5 ∣ C₀, 5 ∣ m
      have ha5_mod : (4 * etaZ j * (a₀ : ℤ) ^ 2) % 5 = 0 := by omega
      have ha5_sq : (a₀ : ℤ) ^ 2 % 5 = 0 := by
        rcases sq_mod5_cases (a₀ : ℤ) with h1 | h1 | h1
        · exact h1
        all_goals
          exfalso
          rw [mod5_mul_sq (4 * etaZ j), h1] at ha5_mod
          unfold etaZ at ha5_mod; split_ifs at ha5_mod <;> norm_num at ha5_mod
      obtain ⟨a₁, ha₁⟩ := dvd_five_of_sq_mod5_zero ha5_sq
      have hdiv5 : (C₀ : ℤ) ^ 2 + 20 * etaZ j * a₁ ^ 2 = -3 * m ^ 2 := by
        rw [ha₁] at hrel; linarith
      have hmod : (C₀ : ℤ) ^ 2 % 5 = (-3 * m ^ 2) % 5 := by
        have : -3 * m ^ 2 = (C₀ : ℤ) ^ 2 + 5 * (4 * etaZ j * a₁ ^ 2) := by linarith
        omega
      have h5Cm : (C₀ : ℤ) ^ 2 % 5 = 0 ∧ m ^ 2 % 5 = 0 := by
        rcases sq_mod5_cases (C₀ : ℤ) with h1 | h1 | h1 <;>
        rcases sq_mod5_cases m with h2 | h2 | h2
        · exact ⟨h1, h2⟩
        all_goals
          exfalso
          rw [mod5_mul_sq (-3), h1, h2] at hmod; norm_num at hmod
      obtain ⟨C₁, hC₁⟩ := dvd_five_of_sq_mod5_zero h5Cm.1
      obtain ⟨m₁, hm₁⟩ := dvd_five_of_sq_mod5_zero h5Cm.2
      have hC₁_pos : 0 < C₁ := by omega
      have ha₁_pos : 0 < a₁ := by omega
      have hrel' : 5 * (C₁.toNat : ℤ) ^ 2 + 4 * etaZ j * (a₁.toNat : ℤ) ^ 2 = -15 * m₁ ^ 2 := by
        rw [Int.toNat_of_nonneg hC₁_pos.le, Int.toNat_of_nonneg ha₁_pos.le]
        rw [hC₁, hm₁] at hdiv5; linarith
      exact ih (C₁.toNat + a₁.toNat) (by omega) C₁.toNat a₁.toNat m₁ le_rfl (by omega) (by omega) hrel'

/-- When `5 * C² ≠ 4 * a² + 5 * m²` for all `m : ℕ` and `j % 2 = 1`, `Δ` cannot be `5 * q²`
for any `q : ℚ`. -/
lemma deltaZ_ne_five_rat_sq {C a j : ℕ} (hj : j % 2 = 1)
    (hno : ∀ m : ℕ, 5 * C ^ 2 ≠ 4 * a ^ 2 + 5 * m ^ 2) (q : ℚ) :
    (deltaZ C a j : ℚ) ≠ 5 * q ^ 2 := by
  intro hq
  have hden_pos : 0 < q.den := q.pos
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  rw [hq_eq, div_pow] at hq
  have hden2_ne : ((q.den : ℚ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hden_pos.ne')
  have hclear : (deltaZ C a j : ℚ) * (q.den : ℚ) ^ 2 = 5 * (q.num : ℚ) ^ 2 := by
    field_simp [hden2_ne] at hq; linarith
  have hint : (5 * (C : ℤ) ^ 2 - 4 * (a : ℤ) ^ 2) * (q.den : ℤ) ^ 2 = 5 * q.num ^ 2 := by
    have h1 : (deltaZ C a j : ℤ) * (q.den : ℤ) ^ 2 = 5 * q.num ^ 2 := by exact_mod_cast hclear
    unfold deltaZ etaZ at h1
    rw [ite_eq_right (by omega)] at h1
    linarith
  -- Since `gcd(q.num, q.den) = 1` and `q.den^2 ∣ 5 * q.num^2`, `q.den^2 ∣ 5`, hence `q.den = 1`!
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hcop_sq : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := (hcop.symm.pow 2 2)
  have hdvd : q.den ^ 2 ∣ 5 * q.num.natAbs ^ 2 := by
    have habs := congrArg Int.natAbs hint
    have hR : (5 * q.num ^ 2).natAbs = 5 * q.num.natAbs ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, hR] at habs
    exact ⟨(5 * (C : ℤ) ^ 2 - 4 * (a : ℤ) ^ 2).natAbs, habs.symm.trans (mul_comm _ _)⟩
  have hdvd5 : q.den ^ 2 ∣ 5 := hcop_sq.dvd_of_dvd_mul_right hdvd
  have hden_le : q.den ^ 2 ≤ 5 := Nat.le_of_dvd (by decide) hdvd5
  have hden1 : q.den = 1 := by
    have hle2 : q.den ≤ 2 := by nlinarith
    have h12 : q.den = 1 ∨ q.den = 2 := by omega
    rcases h12 with h1 | h2
    · exact h1
    · rw [h2] at hdvd5; norm_num at hdvd5
  rw [hden1] at hint
  have hnat : 5 * C ^ 2 = 4 * a ^ 2 + 5 * q.num.natAbs ^ 2 := by
    have hsq : q.num ^ 2 = (q.num.natAbs : ℤ) ^ 2 := (Int.natAbs_sq q.num).symm
    rw [hsq] at hint
    have hZ : 5 * (C : ℤ) ^ 2 = 4 * (a : ℤ) ^ 2 + 5 * (q.num.natAbs : ℤ) ^ 2 := by
      simp only [Nat.cast_one, one_pow, mul_one] at hint; linarith
    exact_mod_cast hZ
  exact hno q.num.natAbs hnat

/-! ## Section 2 · Complex Generators and the Field `K0 C a j ⊆ ℂ` -/

/-- Primitive cube root of unity `ζ₃ = (-1 + i√3) / 2 ∈ ℂ`. -/
def zetaC : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

lemma zetaC_sq_add : zetaC ^ 2 + zetaC + 1 = 0 := by
  apply Complex.ext <;> simp [zetaC, sq, Complex.mul_re, Complex.mul_im]
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · ring

lemma zetaC_cube : zetaC ^ 3 = 1 := by
  linear_combination (zetaC - 1) * zetaC_sq_add

lemma zetaC_ne_one : zetaC ≠ 1 := by
  intro h; have hre := congrArg Complex.re h; simp [zetaC] at hre; norm_num at hre

lemma star_zetaC : starRingEnd ℂ zetaC = zetaC ^ 2 := by
  apply Complex.ext <;> simp [zetaC, sq, Complex.mul_re, Complex.mul_im]
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · ring

/-- Positive real `√5 ∈ ℂ`, golden ratio `φ = (1 + √5) / 2`, and real cube root `β = φ^{1/3}`. -/
def sqrt5C : ℂ := ((Real.sqrt 5 : ℝ) : ℂ)
def phiR : ℝ := (1 + Real.sqrt 5) / 2
def phiC : ℂ := (phiR : ℂ)
def betaR : ℝ := phiR ^ (1 / 3 : ℝ)
def betaC : ℂ := (betaR : ℂ)

lemma sqrt5C_sq : sqrt5C ^ 2 = 5 := by
  unfold sqrt5C; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma star_sqrt5C : starRingEnd ℂ sqrt5C = sqrt5C := Complex.conj_ofReal _

lemma phiR_pos : 0 < phiR := by
  unfold phiR; linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 5 by norm_num)]

lemma one_lt_phiR : 1 < phiR := by
  unfold phiR
  have : (1 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

lemma phiC_eq : phiC = (1 + sqrt5C) / 2 := by
  unfold phiC phiR sqrt5C; push_cast; rfl

lemma phiC_sq : phiC ^ 2 = phiC + 1 := by
  rw [phiC_eq]; linear_combination sqrt5C_sq / 4

lemma betaC_cube : betaC ^ 3 = phiC := by
  unfold betaC betaR phiC
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul phiR_pos.le]
  norm_num

lemma star_betaC : starRingEnd ℂ betaC = betaC := Complex.conj_ofReal _

/-- Binet's formula in `ℂ`: `√5 * F_j = φ^j - (-φ⁻¹)^j = φ^j - η(j) * φ^{-j}`. -/
lemma fib_binet_C (j : ℕ) :
    sqrt5C * (Nat.fib j : ℂ) = phiC ^ j - (etaZ j : ℂ) * phiC⁻¹ ^ j := by
  have hphi_ne : phiC ≠ 0 := by
    unfold phiC; exact Complex.ofReal_ne_zero.mpr phiR_pos.ne'
  have hbar : (-phiC⁻¹) = (1 - sqrt5C) / 2 := by
    have hprod : phiC * ((1 - sqrt5C) / 2) = -1 := by
      rw [phiC_eq]; linear_combination -sqrt5C_sq / 4
    have hinv : phiC⁻¹ = -((1 - sqrt5C) / 2) :=
      inv_eq_of_mul_eq_one_right (by linear_combination -hprod)
    rw [hinv]; ring
  have hpow : (etaZ j : ℂ) * phiC⁻¹ ^ j = (-phiC⁻¹) ^ j := by
    rw [etaZ_eq_neg_one_pow, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_pow, neg_one_mul]
  rw [hpow]
  -- Two-step induction on `j`:
  suffices ∀ n : ℕ, sqrt5C * (Nat.fib n : ℂ) = phiC ^ n - (-phiC⁻¹) ^ n ∧
      sqrt5C * (Nat.fib (n + 1) : ℂ) = phiC ^ (n + 1) - (-phiC⁻¹) ^ (n + 1) from (this j).1
  intro n
  induction n with
  | zero =>
    constructor
    · simp
    · rw [Nat.fib_one, pow_one, pow_one, hbar, phiC_eq]; push_cast; ring
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [Nat.fib_add_two, Nat.cast_add, mul_add, ih.1, ih.2]
    have h1 : phiC ^ (n + 2) = phiC ^ (n + 1) + phiC ^ n := by
      linear_combination phiC ^ n * phiC_sq
    have hbar_sq : (-phiC⁻¹) ^ 2 = (-phiC⁻¹) + 1 := by
      have : phiC⁻¹ ^ 2 = -phiC⁻¹ + 1 := by
        have h := congrArg (· * phiC⁻¹ ^ 2) phiC_sq
        field_simp [hphi_ne] at h ⊢; linear_combination -h
      linear_combination this
    have h2 : (-phiC⁻¹) ^ (n + 2) = (-phiC⁻¹) ^ (n + 1) + (-phiC⁻¹) ^ n := by
      linear_combination (-phiC⁻¹) ^ n * hbar_sq
    linear_combination -h1 + h2

/-- Chosen square root `√Δ ∈ ℂ`: positive real if `Δ ≥ 0`, positive imaginary `i √(-Δ)` if `Δ < 0`. -/
def sqrtDeltaC (C a j : ℕ) : ℂ :=
  if 0 ≤ deltaZ C a j then
    ((Real.sqrt (deltaZ C a j : ℝ) : ℝ) : ℂ)
  else
    Complex.I * ((Real.sqrt (-(deltaZ C a j : ℝ)) : ℝ) : ℂ)

lemma sqrtDeltaC_sq (C a j : ℕ) : sqrtDeltaC C a j ^ 2 = (deltaZ C a j : ℂ) := by
  unfold sqrtDeltaC
  split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt (by exact_mod_cast h), Complex.ofReal_intCast]
  · push Not at h
    have hneg : (0 : ℝ) ≤ -(deltaZ C a j : ℝ) := by
      have : (deltaZ C a j : ℝ) < 0 := by exact_mod_cast h
      linarith
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hneg]
    push_cast; ring

lemma star_sqrtDeltaC (C a j : ℕ) :
    starRingEnd ℂ (sqrtDeltaC C a j) =
      if 0 ≤ deltaZ C a j then sqrtDeltaC C a j else -sqrtDeltaC C a j := by
  unfold sqrtDeltaC
  split_ifs with h
  · exact Complex.conj_ofReal _
  · rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring

/-- Complex root `r = (√5 C + √Δ) / (2 a)` and conjugate root `s = (√5 C - √Δ) / (2 a)`. -/
def rC (C a j : ℕ) : ℂ := (sqrt5C * (C : ℂ) + sqrtDeltaC C a j) / (2 * (a : ℂ))
def sC (C a j : ℕ) : ℂ := (sqrt5C * (C : ℂ) - sqrtDeltaC C a j) / (2 * (a : ℂ))

lemma rC_mul_sC {C a : ℕ} (ha : 1 ≤ a) (j : ℕ) : rC C a j * sC C a j = -(etaZ j : ℂ) := by
  unfold rC sC
  have ha_ne : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h5 := sqrt5C_sq
  have hD := sqrtDeltaC_sq C a j
  have hD_def : (deltaZ C a j : ℂ) = 5 * (C : ℂ) ^ 2 + 4 * (etaZ j : ℂ) * (a : ℂ) ^ 2 := by
    unfold deltaZ; push_cast; ring
  have hnum : (sqrt5C * (C : ℂ) + sqrtDeltaC C a j) * (sqrt5C * (C : ℂ) - sqrtDeltaC C a j) =
      -4 * (etaZ j : ℂ) * (a : ℂ) ^ 2 := by
    linear_combination (C : ℂ) ^ 2 * h5 - hD - hD_def
  rw [div_mul_div_comm, hnum]
  field_simp [ha_ne]; ring

lemma rC_ne_zero {C a : ℕ} (ha : 1 ≤ a) (j : ℕ) : rC C a j ≠ 0 := by
  intro h0
  have h := rC_mul_sC (C := C) ha j
  rw [h0, zero_mul] at h
  have hsq : (-(etaZ j : ℂ)) ^ 2 = 1 := by
    have := congrArg (Int.cast (R := ℂ)) (etaZ_sq j); push_cast at this; linear_combination this
  rw [← h, zero_pow two_ne_zero] at hsq
  exact zero_ne_one hsq

lemma rC_pos_real_of_delta_pos {C a j : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (hpos : 0 < deltaZ C a j) :
    ∃ rR : ℝ, 0 < rR ∧ rC C a j = (rR : ℂ) := by
  refine ⟨(Real.sqrt 5 * (C : ℝ) + Real.sqrt (deltaZ C a j : ℝ)) / (2 * (a : ℝ)), ?_, ?_⟩
  · have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
    have hapos : (0 : ℝ) < a := by exact_mod_cast ha
    have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hD : (0 : ℝ) < Real.sqrt (deltaZ C a j : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
    positivity
  · unfold rC sqrtDeltaC sqrt5C
    rw [ite_eq_left hpos.le]
    push_cast; rfl

lemma norm_rC_eq_one_of_delta_neg {C a j : ℕ} (ha : 1 ≤ a) (hneg : deltaZ C a j < 0) :
    ‖rC C a j‖ = 1 ∧ starRingEnd ℂ (rC C a j) = (rC C a j)⁻¹ := by
  have heta : etaZ j = -1 := by
    unfold etaZ; split_ifs with hj
    · exfalso; unfold deltaZ etaZ at hneg; rw [ite_eq_left hj] at hneg
      nlinarith [sq_nonneg (C : ℤ), sq_nonneg (a : ℤ)]
    · rfl
  have hconj : starRingEnd ℂ (rC C a j) = sC C a j := by
    unfold rC sC
    rw [map_div₀, map_add, map_mul, star_sqrt5C, map_natCast, star_sqrtDeltaC,
      ite_eq_right (not_le.mpr hneg), map_mul, map_ofNat, map_natCast]
    ring
  have hprod : rC C a j * starRingEnd ℂ (rC C a j) = 1 := by
    rw [hconj, rC_mul_sC ha j, heta]; simp
  have hinv : starRingEnd ℂ (rC C a j) = (rC C a j)⁻¹ := (inv_eq_of_mul_eq_one_right hprod).symm
  have hnorm_sq : ‖rC C a j‖ ^ 2 = 1 := by
    have h := congrArg (‖·‖) hprod
    rw [norm_mul, Complex.norm_conj, norm_one, ← sq] at h
    exact h
  have hnorm : ‖rC C a j‖ = 1 := by
    nlinarith [norm_nonneg (rC C a j)]
  exact ⟨hnorm, hinv⟩

/-- Complex ratio `x = φ^j / r`. -/
def xC (C a j : ℕ) : ℂ := phiC ^ j / rC C a j

/-- Chosen complex 6th root `u` of `x = φ^j / r`, satisfying `conj(u) = u` when `Δ > 0`
and `conj(u) = β^j * u⁻¹` when `Δ < 0` (and `0` outside `1 ≤ C ∧ 1 ≤ a`). -/
def uC (C a j : ℕ) : ℂ :=
  if 1 ≤ C ∧ 1 ≤ a then
    if 0 ≤ deltaZ C a j then
      (((phiR ^ j / ((Real.sqrt 5 * (C : ℝ) + Real.sqrt (deltaZ C a j : ℝ)) / (2 * (a : ℝ)))) ^
          (1 / 6 : ℝ) : ℝ) : ℂ)
    else
      (((phiR ^ j) ^ (1 / 6 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-(Complex.arg (rC C a j) / 6 : ℝ) * Complex.I)
  else 0

lemma uC_pow_six {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ) : uC C a j ^ 6 = xC C a j := by
  unfold uC xC
  rw [ite_eq_left ⟨hC, ha⟩]
  have hne := deltaZ_ne_zero hC ha j
  split_ifs with h
  · have hpos : 0 < deltaZ C a j := lt_of_le_of_ne h hne.symm
    obtain ⟨rR, hrR_pos, hrR_eq⟩ := rC_pos_real_of_delta_pos hC ha hpos
    have hval_pos : 0 < phiR ^ j / rR := div_pos (pow_pos phiR_pos j) hrR_pos
    have hrR_def : rR = (Real.sqrt 5 * (C : ℝ) + Real.sqrt (deltaZ C a j : ℝ)) / (2 * (a : ℝ)) := by
      have h1 : (rR : ℂ) = (((Real.sqrt 5 * (C : ℝ) + Real.sqrt (deltaZ C a j : ℝ)) / (2 * (a : ℝ)) : ℝ) : ℂ) := by
        rw [← hrR_eq]; unfold rC sqrtDeltaC sqrt5C; rw [ite_eq_left h]; push_cast; rfl
      exact Complex.ofReal_injective h1
    rw [← hrR_def, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hval_pos.le]
    norm_num
    rw [hrR_eq]; unfold phiC; rfl
  · push Not at h
    obtain ⟨hnorm, _⟩ := norm_rC_eq_one_of_delta_neg ha h
    rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (pow_pos phiR_pos j).le]
    norm_num
    rw [← Complex.exp_nat_mul]
    have hexp : (6 : ℕ) * -((Complex.arg (rC C a j) : ℂ) / 6 * Complex.I) =
        -((Complex.arg (rC C a j) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_neg]
    have hpolar : rC C a j = Complex.exp ((Complex.arg (rC C a j) : ℂ) * Complex.I) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (rC C a j)
      rw [hnorm, Complex.ofReal_one, one_mul] at h1
      exact h1.symm
    rw [← hpolar]; unfold phiC; rw [div_eq_mul_inv]

lemma star_uC {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ) :
    starRingEnd ℂ (uC C a j) =
      if 0 ≤ deltaZ C a j then uC C a j else betaC ^ j * (uC C a j)⁻¹ := by
  unfold uC
  rw [ite_eq_left ⟨hC, ha⟩]
  split_ifs with h
  · exact Complex.conj_ofReal _
  · rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj_arg : starRingEnd ℂ (-(Complex.arg (rC C a j) / 6 : ℝ) * Complex.I) =
        ((Complex.arg (rC C a j) / 6 : ℝ) : ℂ) * Complex.I := by
      rw [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj_arg]
    have hpow_ne : (((phiR ^ j) ^ (1 / 6 : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (pow_pos phiR_pos j) _).ne'
    have hexp_inv : (Complex.exp (-(Complex.arg (rC C a j) / 6 : ℝ) * Complex.I))⁻¹ =
        Complex.exp (((Complex.arg (rC C a j) / 6 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_neg]; congr 1; ring
    rw [mul_inv, hexp_inv, ← mul_assoc]
    congr 1
    -- Show `betaC ^ j * ((phiR ^ j) ^ (1/6))⁻¹ = (phiR ^ j) ^ (1/6)`
    unfold betaC betaR
    rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    have h1 : (phiR ^ (1 / 3 : ℝ)) ^ j = (phiR ^ j) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul phiR_pos.le,
        ← Real.rpow_natCast phiR j, ← Real.rpow_mul phiR_pos.le]
      congr 1; ring
    rw [h1]
    have h2 : (phiR ^ j) ^ (1 / 3 : ℝ) = (phiR ^ j) ^ (1 / 6 : ℝ) * (phiR ^ j) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add (pow_pos phiR_pos j)]; norm_num
    rw [h2, mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos (pow_pos phiR_pos j) _).ne', mul_one]

/-- The explicit number field `K0 C a j = ℚ(i, ζ₃, √5, √Δ, β, u) ⊆ ℂ`. -/
def K0Subfield (C a j : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({Complex.I, zetaC, sqrt5C, sqrtDeltaC C a j, betaC, uC C a j} : Set ℂ)

/-- Underlying type of `K0 C a j`. -/
abbrev K0 (C a j : ℕ) : Type := ↥(K0Subfield C a j)

def i0 (C a j : ℕ) : K0 C a j := ⟨Complex.I, IntermediateField.subset_adjoin _ _ (by simp)⟩
def zeta0 (C a j : ℕ) : K0 C a j := ⟨zetaC, IntermediateField.subset_adjoin _ _ (by simp)⟩
def s50 (C a j : ℕ) : K0 C a j := ⟨sqrt5C, IntermediateField.subset_adjoin _ _ (by simp)⟩
def sD0 (C a j : ℕ) : K0 C a j := ⟨sqrtDeltaC C a j, IntermediateField.subset_adjoin _ _ (by simp)⟩
def beta0 (C a j : ℕ) : K0 C a j := ⟨betaC, IntermediateField.subset_adjoin _ _ (by simp)⟩
def u0 (C a j : ℕ) : K0 C a j := ⟨uC C a j, IntermediateField.subset_adjoin _ _ (by simp)⟩

/-- Derived elements `φ₀`, `r₀`, `s₀`, `x₀` inside `K0 C a j`. -/
def phi0 (C a j : ℕ) : K0 C a j := (1 + s50 C a j) / 2
def r0 (C a j : ℕ) : K0 C a j := (s50 C a j * (C : K0 C a j) + sD0 C a j) / (2 * (a : K0 C a j))
def s0 (C a j : ℕ) : K0 C a j := (s50 C a j * (C : K0 C a j) - sD0 C a j) / (2 * (a : K0 C a j))
def x0 (C a j : ℕ) : K0 C a j := phi0 C a j ^ j / r0 C a j

/-- Helper `c_η ∈ K0`: `i0` if `j % 2 = 0`, `1` if `j % 2 = 1`, satisfying `c_η ^ 6 = -etaZ j`. -/
def cEta0 (C a j : ℕ) : K0 C a j := if j % 2 = 0 then i0 C a j else 1

/-! ### Core Algebraic Identities Inside `K0 C a j` -/

lemma i0_sq (C a j : ℕ) : i0 C a j ^ 2 = -1 := Subtype.ext (by simp [i0, Complex.I_sq])
lemma i0_ne_zero (C a j : ℕ) : i0 C a j ≠ 0 := fun h => by
  have := i0_sq C a j; rw [h] at this; norm_num at this

lemma zeta0_sq_add (C a j : ℕ) : zeta0 C a j ^ 2 + zeta0 C a j + 1 = 0 :=
  Subtype.ext (by simpa [zeta0] using zetaC_sq_add)
lemma zeta0_cube (C a j : ℕ) : zeta0 C a j ^ 3 = 1 :=
  Subtype.ext (by simpa [zeta0] using zetaC_cube)
lemma zeta0_ne_one (C a j : ℕ) : zeta0 C a j ≠ 1 := fun h => zetaC_ne_one (congrArg Subtype.val h)
lemma zeta0_ne_zero (C a j : ℕ) : zeta0 C a j ≠ 0 := fun h => by
  have := zeta0_cube C a j; rw [h] at this; norm_num at this

lemma s50_sq (C a j : ℕ) : s50 C a j ^ 2 = 5 :=
  Subtype.ext (by change sqrt5C ^ 2 = 5; exact sqrt5C_sq)
lemma s50_ne_zero (C a j : ℕ) : s50 C a j ≠ 0 := fun h => by
  have := s50_sq C a j; rw [h] at this; norm_num at this

lemma sD0_sq (C a j : ℕ) : sD0 C a j ^ 2 = (deltaZ C a j : K0 C a j) :=
  Subtype.ext (by simpa [sD0] using sqrtDeltaC_sq C a j)
lemma sD0_ne_zero {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ) : sD0 C a j ≠ 0 := fun h => by
  have h1 := sD0_sq C a j; rw [h, zero_pow two_ne_zero] at h1
  exact Int.cast_ne_zero.mpr (deltaZ_ne_zero hC ha j) h1.symm

lemma coe_phi0 (C a j : ℕ) : ((phi0 C a j : K0 C a j) : ℂ) = phiC := by
  rw [phiC_eq]; unfold phi0
  change ((1 + sqrt5C) / 2 : ℂ) = (1 + sqrt5C) / 2; rfl
lemma coe_r0 (C a j : ℕ) : ((r0 C a j : K0 C a j) : ℂ) = rC C a j := by
  unfold r0 rC
  change (sqrt5C * (C : ℂ) + sqrtDeltaC C a j) / (2 * (a : ℂ)) = _; rfl
lemma coe_s0 (C a j : ℕ) : ((s0 C a j : K0 C a j) : ℂ) = sC C a j := by
  unfold s0 sC
  change (sqrt5C * (C : ℂ) - sqrtDeltaC C a j) / (2 * (a : ℂ)) = _; rfl
lemma coe_x0 (C a j : ℕ) : ((x0 C a j : K0 C a j) : ℂ) = xC C a j := by
  simp [x0, xC, coe_phi0, coe_r0]

lemma phi0_sq (C a j : ℕ) : phi0 C a j ^ 2 = phi0 C a j + 1 :=
  Subtype.ext (by simpa [coe_phi0] using phiC_sq)
lemma phi0_ne_zero (C a j : ℕ) : phi0 C a j ≠ 0 := fun h => by
  have := phi0_sq C a j; rw [h] at this; norm_num at this

lemma beta0_cube (C a j : ℕ) : beta0 C a j ^ 3 = phi0 C a j :=
  Subtype.ext (by simpa [beta0, coe_phi0] using betaC_cube)
lemma beta0_ne_zero (C a j : ℕ) : beta0 C a j ≠ 0 := fun h => by
  have := beta0_cube C a j; rw [h, zero_pow (by norm_num)] at this; exact phi0_ne_zero C a j this.symm

lemma beta0_poly (C a j : ℕ) : beta0 C a j ^ 6 - beta0 C a j ^ 3 - 1 = 0 := by
  have h1 := beta0_cube C a j
  have h2 := phi0_sq C a j
  linear_combination (beta0 C a j ^ 3 + phi0 C a j - 1) * h1 + h2

lemma r0_mul_s0 {C a : ℕ} (ha : 1 ≤ a) (j : ℕ) : r0 C a j * s0 C a j = -(etaZ j : K0 C a j) :=
  Subtype.ext (by simpa [coe_r0, coe_s0] using rC_mul_sC (C := C) ha j)

lemma r0_add_s0 {C a : ℕ} (ha : 1 ≤ a) (j : ℕ) :
    r0 C a j + s0 C a j = s50 C a j * (C : K0 C a j) / (a : K0 C a j) := by
  unfold r0 s0
  have ha_ne : (a : K0 C a j) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [ha_ne]; ring

lemma r0_sub_s0 {C a : ℕ} (ha : 1 ≤ a) (j : ℕ) :
    r0 C a j - s0 C a j = sD0 C a j / (a : K0 C a j) := by
  unfold r0 s0
  have ha_ne : (a : K0 C a j) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [ha_ne]; ring

lemma r0_ne_zero {C a : ℕ} (ha : 1 ≤ a) (j : ℕ) : r0 C a j ≠ 0 :=
  fun h => rC_ne_zero ha j (by rw [← coe_r0, h, ZeroMemClass.coe_zero])

lemma s0_ne_zero {C a : ℕ} (ha : 1 ≤ a) (j : ℕ) : s0 C a j ≠ 0 := by
  intro h0
  have h := r0_mul_s0 (C := C) ha j
  rw [h0, mul_zero] at h
  have hsq : (-(etaZ j : K0 C a j)) ^ 2 = 1 := by
    have := congrArg (Int.cast (R := K0 C a j)) (etaZ_sq j); push_cast at this; linear_combination this
  rw [← h, zero_pow two_ne_zero] at hsq
  exact zero_ne_one hsq

lemma x0_ne_zero {C a : ℕ} (ha : 1 ≤ a) (j : ℕ) : x0 C a j ≠ 0 :=
  div_ne_zero (pow_ne_zero j (phi0_ne_zero C a j)) (r0_ne_zero ha j)

lemma u0_pow_six {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ) : u0 C a j ^ 6 = x0 C a j :=
  Subtype.ext (by simpa [u0, coe_x0] using uC_pow_six hC ha j)

lemma u0_ne_zero {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ) : u0 C a j ≠ 0 := fun h => by
  have h1 := u0_pow_six hC ha j; rw [h, zero_pow (by norm_num)] at h1; exact x0_ne_zero ha j h1.symm

lemma cEta0_pow_six (C a j : ℕ) : cEta0 C a j ^ 6 = -(etaZ j : K0 C a j) := by
  unfold cEta0 etaZ
  split_ifs
  · calc i0 C a j ^ 6 = (i0 C a j ^ 2) ^ 3 := by ring
      _ = (-1) ^ 3 := by rw [i0_sq]
      _ = -(1 : ℤ) := by norm_num
  · norm_num

lemma fib_binet_K0 (C a j : ℕ) :
    s50 C a j * (Nat.fib j : K0 C a j) = phi0 C a j ^ j - (etaZ j : K0 C a j) * (phi0 C a j)⁻¹ ^ j :=
  Subtype.ext (by simpa [s50, coe_phi0] using fib_binet_C j)

/-- Fundamental Diophantine identity in `K0`: whenever `k² + C = a * Nat.fib j`,
`a * (φ^j - r) * (φ^j - s) = √5 * φ^j * k²`. -/
lemma fundamental_identity {C a j k : ℕ} (ha : 1 ≤ a) (heq : k ^ 2 + C = a * Nat.fib j) :
    (a : K0 C a j) * (phi0 C a j ^ j - r0 C a j) * (phi0 C a j ^ j - s0 C a j) =
      s50 C a j * phi0 C a j ^ j * (k : K0 C a j) ^ 2 := by
  have hphi_ne : phi0 C a j ^ j ≠ 0 := pow_ne_zero j (phi0_ne_zero C a j)
  have ha_ne : (a : K0 C a j) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum := r0_add_s0 (C := C) ha j
  have hprod := r0_mul_s0 (C := C) ha j
  have hbinet := fib_binet_K0 C a j
  have heqK : (k : K0 C a j) ^ 2 + (C : K0 C a j) = (a : K0 C a j) * (Nat.fib j : K0 C a j) := by
    exact_mod_cast heq
  have h1 : (a : K0 C a j) * (phi0 C a j ^ j - r0 C a j) * (phi0 C a j ^ j - s0 C a j) =
      (a : K0 C a j) * (phi0 C a j ^ j) ^ 2 -
        (a : K0 C a j) * (r0 C a j + s0 C a j) * phi0 C a j ^ j +
        (a : K0 C a j) * (r0 C a j * s0 C a j) := by ring
  rw [h1, hsum, hprod]
  have ha_cancel : (a : K0 C a j) * (s50 C a j * (C : K0 C a j) / (a : K0 C a j)) =
      s50 C a j * (C : K0 C a j) := mul_div_cancel₀ _ ha_ne
  rw [ha_cancel]
  have hphic : (phi0 C a j)⁻¹ ^ j * phi0 C a j ^ j = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (phi0_ne_zero C a j), one_pow]
  have hbinet2 : s50 C a j * (Nat.fib j : K0 C a j) * phi0 C a j ^ j =
      (phi0 C a j ^ j) ^ 2 - (etaZ j : K0 C a j) := by
    rw [hbinet, sub_mul, mul_assoc, hphic, mul_one, ← sq]
  linear_combination -(a : K0 C a j) * hbinet2 - s50 C a j * phi0 C a j ^ j * heqK

/-- Explicit formula for `1 - x₀`: when `k² + C = a * Nat.fib j`,
`a * r₀ * (φ^j - s₀) * (1 - x₀) = -√5 * φ^j * k²`. -/
lemma one_sub_x0_eq {C a j k : ℕ} (ha : 1 ≤ a) (heq : k ^ 2 + C = a * Nat.fib j) :
    (a : K0 C a j) * r0 C a j * (phi0 C a j ^ j - s0 C a j) * (1 - x0 C a j) =
      -s50 C a j * phi0 C a j ^ j * (k : K0 C a j) ^ 2 := by
  have hr_ne := r0_ne_zero (C := C) ha j
  have h1 : r0 C a j * (1 - x0 C a j) = -(phi0 C a j ^ j - r0 C a j) := by
    unfold x0; field_simp [hr_ne]; ring
  calc (a : K0 C a j) * r0 C a j * (phi0 C a j ^ j - s0 C a j) * (1 - x0 C a j)
      = (a : K0 C a j) * (r0 C a j * (1 - x0 C a j)) * (phi0 C a j ^ j - s0 C a j) := by ring
    _ = -((a : K0 C a j) * (phi0 C a j ^ j - r0 C a j) * (phi0 C a j ^ j - s0 C a j)) := by
        rw [h1]; ring
    _ = -(s50 C a j * phi0 C a j ^ j * (k : K0 C a j) ^ 2) := by
        rw [fundamental_identity ha heq]
    _ = -s50 C a j * phi0 C a j ^ j * (k : K0 C a j) ^ 2 := by ring

/-! ### Explicit Rational Degree-24 Polynomial for `u₀` and `IsSplittingField` / `IsGalois` -/

/-- Explicit rational symmetric coefficients `S₁, S₂ ∈ ℚ` of the degree-24 polynomial `P_u`. -/
def coeffS1 (C a j : ℕ) : ℚ := -(5 * (etaZ j : ℚ) * (C : ℚ) * (Nat.fib j : ℚ)) / (a : ℚ)
def coeffS2 (C a j : ℕ) : ℚ :=
  -(etaZ j : ℚ) * (5 * (Nat.fib j : ℚ) ^ 2 + 5 * (C : ℚ) ^ 2 / (a : ℚ) ^ 2) - 4

/-- Explicit monic degree-24 polynomial `P_u(T) ∈ ℚ[T]` satisfied by `u₀`. -/
def polyU (C a j : ℕ) : ℚ[X] :=
  (Polynomial.X ^ 12 + 1) ^ 2 -
    Polynomial.C (coeffS1 C a j) * (Polynomial.X ^ 12 + 1) * Polynomial.X ^ 6 +
    Polynomial.C (coeffS2 C a j) * Polynomial.X ^ 12

lemma polyU_monic (C a j : ℕ) : (polyU C a j).Monic := by
  unfold polyU
  have hm : ((Polynomial.X ^ 12 + 1 : ℚ[X]) ^ 2).Monic := by monicity!
  have hd0 : ((Polynomial.X ^ 12 + 1 : ℚ[X]) ^ 2).degree = 24 := by compute_degree!
  have hd1 : (Polynomial.C (coeffS1 C a j) * (Polynomial.X ^ 12 + 1) * Polynomial.X ^ 6).degree ≤ 18 := by
    compute_degree!
  have hd2 : (Polynomial.C (coeffS2 C a j) * Polynomial.X ^ 12).degree ≤ 12 := by compute_degree!
  have hsub : ((Polynomial.X ^ 12 + 1 : ℚ[X]) ^ 2 -
      Polynomial.C (coeffS1 C a j) * (Polynomial.X ^ 12 + 1) * Polynomial.X ^ 6).Monic :=
    hm.sub_of_left (lt_of_le_of_lt hd1 (by rw [hd0]; decide))
  have hdsub : ((Polynomial.X ^ 12 + 1 : ℚ[X]) ^ 2 -
      Polynomial.C (coeffS1 C a j) * (Polynomial.X ^ 12 + 1) * Polynomial.X ^ 6).degree = 24 := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt (lt_of_le_of_lt hd1 (by rw [hd0]; decide)), hd0]
  exact hsub.add_of_left (lt_of_le_of_lt hd2 (by rw [hdsub]; decide))

private lemma factor_six_sub (C a j : ℕ) (w : K0 C a j) :
    Polynomial.X ^ 6 - Polynomial.C (w ^ 6) =
      (Polynomial.X - Polynomial.C w) *
      (Polynomial.X - Polynomial.C (zeta0 C a j * w)) *
      (Polynomial.X - Polynomial.C (zeta0 C a j ^ 2 * w)) *
      (Polynomial.X - Polynomial.C (-w)) *
      (Polynomial.X - Polynomial.C (-(zeta0 C a j * w))) *
      (Polynomial.X - Polynomial.C (-(zeta0 C a j ^ 2 * w))) := by
  have hz1 := zeta0_sq_add C a j
  have hz3 := zeta0_cube C a j
  have hcube : ∀ t : K0 C a j,
      (Polynomial.X - Polynomial.C t) * (Polynomial.X - Polynomial.C (zeta0 C a j * t)) *
        (Polynomial.X - Polynomial.C (zeta0 C a j ^ 2 * t)) =
      Polynomial.X ^ 3 - Polynomial.C (t ^ 3) := fun t => by
    have hdiff : Polynomial.X ^ 3 - Polynomial.C (t ^ 3) -
        (Polynomial.X - Polynomial.C t) * (Polynomial.X - Polynomial.C (zeta0 C a j * t)) *
          (Polynomial.X - Polynomial.C (zeta0 C a j ^ 2 * t)) = 0 := by
      calc _ = Polynomial.C (t * (zeta0 C a j ^ 2 + zeta0 C a j + 1)) * Polynomial.X ^ 2 -
            Polynomial.C (t ^ 2 * zeta0 C a j * (zeta0 C a j ^ 2 + zeta0 C a j + 1)) * Polynomial.X +
            Polynomial.C (t ^ 3 * (zeta0 C a j ^ 3 - 1)) := by
              simp only [map_add, map_sub, map_mul, map_pow, map_one]; ring
        _ = 0 := by rw [hz1, hz3]; simp
    exact (sub_eq_zero.mp hdiff).symm
  have hneg : -(zeta0 C a j * w) = zeta0 C a j * (-w) := by ring
  have hneg2 : -(zeta0 C a j ^ 2 * w) = zeta0 C a j ^ 2 * (-w) := by ring
  rw [hneg, hneg2]
  calc Polynomial.X ^ 6 - Polynomial.C (w ^ 6)
      = (Polynomial.X ^ 3 - Polynomial.C (w ^ 3)) * (Polynomial.X ^ 3 - Polynomial.C ((-w) ^ 3)) := by
          have : (-w) ^ 3 = -(w ^ 3) := by ring
          rw [this, map_neg]; simp only [map_pow]; ring
    _ = ((Polynomial.X - Polynomial.C w) * (Polynomial.X - Polynomial.C (zeta0 C a j * w)) *
          (Polynomial.X - Polynomial.C (zeta0 C a j ^ 2 * w))) *
        ((Polynomial.X - Polynomial.C (-w)) * (Polynomial.X - Polynomial.C (zeta0 C a j * (-w))) *
          (Polynomial.X - Polynomial.C (zeta0 C a j ^ 2 * (-w)))) := by
          rw [hcube w, hcube (-w)]
    _ = _ := by ring

/-- Exact factorization of `polyU C a j` in `(K0 C a j)[X]` into four `(X^6 - a_k^6)` factors. -/
lemma polyU_map_eq_prod {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ) :
    (polyU C a j).map (algebraMap ℚ (K0 C a j)) =
      (Polynomial.X ^ 6 - Polynomial.C (u0 C a j ^ 6)) *
      (Polynomial.X ^ 6 - Polynomial.C ((u0 C a j)⁻¹ ^ 6)) *
      (Polynomial.X ^ 6 - Polynomial.C ((cEta0 C a j * beta0 C a j ^ j * (u0 C a j)⁻¹) ^ 6)) *
      (Polynomial.X ^ 6 - Polynomial.C ((cEta0 C a j * (-(beta0 C a j)⁻¹) ^ j * u0 C a j) ^ 6)) := by
  have ha_ne : (a : K0 C a j) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hphi_ne := phi0_ne_zero C a j
  have hr_ne := r0_ne_zero (C := C) ha j
  have hs_ne := s0_ne_zero (C := C) ha j
  have hu_ne := u0_ne_zero hC ha j
  have hx1 : u0 C a j ^ 6 = x0 C a j := u0_pow_six hC ha j
  have hx2 : (u0 C a j)⁻¹ ^ 6 = (x0 C a j)⁻¹ := by rw [inv_pow, hx1]
  have hbeta6 : (beta0 C a j ^ j) ^ 6 = phi0 C a j ^ (2 * j) := by
    calc (beta0 C a j ^ j) ^ 6 = (beta0 C a j ^ 3) ^ (2 * j) := by ring
      _ = phi0 C a j ^ (2 * j) := by rw [beta0_cube]
  have hbetainv6 : ((-(beta0 C a j)⁻¹) ^ j) ^ 6 = (phi0 C a j)⁻¹ ^ (2 * j) := by
    rw [← pow_mul, mul_comm j 6, pow_mul]
    have h6 : (-(beta0 C a j)⁻¹) ^ 6 = (phi0 C a j)⁻¹ ^ 2 := by
      calc (-(beta0 C a j)⁻¹) ^ 6 = ((-(beta0 C a j)⁻¹) ^ 3) ^ 2 := by ring
        _ = (-(phi0 C a j)⁻¹) ^ 2 := by
            have : (-(beta0 C a j)⁻¹) ^ 3 = -(phi0 C a j)⁻¹ := by
              rw [neg_pow, inv_pow, beta0_cube]; ring
            rw [this]
        _ = (phi0 C a j)⁻¹ ^ 2 := neg_sq _
    rw [h6, ← pow_mul]
  have hx3 : (cEta0 C a j * beta0 C a j ^ j * (u0 C a j)⁻¹) ^ 6 =
      -(etaZ j : K0 C a j) * phi0 C a j ^ (2 * j) * (x0 C a j)⁻¹ := by
    rw [mul_pow, mul_pow, cEta0_pow_six, hbeta6, hx2]
  have hx4 : (cEta0 C a j * (-(beta0 C a j)⁻¹) ^ j * u0 C a j) ^ 6 =
      -(etaZ j : K0 C a j) * (phi0 C a j)⁻¹ ^ (2 * j) * x0 C a j := by
    rw [mul_pow, mul_pow, cEta0_pow_six, hbetainv6, hx1]
  set x1 := x0 C a j
  set x2 := (x0 C a j)⁻¹
  set x3 := -(etaZ j : K0 C a j) * phi0 C a j ^ (2 * j) * (x0 C a j)⁻¹
  set x4 := -(etaZ j : K0 C a j) * (phi0 C a j)⁻¹ ^ (2 * j) * x0 C a j
  have h12_prod : x1 * x2 = 1 := mul_inv_cancel₀ (x0_ne_zero ha j)
  have h34_prod : x3 * x4 = 1 := by
    dsimp [x3, x4]
    have heta2 : (-(etaZ j : K0 C a j)) ^ 2 = 1 := by
      have := congrArg (Int.cast (R := K0 C a j)) (etaZ_sq j); push_cast at this; linear_combination this
    calc (-(etaZ j : K0 C a j) * phi0 C a j ^ (2 * j) * (x0 C a j)⁻¹) *
          (-(etaZ j : K0 C a j) * (phi0 C a j)⁻¹ ^ (2 * j) * x0 C a j)
        = (-(etaZ j : K0 C a j)) ^ 2 * (phi0 C a j * (phi0 C a j)⁻¹) ^ (2 * j) *
            ((x0 C a j)⁻¹ * x0 C a j) := by rw [mul_pow]; ring
      _ = 1 := by rw [heta2, mul_inv_cancel₀ hphi_ne, inv_mul_cancel₀ (x0_ne_zero ha j)]; simp
  -- Simplify `x1, x2, x3, x4` in terms of `r₀, s₀, φ^j`:
  have hr_inv : (r0 C a j)⁻¹ = -(etaZ j : K0 C a j) * s0 C a j := by
    apply inv_eq_of_mul_eq_one_right
    have heta2 : (etaZ j : K0 C a j) ^ 2 = 1 := by exact_mod_cast etaZ_sq j
    calc r0 C a j * (-(etaZ j : K0 C a j) * s0 C a j)
        = -(etaZ j : K0 C a j) * (r0 C a j * s0 C a j) := by ring
      _ = -(etaZ j : K0 C a j) * -(etaZ j : K0 C a j) := by rw [r0_mul_s0 ha j]
      _ = 1 := by linear_combination heta2
  have hx1_eq : x1 = -(etaZ j : K0 C a j) * phi0 C a j ^ j * s0 C a j := by
    dsimp [x1]; unfold x0; rw [div_eq_mul_inv, hr_inv]; ring
  have hx2_eq : x2 = (phi0 C a j)⁻¹ ^ j * r0 C a j := by
    dsimp [x2]; unfold x0; rw [inv_div, div_eq_mul_inv, inv_pow]; ring
  have hx3_eq : x3 = -(etaZ j : K0 C a j) * phi0 C a j ^ j * r0 C a j := by
    dsimp [x3]; unfold x0
    rw [inv_div, show phi0 C a j ^ (2 * j) = phi0 C a j ^ j * phi0 C a j ^ j by ring]
    field_simp [pow_ne_zero j hphi_ne]
  have hx4_eq : x4 = (phi0 C a j)⁻¹ ^ j * s0 C a j := by
    dsimp [x4]; unfold x0
    rw [show (phi0 C a j)⁻¹ ^ (2 * j) = (phi0 C a j)⁻¹ ^ j * (phi0 C a j)⁻¹ ^ j by ring,
      div_eq_mul_inv, hr_inv]
    have heta2 : (etaZ j : K0 C a j) ^ 2 = 1 := by exact_mod_cast etaZ_sq j
    have hphic : (phi0 C a j)⁻¹ ^ j * phi0 C a j ^ j = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hphi_ne, one_pow]
    calc -(etaZ j : K0 C a j) * ((phi0 C a j)⁻¹ ^ j * (phi0 C a j)⁻¹ ^ j) *
          (phi0 C a j ^ j * (-(etaZ j : K0 C a j) * s0 C a j))
        = (etaZ j : K0 C a j) ^ 2 * ((phi0 C a j)⁻¹ ^ j * phi0 C a j ^ j) *
            ((phi0 C a j)⁻¹ ^ j * s0 C a j) := by ring
      _ = (phi0 C a j)⁻¹ ^ j * s0 C a j := by rw [heta2, hphic, one_mul, one_mul]
  -- Compute `(x1 + x2) + (x3 + x4) = coeffS1` and `(x1 + x2) * (x3 + x4) = coeffS2`!
  have hS1 : (x1 + x2) + (x3 + x4) = algebraMap ℚ (K0 C a j) (coeffS1 C a j) := by
    rw [hx1_eq, hx2_eq, hx3_eq, hx4_eq]
    have hsum := r0_add_s0 (C := C) ha j
    have hbinet := fib_binet_K0 C a j
    have heta2 : (etaZ j : K0 C a j) ^ 2 = 1 := by exact_mod_cast etaZ_sq j
    have h5 := s50_sq C a j
    have hfac : -(etaZ j : K0 C a j) * phi0 C a j ^ j * s0 C a j + (phi0 C a j)⁻¹ ^ j * r0 C a j +
        (-(etaZ j : K0 C a j) * phi0 C a j ^ j * r0 C a j + (phi0 C a j)⁻¹ ^ j * s0 C a j) =
        (-(etaZ j : K0 C a j) * (phi0 C a j ^ j - (etaZ j : K0 C a j) * (phi0 C a j)⁻¹ ^ j)) *
          (r0 C a j + s0 C a j) := by
      linear_combination -((phi0 C a j)⁻¹ ^ j * (r0 C a j + s0 C a j)) * heta2
    rw [hfac, ← hbinet, hsum]
    unfold coeffS1
    simp only [map_div₀, map_neg, map_mul, map_ofNat, map_intCast, map_natCast]
    field_simp [ha_ne]
    linear_combination -(etaZ j : K0 C a j) * (Nat.fib j : K0 C a j) * (C : K0 C a j) * h5
  have hS2 : (x1 + x2) * (x3 + x4) = algebraMap ℚ (K0 C a j) (coeffS2 C a j) := by
    rw [hx1_eq, hx2_eq, hx3_eq, hx4_eq]
    have hsum := r0_add_s0 (C := C) ha j
    have hprod := r0_mul_s0 (C := C) ha j
    have hbinet := fib_binet_K0 C a j
    have heta2 : (etaZ j : K0 C a j) ^ 2 = 1 := by exact_mod_cast etaZ_sq j
    have h5 := s50_sq C a j
    have hphic : phi0 C a j ^ j * (phi0 C a j)⁻¹ ^ j = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hphi_ne, one_pow]
    have hphi_sq_sum : phi0 C a j ^ (2 * j) + (phi0 C a j)⁻¹ ^ (2 * j) =
        5 * (Nat.fib j : K0 C a j) ^ 2 + 2 * (etaZ j : K0 C a j) := by
      have hsq : (s50 C a j * (Nat.fib j : K0 C a j)) ^ 2 =
          (phi0 C a j ^ j - (etaZ j : K0 C a j) * (phi0 C a j)⁻¹ ^ j) ^ 2 :=
        congrArg (· ^ 2) hbinet
      have hpow1 : (phi0 C a j ^ j) ^ 2 = phi0 C a j ^ (2 * j) := by ring
      have hpow2 : ((phi0 C a j)⁻¹ ^ j) ^ 2 = (phi0 C a j)⁻¹ ^ (2 * j) := by ring
      linear_combination -hsq + (Nat.fib j : K0 C a j) ^ 2 * h5 + hpow1 + hpow2 -
        (phi0 C a j)⁻¹ ^ (2 * j) * heta2 + 2 * (etaZ j : K0 C a j) * hphic
    have hrs_sq_sum : r0 C a j ^ 2 + s0 C a j ^ 2 =
        5 * (C : K0 C a j) ^ 2 / (a : K0 C a j) ^ 2 + 2 * (etaZ j : K0 C a j) := by
      have hsq : (r0 C a j + s0 C a j) ^ 2 =
          (s50 C a j * (C : K0 C a j) / (a : K0 C a j)) ^ 2 := congrArg (· ^ 2) hsum
      have hdiv : (s50 C a j * (C : K0 C a j) / (a : K0 C a j)) ^ 2 =
          5 * (C : K0 C a j) ^ 2 / (a : K0 C a j) ^ 2 := by
        field_simp [ha_ne]; linear_combination (C : K0 C a j) ^ 2 * h5
      linear_combination hsq + hdiv - 2 * hprod
    have hexpand :
        (-(etaZ j : K0 C a j) * phi0 C a j ^ j * s0 C a j + (phi0 C a j)⁻¹ ^ j * r0 C a j) *
        (-(etaZ j : K0 C a j) * phi0 C a j ^ j * r0 C a j + (phi0 C a j)⁻¹ ^ j * s0 C a j) =
        (etaZ j : K0 C a j) ^ 2 * (phi0 C a j ^ j) ^ 2 * (r0 C a j * s0 C a j) +
        ((phi0 C a j)⁻¹ ^ j) ^ 2 * (r0 C a j * s0 C a j) -
        (etaZ j : K0 C a j) * (phi0 C a j ^ j * (phi0 C a j)⁻¹ ^ j) * (r0 C a j ^ 2 + s0 C a j ^ 2) := by
      ring
    rw [hexpand, heta2, one_mul, hphic, mul_one, hprod,
      show (phi0 C a j ^ j) ^ 2 = phi0 C a j ^ (2 * j) by ring,
      show ((phi0 C a j)⁻¹ ^ j) ^ 2 = (phi0 C a j)⁻¹ ^ (2 * j) by ring]
    have hcomb : phi0 C a j ^ (2 * j) * -(etaZ j : K0 C a j) +
        (phi0 C a j)⁻¹ ^ (2 * j) * -(etaZ j : K0 C a j) -
        (etaZ j : K0 C a j) * (r0 C a j ^ 2 + s0 C a j ^ 2) =
        -(etaZ j : K0 C a j) * ((phi0 C a j ^ (2 * j) + (phi0 C a j)⁻¹ ^ (2 * j)) +
          (r0 C a j ^ 2 + s0 C a j ^ 2)) := by ring
    rw [hcomb, hphi_sq_sum, hrs_sq_sum]
    unfold coeffS2
    simp only [map_sub, map_neg, map_mul, map_add, map_div₀, map_pow, map_ofNat, map_intCast,
      map_natCast]
    linear_combination -4 * heta2
  -- Assemble the polynomial equality!
  rw [hx1, hx2, hx3, hx4]
  change (polyU C a j).map (algebraMap ℚ (K0 C a j)) =
    (Polynomial.X ^ 6 - Polynomial.C x1) * (Polynomial.X ^ 6 - Polynomial.C x2) *
    (Polynomial.X ^ 6 - Polynomial.C x3) * (Polynomial.X ^ 6 - Polynomial.C x4)
  have hpair1 : (Polynomial.X ^ 6 - Polynomial.C x1) * (Polynomial.X ^ 6 - Polynomial.C x2) =
      (Polynomial.X ^ 12 + 1) - Polynomial.C (x1 + x2) * Polynomial.X ^ 6 := by
    calc _ = Polynomial.X ^ 12 - Polynomial.C (x1 + x2) * Polynomial.X ^ 6 +
            Polynomial.C (x1 * x2) := by simp only [map_add, map_mul]; ring
      _ = _ := by rw [h12_prod, map_one]; ring
  have hpair2 : (Polynomial.X ^ 6 - Polynomial.C x3) * (Polynomial.X ^ 6 - Polynomial.C x4) =
      (Polynomial.X ^ 12 + 1) - Polynomial.C (x3 + x4) * Polynomial.X ^ 6 := by
    calc _ = Polynomial.X ^ 12 - Polynomial.C (x3 + x4) * Polynomial.X ^ 6 +
            Polynomial.C (x3 * x4) := by simp only [map_add, map_mul]; ring
      _ = _ := by rw [h34_prod, map_one]; ring
  rw [mul_assoc ((Polynomial.X ^ 6 - Polynomial.C x1) * (Polynomial.X ^ 6 - Polynomial.C x2)),
    hpair1, hpair2]
  unfold polyU
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_C]
  rw [← hS1, ← hS2]
  simp only [map_add, map_mul]
  ring

lemma u0_is_root_polyU {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ) :
    Polynomial.aeval (u0 C a j) (polyU C a j) = 0 := by
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, polyU_map_eq_prod hC ha j]
  simp

private lemma isIntegral_rat_of_int {R : Type*} [CommRing R] [Algebra ℚ R] {a : R}
    (ha : IsIntegral ℤ a) : IsIntegral ℚ a :=
  IsIntegral.tower_top (R := ℤ) (A := ℚ) ha

private lemma isIntegral_rat_uC (C a j : ℕ) :
    IsIntegral ℚ (uC C a j) := by
  by_cases h : 1 ≤ C ∧ 1 ≤ a
  · refine ⟨polyU C a j, polyU_monic C a j, ?_⟩
    have h0 := congrArg (K0Subfield C a j).val (u0_is_root_polyU h.1 h.2 j)
    rw [map_zero] at h0
    simpa [Polynomial.aeval_def, Polynomial.hom_eval₂, u0] using h0
  · unfold uC; rw [ite_eq_right h]; exact isIntegral_zero

/-- Splitting polynomial of `K0 C a j` over `ℚ`. -/
def definingPoly (C a j : ℕ) : ℚ[X] :=
  (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) *
    (Polynomial.X ^ 2 - 5) * (Polynomial.X ^ 2 - Polynomial.C (deltaZ C a j : ℚ)) *
    (Polynomial.X ^ 6 - Polynomial.X ^ 3 - 1) * polyU C a j

lemma definingPoly_monic (C a j : ℕ) : (definingPoly C a j).Monic := by
  unfold definingPoly
  refine ((((Polynomial.Monic.mul ?_ ?_).mul ?_).mul ?_).mul ?_).mul (polyU_monic C a j)
  · monicity!
  · monicity!
  · monicity!
  · monicity!
  · monicity!

lemma definingPoly_ne_zero (C a j : ℕ) : definingPoly C a j ≠ 0 :=
  (definingPoly_monic C a j).ne_zero

instance instFiniteDimensionalK0 (C a j : ℕ) :
    FiniteDimensional ℚ (K0 C a j) := by
  unfold K0 K0Subfield
  have hfin : ({Complex.I, zetaC, sqrt5C, sqrtDeltaC C a j, betaC, uC C a j} : Set ℂ).Finite := by simp
  have : Finite ({Complex.I, zetaC, sqrt5C, sqrtDeltaC C a j, betaC, uC C a j} : Set ℂ) := hfin.to_subtype
  refine IntermediateField.finiteDimensional_adjoin fun c hc => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact isIntegral_rat_of_int ⟨Polynomial.X ^ 2 + 1, by monicity!, by simp [Complex.I_sq]⟩
  · exact isIntegral_rat_of_int ⟨Polynomial.X ^ 2 + Polynomial.X + 1, by monicity!,
      by simp [zetaC_sq_add]⟩
  · exact isIntegral_rat_of_int ⟨Polynomial.X ^ 2 - 5, by monicity!, by simp [sqrt5C_sq]⟩
  · exact isIntegral_rat_of_int ⟨Polynomial.X ^ 2 - Polynomial.C (deltaZ C a j), by monicity!, by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        sqrtDeltaC_sq]; simp⟩
  · exact isIntegral_rat_of_int ⟨Polynomial.X ^ 6 - Polynomial.X ^ 3 - 1, by monicity!, by
      have h0 := congrArg (K0Subfield C a j).val (beta0_poly C a j)
      simpa [beta0] using h0⟩
  · exact isIntegral_rat_uC C a j

instance instNumberFieldK0 (C a j : ℕ) :
    NumberField (K0 C a j) where
  to_charZero := inferInstance
  to_finiteDimensional := instFiniteDimensionalK0 C a j

private lemma splits_six_sub (C a j : ℕ) (w : K0 C a j) :
    (Polynomial.X ^ 6 - Polynomial.C (w ^ 6) : (K0 C a j)[X]).Splits := by
  rw [factor_six_sub C a j w]
  exact (((((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul
    (Polynomial.Splits.X_sub_C _)).mul (Polynomial.Splits.X_sub_C _)).mul
    (Polynomial.Splits.X_sub_C _)).mul (Polynomial.Splits.X_sub_C _)

lemma isSplittingField_K0 {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ) :
    Polynomial.IsSplittingField ℚ (K0 C a j) (definingPoly C a j) := by
  refine Polynomial.IsSplittingField.mk ?_ ?_
  · unfold definingPoly
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_one, Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat, eq_ratCast,
      Rat.cast_intCast]
    refine (((((Polynomial.Splits.mul ?_ ?_).mul ?_).mul ?_).mul ?_).mul ?_)
    · have h1 : (Polynomial.X ^ 2 + 1 : (K0 C a j)[X]) =
          (Polynomial.X - Polynomial.C (i0 C a j)) * (Polynomial.X - Polynomial.C (-i0 C a j)) := by
        calc _ = Polynomial.X ^ 2 - Polynomial.C (i0 C a j ^ 2) := by rw [i0_sq]; simp
          _ = _ := by simp only [map_neg, map_pow]; ring
      rw [h1]; exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)
    · have h2 : (Polynomial.X ^ 2 + Polynomial.X + 1 : (K0 C a j)[X]) =
          (Polynomial.X - Polynomial.C (zeta0 C a j)) *
            (Polynomial.X - Polynomial.C (zeta0 C a j ^ 2)) := by
        have hsub : (Polynomial.X ^ 2 + Polynomial.X + 1 : (K0 C a j)[X]) -
            (Polynomial.X - Polynomial.C (zeta0 C a j)) *
              (Polynomial.X - Polynomial.C (zeta0 C a j ^ 2)) = 0 := by
          calc _ = Polynomial.C (zeta0 C a j ^ 2 + zeta0 C a j + 1) * Polynomial.X +
                  Polynomial.C (1 - zeta0 C a j ^ 3) := by
                    simp only [map_add, map_sub, map_pow, map_one]; ring
            _ = 0 := by rw [zeta0_sq_add, zeta0_cube]; simp
        exact sub_eq_zero.mp hsub
      rw [h2]; exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)
    · have h3 : (Polynomial.X ^ 2 - 5 : (K0 C a j)[X]) =
          (Polynomial.X - Polynomial.C (s50 C a j)) * (Polynomial.X - Polynomial.C (-s50 C a j)) := by
        have : (5 : (K0 C a j)[X]) = Polynomial.C (s50 C a j ^ 2) := by
          rw [s50_sq, map_ofNat]
        rw [this]; simp only [map_neg, map_pow]; ring
      rw [h3]; exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)
    · have h4 : (Polynomial.X ^ 2 - Polynomial.C (deltaZ C a j : K0 C a j) : (K0 C a j)[X]) =
          (Polynomial.X - Polynomial.C (sD0 C a j)) * (Polynomial.X - Polynomial.C (-sD0 C a j)) := by
        rw [← sD0_sq C a j]; simp only [map_neg, map_pow]; ring
      rw [h4]; exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)
    · have h5 : (Polynomial.X ^ 6 - Polynomial.X ^ 3 - 1 : (K0 C a j)[X]) =
          (Polynomial.X ^ 3 - Polynomial.C (beta0 C a j ^ 3)) *
          (Polynomial.X ^ 3 - Polynomial.C ((-(beta0 C a j)⁻¹) ^ 3)) := by
        have hsum : beta0 C a j ^ 3 + (-(beta0 C a j)⁻¹) ^ 3 = 1 := by
          rw [neg_pow, inv_pow, beta0_cube]
          have h := phi0_sq C a j
          have hne := phi0_ne_zero C a j
          field_simp [hne]; linear_combination h
        have hprod : beta0 C a j ^ 3 * (-(beta0 C a j)⁻¹) ^ 3 = -1 := by
          rw [← mul_pow, mul_neg, mul_inv_cancel₀ (beta0_ne_zero C a j)]; norm_num
        symm
        calc (Polynomial.X ^ 3 - Polynomial.C (beta0 C a j ^ 3)) *
              (Polynomial.X ^ 3 - Polynomial.C ((-(beta0 C a j)⁻¹) ^ 3))
            = Polynomial.X ^ 6 - Polynomial.C (beta0 C a j ^ 3 + (-(beta0 C a j)⁻¹) ^ 3) *
                Polynomial.X ^ 3 + Polynomial.C (beta0 C a j ^ 3 * (-(beta0 C a j)⁻¹) ^ 3) := by
                  simp only [map_add, map_mul]; ring
          _ = Polynomial.X ^ 6 - Polynomial.X ^ 3 - 1 := by
                rw [hsum, hprod, map_one, map_neg, map_one]; ring
      have hcube_splits : ∀ t : K0 C a j,
          (Polynomial.X ^ 3 - Polynomial.C (t ^ 3) : (K0 C a j)[X]).Splits := fun t => by
        have hz1 := zeta0_sq_add C a j
        have hz3 := zeta0_cube C a j
        have hf : (Polynomial.X ^ 3 - Polynomial.C (t ^ 3) : (K0 C a j)[X]) =
            (Polynomial.X - Polynomial.C t) * (Polynomial.X - Polynomial.C (zeta0 C a j * t)) *
              (Polynomial.X - Polynomial.C (zeta0 C a j ^ 2 * t)) := by
          apply sub_eq_zero.mp
          calc _ = Polynomial.C (t * (zeta0 C a j ^ 2 + zeta0 C a j + 1)) * Polynomial.X ^ 2 -
                Polynomial.C (t ^ 2 * zeta0 C a j * (zeta0 C a j ^ 2 + zeta0 C a j + 1)) * Polynomial.X +
                Polynomial.C (t ^ 3 * (zeta0 C a j ^ 3 - 1)) := by
                  simp only [map_add, map_sub, map_mul, map_pow, map_one]; ring
            _ = 0 := by rw [hz1, hz3]; simp
        rw [hf]
        exact ((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul
          (Polynomial.Splits.X_sub_C _)
      rw [h5]
      exact (hcube_splits _).mul (hcube_splits _)
    · rw [polyU_map_eq_prod hC ha j]
      exact (((splits_six_sub C a j _).mul (splits_six_sub C a j _)).mul
        (splits_six_sub C a j _)).mul (splits_six_sub C a j _)
  · have hmem_root : ∀ w ∈ ({i0 C a j, zeta0 C a j, s50 C a j, sD0 C a j, beta0 C a j, u0 C a j} :
        Set (K0 C a j)), w ∈ (definingPoly C a j).rootSet (K0 C a j) := by
      intro w hw
      rw [Polynomial.mem_rootSet_of_ne (definingPoly_ne_zero C a j)]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      unfold definingPoly
      simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, Polynomial.aeval_X,
        Polynomial.aeval_C, eq_ratCast, Rat.cast_intCast]
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [i0_sq]; ring
      · rw [zeta0_sq_add]; ring
      · rw [s50_sq]; ring
      · rw [sD0_sq]; ring
      · rw [beta0_poly]; ring
      · rw [u0_is_root_polyU hC ha j]; ring
    have hadj_top : IntermediateField.adjoin ℚ
        ({i0 C a j, zeta0 C a j, s50 C a j, sD0 C a j, beta0 C a j, u0 C a j} : Set (K0 C a j)) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      let S : IntermediateField ℚ ℂ :=
        (IntermediateField.adjoin ℚ
          ({i0 C a j, zeta0 C a j, s50 C a j, sD0 C a j, beta0 C a j, u0 C a j} : Set (K0 C a j))).map
            (K0Subfield C a j).val
      have hsub : K0Subfield C a j ≤ S := by
        unfold K0Subfield
        rw [IntermediateField.adjoin_le_iff]
        intro c hc
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨i0 C a j, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨zeta0 C a j, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨s50 C a j, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨sD0 C a j, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨beta0 C a j, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨u0 C a j, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
      obtain ⟨z, hz, hzy⟩ := hsub y.2
      rwa [← Subtype.ext hzy]
    have halg : ∀ w ∈ (definingPoly C a j).rootSet (K0 C a j), IsAlgebraic ℚ w := fun w _ =>
      Algebra.IsAlgebraic.isAlgebraic w
    apply Algebra.adjoin_eq_top_of_intermediateField halg
    rw [eq_top_iff, ← hadj_top]
    exact IntermediateField.adjoin_le_iff.mpr fun w hw =>
      IntermediateField.subset_adjoin _ _ (hmem_root w hw)

lemma isGalois_K0 {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ) : IsGalois ℚ (K0 C a j) := by
  have : Polynomial.IsSplittingField ℚ (K0 C a j) (definingPoly C a j) := isSplittingField_K0 hC ha j
  have : Normal ℚ (K0 C a j) := Normal.of_isSplittingField (definingPoly C a j)
  exact {}

/-! ## Section 3 · Complex Conjugation `conjAut` and Generator Extensionality -/

private lemma conj_mem_K0Subfield {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ) {z : ℂ}
    (hz : z ∈ K0Subfield C a j) : starRingEnd ℂ z ∈ K0Subfield C a j := by
  let S : IntermediateField ℚ ℂ := (K0Subfield C a j).comap
    { toRingHom := starRingEnd ℂ
      commutes' := fun q => by simp }
  have hle : K0Subfield C a j ≤ S := by
    unfold K0Subfield
    rw [IntermediateField.adjoin_le_iff]
    intro c hc
    change starRingEnd ℂ c ∈ K0Subfield C a j
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Complex.conj_I]; exact (K0Subfield C a j).neg_mem (i0 C a j).2
    · rw [star_zetaC]; exact (K0Subfield C a j).pow_mem (zeta0 C a j).2 2
    · rw [star_sqrt5C]; exact (s50 C a j).2
    · rw [star_sqrtDeltaC]
      split_ifs
      · exact (sD0 C a j).2
      · exact (K0Subfield C a j).neg_mem (sD0 C a j).2
    · rw [star_betaC]; exact (beta0 C a j).2
    · rw [star_uC hC ha j]
      split_ifs
      · exact (u0 C a j).2
      · exact (K0Subfield C a j).mul_mem ((K0Subfield C a j).pow_mem (beta0 C a j).2 j)
          ((K0Subfield C a j).inv_mem (u0 C a j).2)
  exact hle hz

/-- Complex conjugation restricted to `K0 C a j`. -/
def conjAut {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ) : K0 C a j ≃ₐ[ℚ] K0 C a j where
  toFun y := ⟨starRingEnd ℂ y.1, conj_mem_K0Subfield hC ha j y.2⟩
  invFun y := ⟨starRingEnd ℂ y.1, conj_mem_K0Subfield hC ha j y.2⟩
  left_inv y := Subtype.ext (Complex.conj_conj y.1)
  right_inv y := Subtype.ext (Complex.conj_conj y.1)
  map_mul' x y := Subtype.ext (map_mul (starRingEnd ℂ) x.1 y.1)
  map_add' x y := Subtype.ext (map_add (starRingEnd ℂ) x.1 y.1)
  commutes' q := Subtype.ext (by simp)

lemma conjAut_invol {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ) :
    conjAut hC ha j * conjAut hC ha j = 1 := by
  ext y; exact Complex.conj_conj y.1

lemma conjAut_ne_one {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ) :
    conjAut hC ha j ≠ 1 := fun h => by
  have hi := congrArg (fun g : K0 C a j ≃ₐ[ℚ] K0 C a j => (g (i0 C a j) : ℂ)) h
  change starRingEnd ℂ Complex.I = Complex.I at hi
  rw [Complex.conj_I] at hi
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination -hi
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero h2

lemma algEquiv_ext_gens {C a : ℕ} (_hC : 1 ≤ C) (_ha : 1 ≤ a) {j : ℕ}
    {g₁ g₂ : K0 C a j ≃ₐ[ℚ] K0 C a j}
    (hi : g₁ (i0 C a j) = g₂ (i0 C a j))
    (hζ : g₁ (zeta0 C a j) = g₂ (zeta0 C a j))
    (hs5 : g₁ (s50 C a j) = g₂ (s50 C a j))
    (hsD : g₁ (sD0 C a j) = g₂ (sD0 C a j))
    (hβ : g₁ (beta0 C a j) = g₂ (beta0 C a j))
    (hu : g₁ (u0 C a j) = g₂ (u0 C a j)) : g₁ = g₂ := by
  have htop : IntermediateField.adjoin ℚ
      ({i0 C a j, zeta0 C a j, s50 C a j, sD0 C a j, beta0 C a j, u0 C a j} : Set (K0 C a j)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    let S : IntermediateField ℚ ℂ :=
      (IntermediateField.adjoin ℚ
        ({i0 C a j, zeta0 C a j, s50 C a j, sD0 C a j, beta0 C a j, u0 C a j} : Set (K0 C a j))).map
          (K0Subfield C a j).val
    have hsub : K0Subfield C a j ≤ S := by
      unfold K0Subfield
      rw [IntermediateField.adjoin_le_iff]
      intro c hc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨i0 C a j, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
      · exact ⟨zeta0 C a j, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
      · exact ⟨s50 C a j, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
      · exact ⟨sD0 C a j, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
      · exact ⟨beta0 C a j, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
      · exact ⟨u0 C a j, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
    obtain ⟨z, hz, hzy⟩ := hsub y.2
    rwa [← Subtype.ext hzy]
  have halg : Algebra.adjoin ℚ
      ({i0 C a j, zeta0 C a j, s50 C a j, sD0 C a j, beta0 C a j, u0 C a j} : Set (K0 C a j)) = ⊤ :=
    Algebra.adjoin_eq_top_of_intermediateField (fun a _ => Algebra.IsAlgebraic.isAlgebraic a) htop
  refine AlgEquiv.ext fun y => ?_
  have hy : y ∈ Algebra.adjoin ℚ
      ({i0 C a j, zeta0 C a j, s50 C a j, sD0 C a j, beta0 C a j, u0 C a j} : Set (K0 C a j)) := by
    rw [halg]; trivial
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
  · intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro q; simp
  · intro x y _ _ hx hy; simp only [map_add]; exact congrArg₂ (· + ·) hx hy
  · intro x y _ _ hx hy; simp only [map_mul]; exact congrArg₂ (· * ·) hx hy

/-! ## Section 4 · Abstract Rational-Group Theorem and Proof of `IsRationalGroup Gal(K₀/ℚ)` -/

/-- Schur–Zassenhaus conjugation in `N₃ ⋊ ⟨a⟩`: if `N₃` is normal abelian of exponent dividing `3`,
`a^4 = 1`, `b^4 = 1`, and `a⁻¹ * b ∈ N₃`, then `∃ u ∈ N₃, u⁻¹ * b * u = a`. -/
private lemma conj_in_normal_three {G : Type*} [Group G] (N₃ : Subgroup G) [N₃.Normal]
    (hN3_pow : ∀ x ∈ N₃, x ^ 3 = 1)
    (hN3_comm : ∀ x ∈ N₃, ∀ y ∈ N₃, x * y = y * x)
    {a b : G} (ha4 : a ^ 4 = 1) (hb4 : b ^ 4 = 1) (hab : a⁻¹ * b ∈ N₃) :
    ∃ u ∈ N₃, u⁻¹ * b * u = a := by
  let n : G := a⁻¹ * b
  have hn : n ∈ N₃ := hab
  have hb_eq : b = a * n := by dsimp [n]; group
  let n0 : G := n
  let n1 : G := a⁻¹ * n * a
  let n2 : G := (a ^ 2)⁻¹ * n * a ^ 2
  let n3 : G := (a ^ 3)⁻¹ * n * a ^ 3
  have hn0 : n0 ∈ N₃ := hn
  have hn1 : n1 ∈ N₃ := by
    simpa [n1] using Subgroup.Normal.conj_mem' ‹N₃.Normal› n hn a
  have hn2 : n2 ∈ N₃ := by
    simpa [n2] using Subgroup.Normal.conj_mem' ‹N₃.Normal› n hn (a ^ 2)
  have hn3 : n3 ∈ N₃ := by
    simpa [n3] using Subgroup.Normal.conj_mem' ‹N₃.Normal› n hn (a ^ 3)
  have hprod : n3 * n2 * n1 * n0 = 1 := by
    have hcalc : (a * n) ^ 4 = a ^ 4 * (n3 * n2 * n1 * n0) := by
      dsimp [n0, n1, n2, n3]
      rw [pow_succ, pow_succ, pow_succ, pow_one]; group
    rw [← hb_eq, hb4, ha4, one_mul] at hcalc
    exact hcalc.symm
  let u : G := n1 * n2⁻¹
  have hu : u ∈ N₃ := N₃.mul_mem hn1 (N₃.inv_mem hn2)
  refine ⟨u, hu, ?_⟩
  have ha_inv_u : a⁻¹ * u⁻¹ * a = n3 * n2⁻¹ := by
    have hconj1 : a⁻¹ * n1 * a = n2 := by
      dsimp [n1, n2]; rw [pow_two]; group
    have hconj2 : a⁻¹ * n2 * a = n3 := by
      dsimp [n2, n3]; rw [show a ^ 3 = a ^ 2 * a by group]; group
    have hu_inv : u⁻¹ = n2 * n1⁻¹ := by dsimp [u]; group
    have h1 : a⁻¹ * (n2 * n1⁻¹) * a = (a⁻¹ * n2 * a) * (a⁻¹ * n1 * a)⁻¹ := by group
    rw [hu_inv, h1, hconj1, hconj2]
  have hn2_inv : n2⁻¹ ∈ N₃ := N₃.inv_mem hn2
  have hn2_cube : n2 ^ 3 = 1 := hN3_pow n2 hn2
  have hn2_inv_sq : n2⁻¹ * n2⁻¹ = n2 := by
    have h1 : n2 * (n2 * n2) = 1 := by simpa [pow_three, mul_assoc] using hn2_cube
    calc n2⁻¹ * n2⁻¹ = n2⁻¹ * n2⁻¹ * (n2 * (n2 * n2)) := by rw [h1, mul_one]
      _ = n2 := by group
  have hcancel : (a⁻¹ * u⁻¹ * a) * n0 * u = 1 := by
    rw [ha_inv_u]
    dsimp only [u]
    have hc1 : n2⁻¹ * n0 = n0 * n2⁻¹ := hN3_comm n2⁻¹ hn2_inv n0 hn0
    have hc2 : n2⁻¹ * n1 = n1 * n2⁻¹ := hN3_comm n2⁻¹ hn2_inv n1 hn1
    have hc3 : n0 * n1 = n1 * n0 := hN3_comm n0 hn0 n1 hn1
    calc n3 * n2⁻¹ * n0 * (n1 * n2⁻¹)
        = n3 * (n2⁻¹ * n0) * n1 * n2⁻¹ := by group
      _ = n3 * (n0 * n2⁻¹) * n1 * n2⁻¹ := by rw [hc1]
      _ = n3 * n0 * (n2⁻¹ * n1) * n2⁻¹ := by group
      _ = n3 * n0 * (n1 * n2⁻¹) * n2⁻¹ := by rw [hc2]
      _ = n3 * (n0 * n1) * (n2⁻¹ * n2⁻¹) := by group
      _ = n3 * (n1 * n0) * n2 := by rw [hc3, hn2_inv_sq]
      _ = n3 * n1 * (n0 * n2) := by group
      _ = n3 * n1 * (n2 * n0) := by rw [hN3_comm n0 hn0 n2 hn2]
      _ = n3 * (n1 * n2) * n0 := by group
      _ = n3 * (n2 * n1) * n0 := by rw [hN3_comm n1 hn1 n2 hn2]
      _ = n3 * n2 * n1 * n0 := by group
      _ = 1 := hprod
  calc u⁻¹ * b * u = a * ((a⁻¹ * u⁻¹ * a) * n0 * u) := by rw [hb_eq]; dsimp [n0]; group
    _ = a * 1 := by rw [hcancel]
    _ = a := mul_one a

/-- **Master Rational-Group Theorem for `A245046`:**
Let `G` be a finite group with a normal abelian 3-subgroup `N₃` (`∀ x ∈ N₃, x^3 = 1`) such that:
1. `∀ g : G, g^4 ∈ N₃`,
2. `∃ τ_z : G`, inverting `N₃` and central mod `N₃` (`τ_z * g * τ_z⁻¹ * g⁻¹ ∈ N₃`),
3. `∃ c : G`, acting on `N₃` either as `+1` or as `-1`, and inverting every `g` with `g^2 ∉ N₃`
   mod `N₃` (`c * g * c⁻¹ * g ∈ N₃`).
Then `IsRationalGroup G`. -/
theorem isRationalGroup_of_central_inv_three {G : Type*} [Group G] (N₃ : Subgroup G) [N₃.Normal]
    (hN3_pow : ∀ x ∈ N₃, x ^ 3 = 1)
    (hN3_comm : ∀ x ∈ N₃, ∀ y ∈ N₃, x * y = y * x)
    (hpow4 : ∀ g : G, g ^ 4 ∈ N₃)
    (hτ : ∃ τ : G, (∀ x ∈ N₃, τ * x * τ⁻¹ = x⁻¹) ∧ (∀ g : G, τ * g * τ⁻¹ * g⁻¹ ∈ N₃))
    (hc : ∃ c : G, ((∀ x ∈ N₃, c * x * c⁻¹ = x) ∨ (∀ x ∈ N₃, c * x * c⁻¹ = x⁻¹)) ∧
      (∀ g : G, g ^ 2 ∉ N₃ → c * g * c⁻¹ * g ∈ N₃)) :
    IsRationalGroup G := by
  obtain ⟨τ, hτ_inv, hτ_cent⟩ := hτ
  obtain ⟨c, hc_N3, hc_inv⟩ := hc
  have hpow12 : ∀ g : G, g ^ 12 = 1 := fun g => by
    calc g ^ 12 = (g ^ 4) ^ 3 := by group
      _ = 1 := hN3_pow _ (hpow4 g)
  -- Claim 1: every `g` is conjugate to `g ^ 5`.
  have hconj5 : ∀ g : G, IsConj g (g ^ 5) := by
    intro g
    let g2 : G := g ^ 9
    let g3 : G := g ^ 4
    have hg3 : g3 ∈ N₃ := hpow4 g
    have hg2_4 : g2 ^ 4 = 1 := by
      calc g2 ^ 4 = (g ^ 12) ^ 3 := by dsimp [g2]; group
        _ = 1 := by rw [hpow12 g, one_pow]
    have hb_4 : (τ * g2 * τ⁻¹) ^ 4 = 1 := by
      rw [conj_pow, hg2_4]; group
    have hab : g2⁻¹ * (τ * g2 * τ⁻¹) ∈ N₃ := by
      have h1 : τ * g2 * τ⁻¹ * g2⁻¹ ∈ N₃ := hτ_cent g2
      have h2 : g2⁻¹ * (τ * g2 * τ⁻¹ * g2⁻¹) * g2 ∈ N₃ :=
        Subgroup.Normal.conj_mem' ‹N₃.Normal› _ h1 g2
      simpa [mul_assoc] using h2
    obtain ⟨u, hu, hu_eq⟩ := conj_in_normal_three N₃ hN3_pow hN3_comm hg2_4 hb_4 hab
    rw [isConj_iff]
    refine ⟨u⁻¹ * τ, ?_⟩
    have hg_split : g = g2 * g3 := by
      dsimp [g2, g3]
      calc g = g ^ 12 * g := by rw [hpow12 g, one_mul]
        _ = g ^ 9 * g ^ 4 := by group
    have hg5_eq : g ^ 5 = g2 * g3⁻¹ := by
      dsimp [g2, g3]; group
    have hconj_g2 : (u⁻¹ * τ) * g2 * (u⁻¹ * τ)⁻¹ = g2 := by
      calc (u⁻¹ * τ) * g2 * (u⁻¹ * τ)⁻¹ = u⁻¹ * (τ * g2 * τ⁻¹) * u := by group
        _ = g2 := hu_eq
    have hconj_g3 : (u⁻¹ * τ) * g3 * (u⁻¹ * τ)⁻¹ = g3⁻¹ := by
      calc (u⁻¹ * τ) * g3 * (u⁻¹ * τ)⁻¹ = u⁻¹ * (τ * g3 * τ⁻¹) * u := by group
        _ = u⁻¹ * g3⁻¹ * u := by rw [hτ_inv g3 hg3]
        _ = u⁻¹ * u * g3⁻¹ := by rw [mul_assoc, hN3_comm g3⁻¹ (N₃.inv_mem hg3) u hu, ← mul_assoc]
        _ = g3⁻¹ := by group
    calc (u⁻¹ * τ) * g * (u⁻¹ * τ)⁻¹
        = ((u⁻¹ * τ) * g2 * (u⁻¹ * τ)⁻¹) * ((u⁻¹ * τ) * g3 * (u⁻¹ * τ)⁻¹) := by
            rw [hg_split]; group
      _ = g2 * g3⁻¹ := by rw [hconj_g2, hconj_g3]
      _ = g ^ 5 := hg5_eq.symm
  -- Claim 2: every `g` is conjugate to `g⁻¹`.
  have hconj_inv : ∀ g : G, IsConj g g⁻¹ := by
    intro g
    by_cases hg2 : g ^ 2 ∈ N₃
    · have hg6 : g ^ 6 = 1 := by
        calc g ^ 6 = (g ^ 2) ^ 3 := by group
          _ = 1 := hN3_pow _ hg2
      have h5inv : g ^ 5 = g⁻¹ := by
        symm
        apply inv_eq_of_mul_eq_one_left
        calc g ^ 5 * g = g ^ 6 := by group
          _ = 1 := hg6
      rw [← h5inv]
      exact hconj5 g
    · let g2 : G := g ^ 9
      let g3 : G := g ^ 4
      have hg3 : g3 ∈ N₃ := hpow4 g
      have hg2_4 : (g2⁻¹) ^ 4 = 1 := by
        calc (g2⁻¹) ^ 4 = ((g ^ 12) ^ 3)⁻¹ := by dsimp [g2]; group
          _ = 1 := by rw [hpow12 g, one_pow, inv_one]
      have hb_4 : (c * g2 * c⁻¹) ^ 4 = 1 := by
        rw [conj_pow]
        have hg24 : g2 ^ 4 = 1 := by
          calc g2 ^ 4 = (g ^ 12) ^ 3 := by dsimp [g2]; group
            _ = 1 := by rw [hpow12 g, one_pow]
        rw [hg24]; group
      have hab : (g2⁻¹)⁻¹ * (c * g2 * c⁻¹) ∈ N₃ := by
        rw [inv_inv]
        have hcg : c * g * c⁻¹ * g ∈ N₃ := hc_inv g hg2
        -- In `G / N₃`, `c g c⁻¹ = g⁻¹`, hence `c g^9 c⁻¹ = g^{-9}`, so `g^9 * (c g^9 c⁻¹) ∈ N₃`.
        let q : G →* G ⧸ N₃ := QuotientGroup.mk' N₃
        rw [← QuotientGroup.eq_one_iff]
        have hq_cg : q (c * g * c⁻¹) = (q g)⁻¹ := by
          have h1 : q (c * g * c⁻¹ * g) = 1 := (QuotientGroup.eq_one_iff _).mpr hcg
          rw [map_mul] at h1
          exact eq_inv_of_mul_eq_one_left h1
        have hq_cg9 : q (c * g2 * c⁻¹) = (q g2)⁻¹ := by
          dsimp [g2]
          have : c * g ^ 9 * c⁻¹ = (c * g * c⁻¹) ^ 9 := by rw [conj_pow]
          rw [this, map_pow, hq_cg, map_pow, inv_pow]
        change q (g2 * (c * g2 * c⁻¹)) = 1
        rw [map_mul, hq_cg9, mul_inv_cancel]
      obtain ⟨u, hu, hu_eq⟩ := conj_in_normal_three N₃ hN3_pow hN3_comm hg2_4 hb_4 hab
      have hg_split : g = g2 * g3 := by
        dsimp [g2, g3]
        calc g = g ^ 12 * g := by rw [hpow12 g, one_mul]
          _ = g ^ 9 * g ^ 4 := by group
      have hconj_g2 : (u⁻¹ * c) * g2 * (u⁻¹ * c)⁻¹ = g2⁻¹ := by
        calc (u⁻¹ * c) * g2 * (u⁻¹ * c)⁻¹ = u⁻¹ * (c * g2 * c⁻¹) * u := by group
          _ = g2⁻¹ := hu_eq
      rcases hc_N3 with hc_pos | hc_neg
      · have hconj_g3 : (u⁻¹ * c) * g3 * (u⁻¹ * c)⁻¹ = g3 := by
          calc (u⁻¹ * c) * g3 * (u⁻¹ * c)⁻¹ = u⁻¹ * (c * g3 * c⁻¹) * u := by group
            _ = u⁻¹ * g3 * u := by rw [hc_pos g3 hg3]
            _ = u⁻¹ * u * g3 := by rw [mul_assoc, hN3_comm g3 hg3 u hu, ← mul_assoc]
            _ = g3 := by group
        have h1 : IsConj g (g2⁻¹ * g3) := by
          rw [isConj_iff]
          refine ⟨u⁻¹ * c, ?_⟩
          calc (u⁻¹ * c) * g * (u⁻¹ * c)⁻¹
              = ((u⁻¹ * c) * g2 * (u⁻¹ * c)⁻¹) * ((u⁻¹ * c) * g3 * (u⁻¹ * c)⁻¹) := by
                  rw [hg_split]; group
            _ = g2⁻¹ * g3 := by rw [hconj_g2, hconj_g3]
        have h2 : (g2⁻¹ * g3) ^ 5 = g⁻¹ := by
          dsimp [g2, g3]
          have hpow12' := hpow12 g
          have hstep : ((g ^ 9)⁻¹ * g ^ 4) ^ 5 = (g ^ 12)⁻¹ ^ 2 * g⁻¹ := by group
          rw [hstep, hpow12', inv_one, one_pow, one_mul]
        exact h1.trans (h2 ▸ hconj5 (g2⁻¹ * g3))
      · have hconj_g3 : (u⁻¹ * c) * g3 * (u⁻¹ * c)⁻¹ = g3⁻¹ := by
          calc (u⁻¹ * c) * g3 * (u⁻¹ * c)⁻¹ = u⁻¹ * (c * g3 * c⁻¹) * u := by group
            _ = u⁻¹ * g3⁻¹ * u := by rw [hc_neg g3 hg3]
            _ = u⁻¹ * u * g3⁻¹ := by rw [mul_assoc, hN3_comm g3⁻¹ (N₃.inv_mem hg3) u hu, ← mul_assoc]
            _ = g3⁻¹ := by group
        rw [isConj_iff]
        refine ⟨u⁻¹ * c, ?_⟩
        have hginv : g2⁻¹ * g3⁻¹ = g⁻¹ := by
          dsimp [g2, g3]
          calc (g ^ 9)⁻¹ * (g ^ 4)⁻¹ = (g ^ 12)⁻¹ * g⁻¹ := by group
            _ = g⁻¹ := by rw [hpow12 g, inv_one, one_mul]
        calc (u⁻¹ * c) * g * (u⁻¹ * c)⁻¹
            = ((u⁻¹ * c) * g2 * (u⁻¹ * c)⁻¹) * ((u⁻¹ * c) * g3 * (u⁻¹ * c)⁻¹) := by
                rw [hg_split]; group
          _ = g2⁻¹ * g3⁻¹ := by rw [hconj_g2, hconj_g3]
          _ = g⁻¹ := hginv
  -- Combine Claims 1 & 2 for any `k` coprime to `orderOf g` (`orderOf g ∣ 12`)!
  intro g k hcop
  have hdvd12 : orderOf g ∣ 12 := orderOf_dvd_of_pow_eq_one (hpow12 g)
  have hord_pos : 0 < orderOf g := Nat.pos_of_dvd_of_pos hdvd12 (by decide)
  have hpow_mod : g ^ k = g ^ (k % orderOf g) := by
    conv_lhs => rw [← Nat.div_add_mod k (orderOf g)]
    rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
  rw [hpow_mod]
  set r := k % orderOf g
  have hr_cop : Nat.Coprime r (orderOf g) := by
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop
  have hord_cases : orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨
      orderOf g = 4 ∨ orderOf g = 6 ∨ orderOf g = 12 := by
    have hle : orderOf g ≤ 12 := Nat.le_of_dvd (by decide) hdvd12
    interval_cases h : orderOf g <;> simp_all
  have hr_lt : r < orderOf g := Nat.mod_lt k hord_pos
  have hpow_inv : g ^ (orderOf g - 1) = g⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel hord_pos, pow_orderOf_eq_one]
  rcases hord_cases with h1 | h2 | h3 | h4 | h6 | h12
  · have hr0 : r = 0 := by omega
    rw [hr0, pow_zero]
    have hg1 : g = 1 := orderOf_eq_one_iff.mp h1
    rw [hg1]
  · have hr1 : r = 1 := by
      have : r = 0 ∨ r = 1 := by omega
      rcases this with r0 | r1
      · exfalso; rw [r0, h2] at hr_cop; norm_num at hr_cop
      · exact r1
    rw [hr1, pow_one]
  · have : r = 1 ∨ r = 2 := by
      by_contra h
      have hr0 : r = 0 := by omega
      rw [hr0, h3] at hr_cop; norm_num at hr_cop
    rcases this with r1 | r2
    · rw [r1, pow_one]
    · rw [r2, show (2 : ℕ) = orderOf g - 1 by omega, hpow_inv]; exact hconj_inv g
  · have : r = 1 ∨ r = 3 := by
      have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hcases with r0 | r1 | r2 | r3
      · exfalso; rw [r0, h4] at hr_cop; norm_num at hr_cop
      · exact Or.inl r1
      · exfalso; rw [r2, h4] at hr_cop; norm_num at hr_cop
      · exact Or.inr r3
    rcases this with r1 | r3
    · rw [r1, pow_one]
    · rw [r3, show (3 : ℕ) = orderOf g - 1 by omega, hpow_inv]; exact hconj_inv g
  · have : r = 1 ∨ r = 5 := by
      have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
      rcases hcases with r0 | r1 | r2 | r3 | r4 | r5
      · exfalso; rw [r0, h6] at hr_cop; norm_num at hr_cop
      · exact Or.inl r1
      · exfalso; rw [r2, h6] at hr_cop; norm_num at hr_cop
      · exfalso; rw [r3, h6] at hr_cop; norm_num at hr_cop
      · exfalso; rw [r4, h6] at hr_cop; norm_num at hr_cop
      · exact Or.inr r5
    rcases this with r1 | r5
    · rw [r1, pow_one]
    · rw [r5, show (5 : ℕ) = orderOf g - 1 by omega, hpow_inv]; exact hconj_inv g
  · have : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11 := by
      have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨
          r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
      rcases hcases with r0 | r1 | r2 | r3 | r4 | r5 | r6 | r7 | r8 | r9 | r10 | r11
      · exfalso; rw [r0, h12] at hr_cop; norm_num at hr_cop
      · exact Or.inl r1
      · exfalso; rw [r2, h12] at hr_cop; norm_num at hr_cop
      · exfalso; rw [r3, h12] at hr_cop; norm_num at hr_cop
      · exfalso; rw [r4, h12] at hr_cop; norm_num at hr_cop
      · exact Or.inr (Or.inl r5)
      · exfalso; rw [r6, h12] at hr_cop; norm_num at hr_cop
      · exact Or.inr (Or.inr (Or.inl r7))
      · exfalso; rw [r8, h12] at hr_cop; norm_num at hr_cop
      · exfalso; rw [r9, h12] at hr_cop; norm_num at hr_cop
      · exfalso; rw [r10, h12] at hr_cop; norm_num at hr_cop
      · exact Or.inr (Or.inr (Or.inr r11))
    rcases this with r1 | r5 | r7 | r11
    · rw [r1, pow_one]
    · rw [r5]; exact hconj5 g
    · rw [r7]
      have h7eq : (g ^ 5)⁻¹ = g ^ 7 := by
        apply inv_eq_of_mul_eq_one_right
        calc g ^ 5 * g ^ 7 = g ^ 12 := by group
          _ = 1 := hpow12 g
      rw [← h7eq]
      exact (hconj5 g).trans (hconj_inv (g ^ 5))
    · rw [r11, show (11 : ℕ) = orderOf g - 1 by omega, hpow_inv]; exact hconj_inv g

/-! ### Quadratic-Extension Square-Class Helpers and Automorphism Lifting -/

/-- Generic quadratic lifting: for any normal extension `K / ℚ`, subfield `F ≤ K`, and `α ∈ K`
with `α ^ 2 ∈ F` and `α ∉ F`, there exists `γ : K ≃ₐ[ℚ] K` fixing `F` and negating `α`. -/
lemma exists_aut_neg_over_subfield {K : Type*} [Field K] [Algebra ℚ K] [Normal ℚ K]
    (F : IntermediateField ℚ K) {α : K} (hsq : α ^ 2 ∈ F) (hnot : α ∉ F) :
    ∃ γ : K ≃ₐ[ℚ] K, (∀ x ∈ F, γ x = x) ∧ γ α = -α := by
  let dF : F := ⟨α ^ 2, hsq⟩
  let pF : F[X] := Polynomial.X ^ 2 - Polynomial.C dF
  have hpF_deg : pF.natDegree = 2 := by dsimp [pF]; compute_degree!
  have hpF_monic : pF.Monic := by dsimp [pF]; monicity!
  have hirr : Irreducible pF := by
    rw [irreducible_iff]
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    · have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hpF_monic.ne_zero hab
      have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hpF_monic.ne_zero hab
      have hdeg := Polynomial.natDegree_mul ha0 hb0
      rw [← hab, hpF_deg] at hdeg
      by_cases ha : a.natDegree = 0
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h =>
          ha0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h, map_zero]))
      · by_cases hb : b.natDegree = 0
        · right
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h =>
            hb0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h, map_zero]))
        · exfalso
          have ha1 : a.natDegree = 1 := by omega
          let r : F := -(a.coeff 0) / a.leadingCoeff
          have hlc : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
          have ha_eq : a = Polynomial.C a.leadingCoeff * Polynomial.X + Polynomial.C (a.coeff 0) :=
            Polynomial.eq_X_add_C_of_natDegree_le_one ha1.le |> fun h => by
              rw [Polynomial.leadingCoeff, ha1]; exact h
          have har : a.eval r = 0 := by rw [ha_eq]; simp [r]; field_simp [hlc]; ring
          have hpr : pF.eval r = 0 := by rw [hab, Polynomial.eval_mul, har, zero_mul]
          dsimp [pF] at hpr
          simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C, sub_eq_zero] at hpr
          have hKsq : (r : K) ^ 2 = α ^ 2 := by
            have := congrArg Subtype.val hpr
            simpa [dF] using this
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hKsq with h1 | h2
          · exact hnot (h1 ▸ r.2)
          · have hneg : α = (-r : F) := by simp [h2]
            exact hnot (hneg ▸ (-r).2)
  have : Fact (Irreducible pF) := ⟨hirr⟩
  have : Normal F K := Normal.tower_top_of_normal ℚ F K
  let i₁ : AdjoinRoot pF →ₐ[F] K :=
    AdjoinRoot.liftAlgHom pF (Algebra.ofId F K) α (by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      change α ^ 2 - (dF : K) = 0; simp [dF])
  let i₂ : AdjoinRoot pF →ₐ[F] K :=
    AdjoinRoot.liftAlgHom pF (Algebra.ofId F K) (-α) (by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      change (-α) ^ 2 - (dF : K) = 0; simp [dF])
  let _ : Algebra (AdjoinRoot pF) K := i₁.toRingHom.toAlgebra
  have : IsScalarTower F (AdjoinRoot pF) K :=
    IsScalarTower.of_algebraMap_eq fun x => (i₁.commutes x).symm
  let γF : K ≃ₐ[F] K := AlgEquiv.ofBijective (i₂.liftNormal K)
    (AlgHom.normal_bijective F K K (i₂.liftNormal K))
  refine ⟨γF.restrictScalars ℚ, ?_, ?_⟩
  · intro x hx
    exact γF.commutes ⟨x, hx⟩
  · have h1 : algebraMap (AdjoinRoot pF) K (AdjoinRoot.root pF) = α :=
      AdjoinRoot.liftAlgHom_root pF _ _ _
    have h2 : i₂ (AdjoinRoot.root pF) = -α := AdjoinRoot.liftAlgHom_root pF _ _ _
    calc (γF.restrictScalars ℚ) α
        = (i₂.liftNormal K) (algebraMap (AdjoinRoot pF) K (AdjoinRoot.root pF)) := by rw [h1]; rfl
      _ = algebraMap K K (i₂ (AdjoinRoot.root pF)) :=
          AlgHom.liftNormal_commutes i₂ K (AdjoinRoot.root pF)
      _ = -α := by rw [h2]; rfl

/-- Quadratic extension carrier `{a + b α | a, b ∈ F}` as an `IntermediateField ℚ K`
(avoiding `IntermediateField F K` tower diamonds). -/
private def quadExtend {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (F : IntermediateField ℚ K) {α : K} (hsq : α ^ 2 ∈ F) : IntermediateField ℚ K where
  carrier := {y : K | ∃ a b : F, y = (a : K) + (b : K) * α}
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    let d : F := ⟨α ^ 2, hsq⟩
    refine ⟨a₁ * a₂ + b₁ * b₂ * d, a₁ * b₂ + b₁ * a₂, ?_⟩
    have hd : (d : K) = α ^ 2 := rfl
    push_cast; rw [hd]; ring
  one_mem' := ⟨1, 0, by simp⟩
  inv_mem' := by
    rintro y ⟨a, b, rfl⟩
    by_cases hy : (a : K) + (b : K) * α = 0
    · rw [hy, inv_zero]; exact ⟨0, 0, by simp⟩
    · let d : F := ⟨α ^ 2, hsq⟩
      have hd : (d : K) = α ^ 2 := rfl
      by_cases hnorm : (a : K) ^ 2 - (b : K) ^ 2 * α ^ 2 = 0
      · have hsub : (a : K) - (b : K) * α = 0 := by
          have hprod : ((a : K) + (b : K) * α) * ((a : K) - (b : K) * α) = 0 := by
            linear_combination hnorm
          exact (mul_eq_zero.mp hprod).resolve_left hy
        have ha_eq : (a : K) = (b : K) * α := sub_eq_zero.mp hsub
        refine ⟨(2 * a)⁻¹, 0, ?_⟩
        have hy2 : (a : K) + (b : K) * α = 2 * (a : K) := by rw [← ha_eq]; ring
        have hcoe : (((2 * a)⁻¹ : F) : K) = (2 * (a : K))⁻¹ := by
          change F.val (2 * a)⁻¹ = _
          rw [map_inv₀, map_mul, map_ofNat]; rfl
        rw [hy2, hcoe, ZeroMemClass.coe_zero, zero_mul, add_zero]
      · let nm : F := a ^ 2 - b ^ 2 * d
        refine ⟨a / nm, -b / nm, ?_⟩
        have hnm_eq : (nm : K) = (a : K) ^ 2 - (b : K) ^ 2 * α ^ 2 := by simp [nm, hd]
        push_cast
        rw [hnm_eq]
        field_simp [hy, hnorm]
        ring
  algebraMap_mem' := fun q => ⟨algebraMap ℚ F q, 0, by simp⟩

private lemma sq_in_quad_step {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (F : IntermediateField ℚ K) {α : K} (hsq : α ^ 2 ∈ F) {c : F}
    {w : K} (hw : w ∈ quadExtend F hsq) (hw2 : w ^ 2 = (c : K)) :
    (∃ x : F, x ^ 2 = c) ∨ (∃ x : F, (⟨α ^ 2, hsq⟩ : F) * x ^ 2 = c) ∨ α ∈ F := by
  obtain ⟨a, b, rfl⟩ := hw
  by_cases hb : b = 0
  · left
    refine ⟨a, Subtype.ext ?_⟩
    rw [hb, ZeroMemClass.coe_zero, zero_mul, add_zero] at hw2
    simpa using hw2
  · by_cases ha : a = 0
    · right; left
      refine ⟨b, Subtype.ext ?_⟩
      rw [ha, ZeroMemClass.coe_zero, zero_add, mul_pow] at hw2
      simpa [mul_comm] using hw2
    · right; right
      have h2ab : (2 * (a : K) * (b : K)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast ha)) (by exact_mod_cast hb)
      have hlin : 2 * (a : K) * (b : K) * α = (c : K) - (a : K) ^ 2 - (b : K) ^ 2 * α ^ 2 := by
        linear_combination hw2
      have hα_eq : α = (((c - a ^ 2 - b ^ 2 * ⟨α ^ 2, hsq⟩) / (2 * a * b) : F) : K) := by
        push_cast
        change α = ((c : K) - (a : K) ^ 2 - (b : K) ^ 2 * α ^ 2) / (2 * (a : K) * (b : K))
        rw [← hlin, mul_div_cancel_left₀ _ h2ab]
      rw [hα_eq]
      exact ((c - a ^ 2 - b ^ 2 * ⟨α ^ 2, hsq⟩) / (2 * a * b) : F).2

/-- Rational square-class exclusion helper: no rational square equals `-1, 3, -3, 5, -5, 15, -15`. -/
private lemma rat_sq_ne_small {d : ℤ}
    (hd : d = -1 ∨ d = 3 ∨ d = -3 ∨ d = 5 ∨ d = -5 ∨ d = 15 ∨ d = -15) (q : ℚ) :
    q ^ 2 ≠ (d : ℚ) := by
  intro hq
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · push_cast at hq; linarith [sq_nonneg q]
  · push_cast at hq
    have h1 : (q.num : ℚ) ^ 2 = 3 * (q.den : ℚ) ^ 2 := by
      have := congrArg (· * (q.den : ℚ) ^ 2) hq
      rw [← mul_pow, Rat.mul_den_eq_num] at this; linarith
    have hint : q.num.natAbs ^ 2 = 3 * q.den ^ 2 := by
      have hZ : q.num ^ 2 = 3 * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
      have := congrArg Int.natAbs hZ
      rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow] at this; exact this
    have h3n : 3 ∣ q.num.natAbs := (Nat.Prime.dvd_of_dvd_pow (n := 2) (by decide) ⟨q.den ^ 2, hint⟩)
    rcases h3n with ⟨m, hm⟩
    have h3d : 3 ∣ q.den :=
      Nat.Prime.dvd_of_dvd_pow (n := 2) (by decide) ⟨m ^ 2, by rw [hm] at hint; linarith⟩
    exact absurd (Nat.dvd_gcd ⟨m, hm⟩ h3d) (by rw [q.reduced]; decide)
  · push_cast at hq; linarith [sq_nonneg q]
  · push_cast at hq
    have h1 : (q.num : ℚ) ^ 2 = 5 * (q.den : ℚ) ^ 2 := by
      have := congrArg (· * (q.den : ℚ) ^ 2) hq
      rw [← mul_pow, Rat.mul_den_eq_num] at this; linarith
    have hint : q.num.natAbs ^ 2 = 5 * q.den ^ 2 := by
      have hZ : q.num ^ 2 = 5 * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
      have := congrArg Int.natAbs hZ
      rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow] at this; exact this
    have h5n : 5 ∣ q.num.natAbs := (Nat.Prime.dvd_of_dvd_pow (n := 2) (by decide) ⟨q.den ^ 2, hint⟩)
    rcases h5n with ⟨m, hm⟩
    have h5d : 5 ∣ q.den :=
      Nat.Prime.dvd_of_dvd_pow (n := 2) (by decide) ⟨m ^ 2, by rw [hm] at hint; linarith⟩
    exact absurd (Nat.dvd_gcd ⟨m, hm⟩ h5d) (by rw [q.reduced]; decide)
  · push_cast at hq; linarith [sq_nonneg q]
  · push_cast at hq
    have h1 : (q.num : ℚ) ^ 2 = 15 * (q.den : ℚ) ^ 2 := by
      have := congrArg (· * (q.den : ℚ) ^ 2) hq
      rw [← mul_pow, Rat.mul_den_eq_num] at this; linarith
    have hint : q.num.natAbs ^ 2 = 15 * q.den ^ 2 := by
      have hZ : q.num ^ 2 = 15 * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
      have := congrArg Int.natAbs hZ
      rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow] at this; exact this
    have h3n : 3 ∣ q.num.natAbs :=
      Nat.Prime.dvd_of_dvd_pow (n := 2) (by decide) ⟨5 * q.den ^ 2, by linarith⟩
    rcases h3n with ⟨m, hm⟩
    have h3d : 3 ∣ q.den := Nat.Prime.dvd_of_dvd_pow (n := 2) (by decide) (by
      have h3m : 3 * m ^ 2 = 5 * q.den ^ 2 := by rw [hm] at hint; linarith
      have hdvd : 3 ∣ 5 * q.den ^ 2 := ⟨m ^ 2, h3m.symm⟩
      exact (Nat.Prime.dvd_mul (by decide)).mp hdvd |>.resolve_left (by decide))
    exact absurd (Nat.dvd_gcd ⟨m, hm⟩ h3d) (by rw [q.reduced]; decide)
  · push_cast at hq; linarith [sq_nonneg q]

/-- Generic 3-step quadratic square-class lemma: if `w ∈ ℚ(α₁, α₂, α₃)` with `α_k² = d_k ∈ ℚ`
satisfies `w² = c ∈ ℚ \ {0}`, then `c` is a rational square times a product of a subset of `{d₁, d₂, d₃}`. -/
private lemma sq_in_triple_quad {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    {α₁ α₂ α₃ w : K} {d₁ d₂ d₃ c : ℚ}
    (h1 : α₁ ^ 2 = algebraMap ℚ K d₁) (h2 : α₂ ^ 2 = algebraMap ℚ K d₂)
    (h3 : α₃ ^ 2 = algebraMap ℚ K d₃) (_hc : c ≠ 0)
    (_hd1 : d₁ ≠ 0) (hd2 : d₂ ≠ 0) (hd3 : d₃ ≠ 0)
    (hw : w ∈ IntermediateField.adjoin ℚ ({α₁, α₂, α₃} : Set K))
    (hw2 : w ^ 2 = algebraMap ℚ K c) :
    ∃ (e₁ e₂ e₃ : Bool) (q : ℚ),
      (if e₁ then d₁ else 1) * (if e₂ then d₂ else 1) * (if e₃ then d₃ else 1) * q ^ 2 = c := by
  -- Helper for 1 step over `ℚ`:
  have step1 : ∀ {β y : K} {d c₀ : ℚ}, β ^ 2 = algebraMap ℚ K d →
      y ∈ IntermediateField.adjoin ℚ ({β} : Set K) → y ^ 2 = algebraMap ℚ K c₀ →
      ∃ (e : Bool) (q : ℚ), (if e then d else 1) * q ^ 2 = c₀ := by
    intro β y d c₀ hβ hy hy2
    let F0 : IntermediateField ℚ K := ⊥
    have hsq0 : β ^ 2 ∈ F0 := by rw [hβ]; exact F0.algebraMap_mem d
    have hy' : y ∈ quadExtend F0 hsq0 := by
      have hle : IntermediateField.adjoin ℚ ({β} : Set K) ≤ quadExtend F0 hsq0 := by
        rw [IntermediateField.adjoin_le_iff]
        intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact ⟨0, 1, by simp⟩
      exact hle hy
    have hres := sq_in_quad_step F0 hsq0 (c := ⟨algebraMap ℚ K c₀, F0.algebraMap_mem c₀⟩) hy' hy2
    rcases hres with ⟨⟨x, hx⟩, hx2⟩ | ⟨⟨x, hx⟩, hx2⟩ | hβ0
    · obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
      refine ⟨false, q, ?_⟩
      have hK : algebraMap ℚ K (q ^ 2) = algebraMap ℚ K c₀ := by
        simpa [map_pow] using congrArg Subtype.val hx2
      simpa using (algebraMap ℚ K).injective hK
    · obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
      refine ⟨true, q, ?_⟩
      have hK : algebraMap ℚ K (d * q ^ 2) = algebraMap ℚ K c₀ := by
        simpa [map_mul, map_pow, hβ] using congrArg Subtype.val hx2
      simpa using (algebraMap ℚ K).injective hK
    · have hy_bot : y ∈ F0 := by
        have hle : IntermediateField.adjoin ℚ ({β} : Set K) ≤ F0 := by
          rw [IntermediateField.adjoin_le_iff]; intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hβ0
        exact hle hy
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hy_bot
      refine ⟨false, q, ?_⟩
      have hK : algebraMap ℚ K (q ^ 2) = algebraMap ℚ K c₀ := by simpa [map_pow] using hy2
      simpa using (algebraMap ℚ K).injective hK
  -- Helper for 2 steps over `ℚ`:
  have step2 : ∀ {β₁ β₂ y : K} {a₁ a₂ c₀ : ℚ}, β₁ ^ 2 = algebraMap ℚ K a₁ →
      β₂ ^ 2 = algebraMap ℚ K a₂ → a₂ ≠ 0 →
      y ∈ IntermediateField.adjoin ℚ ({β₁, β₂} : Set K) → y ^ 2 = algebraMap ℚ K c₀ →
      ∃ (e₁ e₂ : Bool) (q : ℚ), (if e₁ then a₁ else 1) * (if e₂ then a₂ else 1) * q ^ 2 = c₀ := by
    intro β₁ β₂ y a₁ a₂ c₀ hβ₁ hβ₂ ha₂ hy hy2
    let F1 : IntermediateField ℚ K := IntermediateField.adjoin ℚ ({β₁} : Set K)
    have hsq1 : β₂ ^ 2 ∈ F1 := by rw [hβ₂]; exact F1.algebraMap_mem a₂
    have hy' : y ∈ quadExtend F1 hsq1 := by
      have hle : IntermediateField.adjoin ℚ ({β₁, β₂} : Set K) ≤ quadExtend F1 hsq1 := by
        rw [IntermediateField.adjoin_le_iff]
        intro x hx; rcases hx with rfl | rfl
        · exact ⟨⟨x, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩, 0, by simp⟩
        · exact ⟨0, 1, by simp⟩
      exact hle hy
    have hres := sq_in_quad_step F1 hsq1 (c := ⟨algebraMap ℚ K c₀, F1.algebraMap_mem c₀⟩) hy' hy2
    rcases hres with ⟨⟨x, hx⟩, hx2⟩ | ⟨⟨x, hx⟩, hx2⟩ | hβ₂F1
    · have hxK : x ^ 2 = algebraMap ℚ K c₀ := congrArg Subtype.val hx2
      obtain ⟨e₁, q, hq⟩ := step1 hβ₁ hx hxK
      exact ⟨e₁, false, q, by simpa using hq⟩
    · have hxK : x ^ 2 = algebraMap ℚ K (c₀ / a₂) := by
        have hK : algebraMap ℚ K a₂ * x ^ 2 = algebraMap ℚ K c₀ := by
          simpa [hβ₂] using congrArg Subtype.val hx2
        rw [map_div₀]
        have ha₂K : algebraMap ℚ K a₂ ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr ha₂
        rw [eq_div_iff ha₂K, mul_comm]; exact hK
      obtain ⟨e₁, q, hq⟩ := step1 hβ₁ hx hxK
      refine ⟨e₁, true, q, ?_⟩
      have h1 := congrArg (· * a₂) hq
      rw [div_mul_cancel₀ _ ha₂] at h1
      simp only [↓reduceIte]; linear_combination h1
    · have hyF1 : y ∈ F1 := by
        have hle : IntermediateField.adjoin ℚ ({β₁, β₂} : Set K) ≤ F1 := by
          rw [IntermediateField.adjoin_le_iff]
          intro x hx; rcases hx with rfl | rfl
          · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
          · exact hβ₂F1
        exact hle hy
      obtain ⟨e₁, q, hq⟩ := step1 hβ₁ hyF1 hy2
      exact ⟨e₁, false, q, by simpa using hq⟩
  -- Now 3rd step:
  let F2 : IntermediateField ℚ K := IntermediateField.adjoin ℚ ({α₁, α₂} : Set K)
  have hsq2 : α₃ ^ 2 ∈ F2 := by rw [h3]; exact F2.algebraMap_mem d₃
  have hw' : w ∈ quadExtend F2 hsq2 := by
    have hle : IntermediateField.adjoin ℚ ({α₁, α₂, α₃} : Set K) ≤ quadExtend F2 hsq2 := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx; rcases hx with rfl | rfl | rfl
      · exact ⟨⟨x, IntermediateField.subset_adjoin ℚ _ (by simp)⟩, 0, by simp⟩
      · exact ⟨⟨x, IntermediateField.subset_adjoin ℚ _ (by simp)⟩, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    exact hle hw
  have hres := sq_in_quad_step F2 hsq2 (c := ⟨algebraMap ℚ K c, F2.algebraMap_mem c⟩) hw' hw2
  rcases hres with ⟨⟨x, hx⟩, hx2⟩ | ⟨⟨x, hx⟩, hx2⟩ | hα₃F2
  · have hxK : x ^ 2 = algebraMap ℚ K c := congrArg Subtype.val hx2
    obtain ⟨e₁, e₂, q, hq⟩ := step2 h1 h2 hd2 hx hxK
    exact ⟨e₁, e₂, false, q, by simpa using hq⟩
  · have hxK : x ^ 2 = algebraMap ℚ K (c / d₃) := by
      have hK : algebraMap ℚ K d₃ * x ^ 2 = algebraMap ℚ K c := by
        simpa [h3] using congrArg Subtype.val hx2
      rw [map_div₀]
      have hd₃K : algebraMap ℚ K d₃ ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hd3
      rw [eq_div_iff hd₃K, mul_comm]; exact hK
    obtain ⟨e₁, e₂, q, hq⟩ := step2 h1 h2 hd2 hx hxK
    refine ⟨e₁, e₂, true, q, ?_⟩
    have h1 := congrArg (· * d₃) hq
    rw [div_mul_cancel₀ _ hd3] at h1
    simp only [↓reduceIte]; linear_combination h1
  · have hwF2 : w ∈ F2 := by
      have hle : IntermediateField.adjoin ℚ ({α₁, α₂, α₃} : Set K) ≤ F2 := by
        rw [IntermediateField.adjoin_le_iff]
        intro x hx; rcases hx with rfl | rfl | rfl
        · exact IntermediateField.subset_adjoin ℚ _ (by simp)
        · exact IntermediateField.subset_adjoin ℚ _ (by simp)
        · exact hα₃F2
      exact hle hw
    obtain ⟨e₁, e₂, q, hq⟩ := step2 h1 h2 hd2 hwF2 hw2
    exact ⟨e₁, e₂, false, q, by simpa using hq⟩

private lemma aut_i0_cases {C a j : ℕ} (g : K0 C a j ≃ₐ[ℚ] K0 C a j) :
    g (i0 C a j) = i0 C a j ∨ g (i0 C a j) = -i0 C a j :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, i0_sq, map_neg, map_one])

private lemma aut_zeta0_cases {C a j : ℕ} (g : K0 C a j ≃ₐ[ℚ] K0 C a j) :
    g (zeta0 C a j) = zeta0 C a j ∨ g (zeta0 C a j) = zeta0 C a j ^ 2 := by
  have h : (g (zeta0 C a j) - zeta0 C a j) * (g (zeta0 C a j) - zeta0 C a j ^ 2) = 0 := by
    have hg : g (zeta0 C a j) ^ 2 + g (zeta0 C a j) + 1 = 0 := by
      have := congrArg g (zeta0_sq_add C a j); simpa using this
    linear_combination hg - g (zeta0 C a j) * zeta0_sq_add C a j + zeta0_cube C a j
  rcases mul_eq_zero.mp h with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (sub_eq_zero.mp h2)

private lemma aut_s50_cases {C a j : ℕ} (g : K0 C a j ≃ₐ[ℚ] K0 C a j) :
    g (s50 C a j) = s50 C a j ∨ g (s50 C a j) = -s50 C a j :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, s50_sq, map_ofNat])

private lemma aut_sD0_cases {C a j : ℕ} (g : K0 C a j ≃ₐ[ℚ] K0 C a j) :
    g (sD0 C a j) = sD0 C a j ∨ g (sD0 C a j) = -sD0 C a j :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, sD0_sq, map_intCast])

private lemma cube_eq_one_cases {C a j : ℕ} {w : K0 C a j} (hw : w ^ 3 = 1) :
    w = 1 ∨ w = zeta0 C a j ∨ w = zeta0 C a j ^ 2 := by
  have hfac : (w - 1) * (w - zeta0 C a j) * (w - zeta0 C a j ^ 2) = 0 := by
    have hq : (w - zeta0 C a j) * (w - zeta0 C a j ^ 2) = w ^ 2 + w + 1 := by
      linear_combination -w * zeta0_sq_add C a j + zeta0_cube C a j
    rw [mul_assoc, hq]; linear_combination hw
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

private lemma pow_six_eq_one_cases {C a j : ℕ} {w : K0 C a j} (hw : w ^ 6 = 1) :
    ∃ (e : K0 C a j) (z : K0 C a j), (e = 1 ∨ e = -1) ∧ z ^ 3 = 1 ∧ w = e * z := by
  have hsq : (w ^ 3) ^ 2 = 1 := by linear_combination hw
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exact ⟨1, w, Or.inl rfl, h1, by ring⟩
  · exact ⟨-1, -w, Or.inr rfl, by linear_combination -hm1, by ring⟩

/-- Auxiliary automorphism `γ_5 : K0 C a j ≃ₐ[ℚ] K0 C a j` with `γ_5(√5) = -√5` (exists always!). -/
theorem exists_aut_neg_s50 {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ) :
    ∃ γ : K0 C a j ≃ₐ[ℚ] K0 C a j, γ (s50 C a j) = -s50 C a j := by
  have : Polynomial.IsSplittingField ℚ (K0 C a j) (definingPoly C a j) := isSplittingField_K0 hC ha j
  have : Normal ℚ (K0 C a j) := Normal.of_isSplittingField (definingPoly C a j)
  have hsq : s50 C a j ^ 2 ∈ (⊥ : IntermediateField ℚ (K0 C a j)) := by
    rw [s50_sq]; exact (⊥ : IntermediateField ℚ (K0 C a j)).algebraMap_mem 5
  have hnot : s50 C a j ∉ (⊥ : IntermediateField ℚ (K0 C a j)) := by
    intro hm
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hm
    have hq2 : (algebraMap ℚ (K0 C a j)) (q ^ 2) = (algebraMap ℚ (K0 C a j)) 5 := by
      rw [map_pow, hq, s50_sq]; simp
    exact rat_sq_ne_small (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) q ((algebraMap ℚ (K0 C a j)).injective hq2)
  obtain ⟨γ, _, hγ⟩ := exists_aut_neg_over_subfield ⊥ hsq hnot
  exact ⟨γ, hγ⟩

set_option maxHeartbeats 800000 in
/-- **Unconditional `IsRationalGroup Gal(K0 C a j / ℚ)`** whenever `j` is even OR
`5 C² ≠ 4 a² + 5 m²` for all `m : ℕ` (covering 100% of even `j`, 100% of `4 a² > 5 C²`,
and every odd `j` with `Δ ≠ 5 m²`). -/
theorem isRationalGroup_K0 {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ)
    (hnotRow4 : j % 2 = 0 ∨ ∀ m : ℕ, 5 * C ^ 2 ≠ 4 * a ^ 2 + 5 * m ^ 2) :
    IsRationalGroup (K0 C a j ≃ₐ[ℚ] K0 C a j) := by
  have : Polynomial.IsSplittingField ℚ (K0 C a j) (definingPoly C a j) := isSplittingField_K0 hC ha j
  have : Normal ℚ (K0 C a j) := Normal.of_isSplittingField (definingPoly C a j)
  -- Define `Fbase = ℚ(i, ζ₃, √5, √Δ, y)` where `y = u³` (`y² = x`), and `N₃ = Fbase.fixingSubgroup`.
  let y0 : K0 C a j := u0 C a j ^ 3
  have hy0_sq : y0 ^ 2 = x0 C a j := by dsimp [y0]; rw [← pow_mul, u0_pow_six hC ha j]
  have hy0_ne : y0 ≠ 0 := pow_ne_zero 3 (u0_ne_zero hC ha j)
  let Fbase : IntermediateField ℚ (K0 C a j) :=
    IntermediateField.adjoin ℚ ({i0 C a j, zeta0 C a j, s50 C a j, sD0 C a j, y0} : Set (K0 C a j))
  let N₃ : Subgroup (K0 C a j ≃ₐ[ℚ] K0 C a j) := Fbase.fixingSubgroup
  have hmemN3 : ∀ h : K0 C a j ≃ₐ[ℚ] K0 C a j,
      h ∈ N₃ ↔ h (i0 C a j) = i0 C a j ∧ h (zeta0 C a j) = zeta0 C a j ∧
        h (s50 C a j) = s50 C a j ∧ h (sD0 C a j) = sD0 C a j ∧ h y0 = y0 := by
    intro h
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hh
      exact ⟨hh _ (IntermediateField.subset_adjoin _ _ (by simp)),
             hh _ (IntermediateField.subset_adjoin _ _ (by simp)),
             hh _ (IntermediateField.subset_adjoin _ _ (by simp)),
             hh _ (IntermediateField.subset_adjoin _ _ (by simp)),
             hh _ (IntermediateField.subset_adjoin _ _ (by simp))⟩
    · rintro ⟨hi, hζ, hs5, hsD, hy⟩ z hz
      have halg : Algebra.adjoin ℚ ({i0 C a j, zeta0 C a j, s50 C a j, sD0 C a j, y0} : Set (K0 C a j)) =
          Fbase.toSubalgebra :=
        (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun w _ =>
          Algebra.IsAlgebraic.isAlgebraic w).symm
      have hz' : z ∈ Algebra.adjoin ℚ ({i0 C a j, zeta0 C a j, s50 C a j, sD0 C a j, y0} : Set (K0 C a j)) := by
        rw [halg]; exact hz
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz'
      · intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
      · intro q; exact h.commutes q
      · intro w₁ w₂ _ _ h1 h2; rw [map_add, h1, h2]
      · intro w₁ w₂ _ _ h1 h2; rw [map_mul, h1, h2]
  -- Helper: action of any `g : Gal(K0/ℚ)` on `φ₀, r₀, x₀, y₀, β₀, u₀`!
  have hphi_act : ∀ g : K0 C a j ≃ₐ[ℚ] K0 C a j,
      (g (s50 C a j) = s50 C a j → g (phi0 C a j) = phi0 C a j) ∧
      (g (s50 C a j) = -s50 C a j → g (phi0 C a j) = -(phi0 C a j)⁻¹) := fun g => by
    constructor
    · intro hs; unfold phi0; rw [map_div₀, map_add, map_one, hs, map_ofNat]
    · intro hs; unfold phi0; rw [map_div₀, map_add, map_one, hs, map_ofNat]
      have h15 : 1 + s50 C a j ≠ 0 := by
        intro h0; have h5 := s50_sq C a j
        have : (1 + s50 C a j) * (1 - s50 C a j) = -4 := by linear_combination -h5
        rw [h0, zero_mul] at this; norm_num at this
      have h5 := s50_sq C a j
      field_simp [h15]; linear_combination -h5
  have hr_act : ∀ g : K0 C a j ≃ₐ[ℚ] K0 C a j,
      (g (s50 C a j) = s50 C a j → g (sD0 C a j) = sD0 C a j → g (r0 C a j) = r0 C a j) ∧
      (g (s50 C a j) = -s50 C a j → g (sD0 C a j) = sD0 C a j → g (r0 C a j) = (etaZ j : K0 C a j) * (r0 C a j)⁻¹) ∧
      (g (s50 C a j) = s50 C a j → g (sD0 C a j) = -sD0 C a j → g (r0 C a j) = -(etaZ j : K0 C a j) * (r0 C a j)⁻¹) ∧
      (g (s50 C a j) = -s50 C a j → g (sD0 C a j) = -sD0 C a j → g (r0 C a j) = -r0 C a j) := fun g => by
    have hr_inv : (r0 C a j)⁻¹ = -(etaZ j : K0 C a j) * s0 C a j := by
      apply inv_eq_of_mul_eq_one_right
      have heta2 : (etaZ j : K0 C a j) ^ 2 = 1 := by exact_mod_cast etaZ_sq j
      calc r0 C a j * (-(etaZ j : K0 C a j) * s0 C a j)
          = -(etaZ j : K0 C a j) * (r0 C a j * s0 C a j) := by ring
        _ = -(etaZ j : K0 C a j) * -(etaZ j : K0 C a j) := by rw [r0_mul_s0 ha j]
        _ = 1 := by linear_combination heta2
    have heta2 : (etaZ j : K0 C a j) ^ 2 = 1 := by exact_mod_cast etaZ_sq j
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h5 hD; unfold r0; rw [map_div₀, map_add, map_mul, h5, hD, map_natCast, map_mul, map_ofNat, map_natCast]
    · intro h5 hD; rw [hr_inv]; unfold r0 s0
      rw [map_div₀, map_add, map_mul, h5, hD, map_natCast, map_mul, map_ofNat, map_natCast]
      have ha_ne : (a : K0 C a j) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [ha_ne]; linear_combination (s50 C a j * (C : K0 C a j) - sD0 C a j) * heta2
    · intro h5 hD; rw [hr_inv]; unfold r0 s0
      rw [map_div₀, map_add, map_mul, h5, hD, map_natCast, map_mul, map_ofNat, map_natCast]
      have ha_ne : (a : K0 C a j) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [ha_ne]; linear_combination -(s50 C a j * (C : K0 C a j) - sD0 C a j) * heta2
    · intro h5 hD; unfold r0
      rw [map_div₀, map_add, map_mul, h5, hD, map_natCast, map_mul, map_ofNat, map_natCast]; ring
  have hx_act : ∀ g : K0 C a j ≃ₐ[ℚ] K0 C a j,
      (g (s50 C a j) = s50 C a j → g (sD0 C a j) = sD0 C a j → g (x0 C a j) = x0 C a j) ∧
      (g (s50 C a j) = -s50 C a j → g (sD0 C a j) = sD0 C a j → g (x0 C a j) = (x0 C a j)⁻¹) ∧
      (g (s50 C a j) = s50 C a j → g (sD0 C a j) = -sD0 C a j →
        g (x0 C a j) = -(etaZ j : K0 C a j) * phi0 C a j ^ (2 * j) * (x0 C a j)⁻¹) ∧
      (g (s50 C a j) = -s50 C a j → g (sD0 C a j) = -sD0 C a j →
        g (x0 C a j) = -(etaZ j : K0 C a j) * (phi0 C a j)⁻¹ ^ (2 * j) * x0 C a j) := fun g => by
    have hphi_pow : ∀ (h5 : g (s50 C a j) = -s50 C a j),
        g (phi0 C a j ^ j) = (etaZ j : K0 C a j) * (phi0 C a j)⁻¹ ^ j := fun h5 => by
      rw [map_pow, (hphi_act g).2 h5]
      rw [etaZ_eq_neg_one_pow, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_pow, neg_one_mul]
    have heta2 : (etaZ j : K0 C a j) ^ 2 = 1 := by exact_mod_cast etaZ_sq j
    have hphi_ne := phi0_ne_zero C a j
    have hr_ne := r0_ne_zero (C := C) ha j
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h5 hD; unfold x0; rw [map_div₀, map_pow, (hphi_act g).1 h5, (hr_act g).1 h5 hD]
    · intro h5 hD; unfold x0; rw [map_div₀, hphi_pow h5, (hr_act g).2.1 h5 hD, inv_div]
      rw [inv_pow]
      have heta_ne : (etaZ j : K0 C a j) ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at heta2; exact zero_ne_one heta2
      field_simp [heta_ne, pow_ne_zero j hphi_ne, hr_ne]
    · intro h5 hD; unfold x0; rw [map_div₀, map_pow, (hphi_act g).1 h5, (hr_act g).2.2.1 h5 hD, inv_div]
      rw [show phi0 C a j ^ (2 * j) = phi0 C a j ^ j * phi0 C a j ^ j by ring]
      have heta_ne : (etaZ j : K0 C a j) ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at heta2; exact zero_ne_one heta2
      field_simp [heta_ne, pow_ne_zero j hphi_ne, hr_ne]
      linear_combination heta2
    · intro h5 hD; unfold x0; rw [map_div₀, hphi_pow h5, (hr_act g).2.2.2 h5 hD]
      rw [show (phi0 C a j)⁻¹ ^ (2 * j) = (phi0 C a j)⁻¹ ^ j * (phi0 C a j)⁻¹ ^ j by ring, inv_pow]
      field_simp [pow_ne_zero j hphi_ne, hr_ne]
  -- Explicit formula for `g y0` in all 4 sign cases of `(s5, sD)`!
  have hy_act : ∀ g : K0 C a j ≃ₐ[ℚ] K0 C a j,
      (g (s50 C a j) = s50 C a j → g (sD0 C a j) = sD0 C a j → g y0 = y0 ∨ g y0 = -y0) ∧
      (g (s50 C a j) = -s50 C a j → g (sD0 C a j) = sD0 C a j → g y0 = y0⁻¹ ∨ g y0 = -y0⁻¹) ∧
      (g (s50 C a j) = s50 C a j → g (sD0 C a j) = -sD0 C a j →
        g y0 = cEta0 C a j ^ 3 * phi0 C a j ^ j * y0⁻¹ ∨
        g y0 = -(cEta0 C a j ^ 3 * phi0 C a j ^ j * y0⁻¹)) ∧
      (g (s50 C a j) = -s50 C a j → g (sD0 C a j) = -sD0 C a j →
        g y0 = cEta0 C a j ^ 3 * (phi0 C a j)⁻¹ ^ j * y0 ∨
        g y0 = -(cEta0 C a j ^ 3 * (phi0 C a j)⁻¹ ^ j * y0)) := fun g => by
    have hc3_sq : (cEta0 C a j ^ 3) ^ 2 = -(etaZ j : K0 C a j) := by
      rw [← pow_mul, cEta0_pow_six]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h5 hD; exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hy0_sq, (hx_act g).1 h5 hD])
    · intro h5 hD; exact sq_eq_sq_iff_eq_or_eq_neg.mp (by
        rw [← map_pow, hy0_sq, (hx_act g).2.1 h5 hD, inv_pow, hy0_sq])
    · intro h5 hD; exact sq_eq_sq_iff_eq_or_eq_neg.mp (by
        rw [← map_pow, hy0_sq, (hx_act g).2.2.1 h5 hD, mul_pow, mul_pow, hc3_sq, inv_pow, hy0_sq,
          ← pow_mul, mul_comm j 2])
    · intro h5 hD; exact sq_eq_sq_iff_eq_or_eq_neg.mp (by
        rw [← map_pow, hy0_sq, (hx_act g).2.2.2 h5 hD, mul_pow, mul_pow, hc3_sq, hy0_sq,
          ← pow_mul, mul_comm j 2])
  -- Helper: `g` maps `y0` into `Fbase`, so `N₃` is normal!
  have hN3_normal : N₃.Normal := by
    refine ⟨fun h hh g => (hmemN3 _).mpr ?_⟩
    obtain ⟨hi, hζ, hs5, hsD, hy⟩ := (hmemN3 h).mp hh
    have hact : ∀ z : K0 C a j, (g * h * g⁻¹) z = g (h (g⁻¹ z)) := fun _ => rfl
    have hfix_phi : h (phi0 C a j) = phi0 C a j := (hphi_act h).1 hs5
    have hfix_cEta : h (cEta0 C a j) = cEta0 C a j := by
      unfold cEta0; split_ifs <;> [exact hi; exact map_one h]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hact]; rcases aut_i0_cases g⁻¹ with h1 | h1 <;>
        [rw [h1, hi]; rw [h1, map_neg, hi, map_neg]] <;>
        (have := congrArg g h1; simpa using this.symm)
    · rw [hact]; rcases aut_zeta0_cases g⁻¹ with h1 | h1 <;>
        [rw [h1, hζ]; rw [h1, map_pow, hζ]] <;>
        (have := congrArg g h1; simpa using this.symm)
    · rw [hact]; rcases aut_s50_cases g⁻¹ with h1 | h1 <;>
        [rw [h1, hs5]; rw [h1, map_neg, hs5, map_neg]] <;>
        (have := congrArg g h1; simpa using this.symm)
    · rw [hact]; rcases aut_sD0_cases g⁻¹ with h1 | h1 <;>
        [rw [h1, hsD]; rw [h1, map_neg, hsD, map_neg]] <;>
        (have := congrArg g h1; simpa using this.symm)
    · rw [hact]
      have hhy : ∀ t : K0 C a j, g⁻¹ y0 = t → h t = t → g (h (g⁻¹ y0)) = y0 := fun t ht hht => by
        rw [ht, hht, ← ht]; exact g.apply_symm_apply y0
      rcases aut_s50_cases g⁻¹ with h5 | h5 <;> rcases aut_sD0_cases g⁻¹ with hD | hD
      · rcases (hy_act g⁻¹).1 h5 hD with ht | ht <;> exact hhy _ ht (by simp [hy])
      · rcases (hy_act g⁻¹).2.2.1 h5 hD with ht | ht <;>
          exact hhy _ ht (by simp [hfix_cEta, hfix_phi, hy])
      · rcases (hy_act g⁻¹).2.1 h5 hD with ht | ht <;> exact hhy _ ht (by simp [hy])
      · rcases (hy_act g⁻¹).2.2.2 h5 hD with ht | ht <;>
          exact hhy _ ht (by simp [hfix_cEta, hfix_phi, hy])
  have : N₃.Normal := hN3_normal
  -- Action of any `h ∈ N₃` on `beta0` and `u0`: multiplies each by a cube root of unity!
  have hN3_act : ∀ h ∈ N₃, ∃ cβ cu : K0 C a j,
      cβ ^ 3 = 1 ∧ cu ^ 3 = 1 ∧ h (beta0 C a j) = cβ * beta0 C a j ∧ h (u0 C a j) = cu * u0 C a j := by
    intro h hh
    obtain ⟨_, _, hs5, _, hy⟩ := (hmemN3 h).mp hh
    refine ⟨h (beta0 C a j) / beta0 C a j, h (u0 C a j) / u0 C a j, ?_, ?_,
      (div_mul_cancel₀ _ (beta0_ne_zero C a j)).symm, (div_mul_cancel₀ _ (u0_ne_zero hC ha j)).symm⟩
    · rw [div_pow, ← map_pow, beta0_cube, (hphi_act h).1 hs5, ← beta0_cube,
        div_self (pow_ne_zero 3 (beta0_ne_zero C a j))]
    · rw [div_pow, ← map_pow]; change h y0 / y0 = 1; rw [hy, div_self hy0_ne]
  have hfix_cube_root : ∀ (h : K0 C a j ≃ₐ[ℚ] K0 C a j), h (zeta0 C a j) = zeta0 C a j →
      ∀ z : K0 C a j, z ^ 3 = 1 → h z = z := fun h hζ z hz => by
    rcases cube_eq_one_cases hz with rfl | rfl | rfl
    · exact map_one h
    · exact hζ
    · rw [map_pow, hζ]
  have hinv_cube_root : ∀ (h : K0 C a j ≃ₐ[ℚ] K0 C a j), h (zeta0 C a j) = zeta0 C a j ^ 2 →
      ∀ z : K0 C a j, z ^ 3 = 1 → h z = z⁻¹ := fun h hζ z hz => by
    have hz12 : zeta0 C a j * zeta0 C a j ^ 2 = 1 := by rw [← pow_succ', zeta0_cube]
    rcases cube_eq_one_cases hz with rfl | rfl | rfl
    · simp
    · rw [hζ]; exact (inv_eq_of_mul_eq_one_right hz12).symm
    · rw [map_pow, hζ, ← pow_mul, show zeta0 C a j ^ 4 = zeta0 C a j by
        calc zeta0 C a j ^ 4 = zeta0 C a j ^ 3 * zeta0 C a j := by ring
          _ = zeta0 C a j := by rw [zeta0_cube, one_mul]]
      exact (inv_eq_of_mul_eq_one_left hz12).symm
  -- Property 1: `N₃` is abelian of exponent dividing `3`.
  have hN3_pow : ∀ h ∈ N₃, h ^ 3 = 1 := by
    intro h hh
    obtain ⟨hi, hζ, hs5, hsD, _⟩ := (hmemN3 h).mp hh
    obtain ⟨cβ, cu, hcβ3, hcu3, hβ, hu⟩ := hN3_act h hh
    have hcβ_fix := hfix_cube_root h hζ cβ hcβ3
    have hcu_fix := hfix_cube_root h hζ cu hcu3
    have hpow : ∀ z : K0 C a j, (h ^ 3) z = h (h (h z)) := fun _ => rfl
    refine algEquiv_ext_gens hC ha ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hpow, hi, hi, hi]; rfl
    · rw [hpow, hζ, hζ, hζ]; rfl
    · rw [hpow, hs5, hs5, hs5]; rfl
    · rw [hpow, hsD, hsD, hsD]; rfl
    · rw [hpow, hβ, map_mul, hcβ_fix, hβ, map_mul, map_mul, hcβ_fix, hβ]
      calc cβ * (cβ * (cβ * beta0 C a j)) = cβ ^ 3 * beta0 C a j := by ring
        _ = beta0 C a j := by rw [hcβ3, one_mul]
    · rw [hpow, hu, map_mul, hcu_fix, hu, map_mul, map_mul, hcu_fix, hu]
      calc cu * (cu * (cu * u0 C a j)) = cu ^ 3 * u0 C a j := by ring
        _ = u0 C a j := by rw [hcu3, one_mul]
  have hN3_comm : ∀ h₁ ∈ N₃, ∀ h₂ ∈ N₃, h₁ * h₂ = h₂ * h₁ := by
    intro h₁ hh₁ h₂ hh₂
    obtain ⟨hi₁, hζ₁, hs5₁, hsD₁, _⟩ := (hmemN3 h₁).mp hh₁
    obtain ⟨hi₂, hζ₂, hs5₂, hsD₂, _⟩ := (hmemN3 h₂).mp hh₂
    obtain ⟨cβ₁, cu₁, hcβ₁, hcu₁, hβ₁, hu₁⟩ := hN3_act h₁ hh₁
    obtain ⟨cβ₂, cu₂, hcβ₂, hcu₂, hβ₂, hu₂⟩ := hN3_act h₂ hh₂
    refine algEquiv_ext_gens hC ha ?_ ?_ ?_ ?_ ?_ ?_
    · change h₁ (h₂ (i0 C a j)) = h₂ (h₁ (i0 C a j)); rw [hi₂, hi₁, hi₂]
    · change h₁ (h₂ (zeta0 C a j)) = h₂ (h₁ (zeta0 C a j)); rw [hζ₂, hζ₁, hζ₂]
    · change h₁ (h₂ (s50 C a j)) = h₂ (h₁ (s50 C a j)); rw [hs5₂, hs5₁, hs5₂]
    · change h₁ (h₂ (sD0 C a j)) = h₂ (h₁ (sD0 C a j)); rw [hsD₂, hsD₁, hsD₂]
    · change h₁ (h₂ (beta0 C a j)) = h₂ (h₁ (beta0 C a j))
      calc h₁ (h₂ (beta0 C a j)) = h₁ (cβ₂ * beta0 C a j) := by rw [hβ₂]
        _ = cβ₂ * (cβ₁ * beta0 C a j) := by rw [map_mul, hfix_cube_root h₁ hζ₁ cβ₂ hcβ₂, hβ₁]
        _ = cβ₁ * (cβ₂ * beta0 C a j) := by ring
        _ = h₂ (cβ₁ * beta0 C a j) := by rw [map_mul, hfix_cube_root h₂ hζ₂ cβ₁ hcβ₁, hβ₂]
        _ = h₂ (h₁ (beta0 C a j)) := by rw [hβ₁]
    · change h₁ (h₂ (u0 C a j)) = h₂ (h₁ (u0 C a j))
      calc h₁ (h₂ (u0 C a j)) = h₁ (cu₂ * u0 C a j) := by rw [hu₂]
        _ = cu₂ * (cu₁ * u0 C a j) := by rw [map_mul, hfix_cube_root h₁ hζ₁ cu₂ hcu₂, hu₁]
        _ = cu₁ * (cu₂ * u0 C a j) := by ring
        _ = h₂ (cu₁ * u0 C a j) := by rw [map_mul, hfix_cube_root h₂ hζ₂ cu₁ hcu₁, hu₂]
        _ = h₂ (h₁ (u0 C a j)) := by rw [hu₁]
  -- Property 2: Compute `g²` on `i0, zeta0, s50, sD0, y0` — in particular `g² y0 = ±y0`, hence `g⁴ ∈ N₃`!
  have hsq_base : ∀ g : K0 C a j ≃ₐ[ℚ] K0 C a j,
      (g ^ 2) (i0 C a j) = i0 C a j ∧ (g ^ 2) (zeta0 C a j) = zeta0 C a j ∧
      (g ^ 2) (s50 C a j) = s50 C a j ∧ (g ^ 2) (sD0 C a j) = sD0 C a j := fun g => by
    have h2 : ∀ z : K0 C a j, (g ^ 2) z = g (g z) := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h2]; rcases aut_i0_cases g with h | h <;> simp [h]
    · rw [h2]; rcases aut_zeta0_cases g with h | h
      · rw [h, h]
      · rw [h, map_pow, h, ← pow_mul]
        calc zeta0 C a j ^ 4 = zeta0 C a j ^ 3 * zeta0 C a j := by ring
          _ = zeta0 C a j := by rw [zeta0_cube, one_mul]
    · rw [h2]; rcases aut_s50_cases g with h | h <;> simp [h]
    · rw [h2]; rcases aut_sD0_cases g with h | h <;> simp [h]
  have hsq_y0 : ∀ g : K0 C a j ≃ₐ[ℚ] K0 C a j, (g ^ 2) y0 = y0 ∨ (g ^ 2) y0 = -y0 := fun g => by
    obtain ⟨_, _, hs5, hsD⟩ := hsq_base g
    exact (hy_act (g ^ 2)).1 hs5 hsD
  have hpow4 : ∀ g : K0 C a j ≃ₐ[ℚ] K0 C a j, g ^ 4 ∈ N₃ := fun g => by
    rw [hmemN3]
    obtain ⟨hi, hζ, hs5, hsD⟩ := hsq_base g
    have h4 : ∀ z : K0 C a j, (g ^ 4) z = (g ^ 2) ((g ^ 2) z) := fun z => by
      have : g ^ 4 = g ^ 2 * g ^ 2 := by group
      rw [this]; rfl
    refine ⟨by rw [h4, hi, hi], by rw [h4, hζ, hζ], by rw [h4, hs5, hs5], by rw [h4, hsD, hsD], ?_⟩
    rw [h4]
    rcases hsq_y0 g with h | h
    · rw [h, h]
    · rw [h, map_neg, h, neg_neg]
  -- Exact helper: `g (phi0⁻¹ ^ j) = etaZ j * phi0 ^ j` when `g(s5) = -s5`.
  have hphi_inv_pow_neg : ∀ (g : K0 C a j ≃ₐ[ℚ] K0 C a j), g (s50 C a j) = -s50 C a j →
      g ((phi0 C a j)⁻¹ ^ j) = (etaZ j : K0 C a j) * phi0 C a j ^ j := fun g h5 => by
    rw [map_pow, map_inv₀, (hphi_act g).2 h5, inv_neg, inv_inv]
    rw [etaZ_eq_neg_one_pow, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_pow, neg_one_mul]
  have hphi_pow_neg : ∀ (g : K0 C a j ≃ₐ[ℚ] K0 C a j), g (s50 C a j) = -s50 C a j →
      g (phi0 C a j ^ j) = (etaZ j : K0 C a j) * (phi0 C a j)⁻¹ ^ j := fun g h5 => by
    rw [map_pow, (hphi_act g).2 h5]
    rw [etaZ_eq_neg_one_pow, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_pow, neg_one_mul]
  -- Helper: `h⁻¹` acts on `beta0, u0` by `cβ⁻¹, cu⁻¹`.
  have hN3_inv_act : ∀ h ∈ N₃, ∀ cβ cu : K0 C a j,
      cβ ^ 3 = 1 → cu ^ 3 = 1 → h (beta0 C a j) = cβ * beta0 C a j → h (u0 C a j) = cu * u0 C a j →
      h⁻¹ (beta0 C a j) = cβ⁻¹ * beta0 C a j ∧ h⁻¹ (u0 C a j) = cu⁻¹ * u0 C a j := by
    intro h hh cβ cu hcβ3 hcu3 hβ hu
    obtain ⟨_, hζ, _, _, _⟩ := (hmemN3 h).mp hh
    have hcβ_ne : cβ ≠ 0 := fun h0 => by rw [h0, zero_pow (by norm_num)] at hcβ3; exact zero_ne_one hcβ3
    have hcu_ne : cu ≠ 0 := fun h0 => by rw [h0, zero_pow (by norm_num)] at hcu3; exact zero_ne_one hcu3
    constructor
    · apply h.injective
      change (h * h⁻¹) (beta0 C a j) = h (cβ⁻¹ * beta0 C a j)
      rw [mul_inv_cancel, AlgEquiv.one_apply, map_mul, map_inv₀, hfix_cube_root h hζ cβ hcβ3, hβ,
        ← mul_assoc, inv_mul_cancel₀ hcβ_ne, one_mul]
    · apply h.injective
      change (h * h⁻¹) (u0 C a j) = h (cu⁻¹ * u0 C a j)
      rw [mul_inv_cancel, AlgEquiv.one_apply, map_mul, map_inv₀, hfix_cube_root h hζ cu hcu3, hu,
        ← mul_assoc, inv_mul_cancel₀ hcu_ne, one_mul]
  -- Helper: action of `τ` with `τ(s5) = s5, τ(sD) = sD` on `N₃` (via `τ * h = h * τ` or `h⁻¹ * τ`).
  have hconj_N3_plus : ∀ (τ : K0 C a j ≃ₐ[ℚ] K0 C a j),
      τ (s50 C a j) = s50 C a j → τ (sD0 C a j) = sD0 C a j →
      (τ (zeta0 C a j) = zeta0 C a j → ∀ h ∈ N₃, τ * h * τ⁻¹ = h) ∧
      (τ (zeta0 C a j) = zeta0 C a j ^ 2 → ∀ h ∈ N₃, τ * h * τ⁻¹ = h⁻¹) := by
    intro τ h5 hD
    have hτβ_cube : (τ (beta0 C a j) / beta0 C a j) ^ 3 = 1 := by
      rw [div_pow, ← map_pow, beta0_cube, (hphi_act τ).1 h5, ← beta0_cube,
        div_self (pow_ne_zero 3 (beta0_ne_zero C a j))]
    have hτu_six : (τ (u0 C a j) / u0 C a j) ^ 6 = 1 := by
      rw [div_pow, ← map_pow, u0_pow_six hC ha j, (hx_act τ).1 h5 hD, ← u0_pow_six hC ha j,
        div_self (pow_ne_zero 6 (u0_ne_zero hC ha j))]
    set cβ := τ (beta0 C a j) / beta0 C a j
    set cu := τ (u0 C a j) / u0 C a j
    have hτβ : τ (beta0 C a j) = cβ * beta0 C a j := (div_mul_cancel₀ _ (beta0_ne_zero C a j)).symm
    have hτu : τ (u0 C a j) = cu * u0 C a j := (div_mul_cancel₀ _ (u0_ne_zero hC ha j)).symm
    obtain ⟨eu, zu, heu, hzu3, hcu_eq⟩ := pow_six_eq_one_cases hτu_six
    have hfix_cu : ∀ h ∈ N₃, h cβ = cβ ∧ h cu = cu := fun h hh => by
      obtain ⟨_, hζ, _, _, _⟩ := (hmemN3 h).mp hh
      refine ⟨hfix_cube_root h hζ cβ hτβ_cube, ?_⟩
      rw [hcu_eq, map_mul, hfix_cube_root h hζ zu hzu3]
      rcases heu with rfl | rfl <;> simp
    constructor
    · intro hτζ h hh
      rw [mul_inv_eq_iff_eq_mul]
      obtain ⟨hi, hζ, hs5, hsD, _⟩ := (hmemN3 h).mp hh
      obtain ⟨dβ, du, hdβ3, hdu3, hβ, hu⟩ := hN3_act h hh
      obtain ⟨hcβ_f, hcu_f⟩ := hfix_cu h hh
      refine algEquiv_ext_gens hC ha ?_ ?_ ?_ ?_ ?_ ?_
      · change τ (h (i0 C a j)) = h (τ (i0 C a j))
        rcases aut_i0_cases τ with h1 | h1 <;> simp [hi, h1]
      · change τ (h (zeta0 C a j)) = h (τ (zeta0 C a j)); rw [hζ, hτζ, hζ]
      · change τ (h (s50 C a j)) = h (τ (s50 C a j)); rw [hs5, h5, hs5]
      · change τ (h (sD0 C a j)) = h (τ (sD0 C a j)); rw [hsD, hD, hsD]
      · change τ (h (beta0 C a j)) = h (τ (beta0 C a j))
        rw [hβ, map_mul, hfix_cube_root τ hτζ dβ hdβ3, hτβ, map_mul, hcβ_f, hβ]; ring
      · change τ (h (u0 C a j)) = h (τ (u0 C a j))
        rw [hu, map_mul, hfix_cube_root τ hτζ du hdu3, hτu, map_mul, hcu_f, hu]; ring
    · intro hτζ h hh
      rw [mul_inv_eq_iff_eq_mul]
      obtain ⟨hi, hζ, hs5, hsD, _⟩ := (hmemN3 h).mp hh
      obtain ⟨hi', hζ', hs5', hsD', _⟩ := (hmemN3 h⁻¹).mp (N₃.inv_mem hh)
      obtain ⟨dβ, du, hdβ3, hdu3, hβ, hu⟩ := hN3_act h hh
      obtain ⟨hβ', hu'⟩ := hN3_inv_act h hh dβ du hdβ3 hdu3 hβ hu
      obtain ⟨hcβ_f, hcu_f⟩ := hfix_cu h⁻¹ (N₃.inv_mem hh)
      refine algEquiv_ext_gens hC ha ?_ ?_ ?_ ?_ ?_ ?_
      · change τ (h (i0 C a j)) = h⁻¹ (τ (i0 C a j))
        rcases aut_i0_cases τ with h1 | h1
        · rw [hi, h1, hi']
        · rw [hi, h1, map_neg, hi']
      · change τ (h (zeta0 C a j)) = h⁻¹ (τ (zeta0 C a j)); rw [hζ, hτζ, map_pow, hζ']
      · change τ (h (s50 C a j)) = h⁻¹ (τ (s50 C a j)); rw [hs5, h5, hs5']
      · change τ (h (sD0 C a j)) = h⁻¹ (τ (sD0 C a j)); rw [hsD, hD, hsD']
      · change τ (h (beta0 C a j)) = h⁻¹ (τ (beta0 C a j))
        rw [hβ, map_mul, hinv_cube_root τ hτζ dβ hdβ3, hτβ, map_mul, hcβ_f, hβ']; ring
      · change τ (h (u0 C a j)) = h⁻¹ (τ (u0 C a j))
        rw [hu, map_mul, hinv_cube_root τ hτζ du hdu3, hτu, map_mul, hcu_f, hu']; ring
  -- Helper: action of `c` with `c(s5) = -s5, c(sD) = sD, c(ζ) = ζ` on `N₃` (inverts `N₃`!).
  have hconj_N3_minus : ∀ (c : K0 C a j ≃ₐ[ℚ] K0 C a j),
      c (s50 C a j) = -s50 C a j → c (sD0 C a j) = sD0 C a j → c (zeta0 C a j) = zeta0 C a j →
      ∀ h ∈ N₃, c * h * c⁻¹ = h⁻¹ := by
    intro c h5 hD hcζ h hh
    have hcβ_cube : (c (beta0 C a j) * (-beta0 C a j)) ^ 3 = 1 := by
      rw [mul_pow, ← map_pow, beta0_cube, (hphi_act c).2 h5, neg_pow, beta0_cube]
      have hne := phi0_ne_zero C a j
      calc -(phi0 C a j)⁻¹ * ((-1 : K0 C a j) ^ 3 * phi0 C a j)
          = (phi0 C a j)⁻¹ * phi0 C a j := by ring
        _ = 1 := inv_mul_cancel₀ hne
    have hcu_six : (c (u0 C a j) * u0 C a j) ^ 6 = 1 := by
      rw [mul_pow, ← map_pow, u0_pow_six hC ha j, (hx_act c).2.1 h5 hD,
        inv_mul_cancel₀ (x0_ne_zero ha j)]
    set cβ := c (beta0 C a j) * (-beta0 C a j)
    set cu := c (u0 C a j) * u0 C a j
    have hcβ_eq : c (beta0 C a j) = -cβ * (beta0 C a j)⁻¹ := by
      dsimp [cβ]; field_simp [beta0_ne_zero C a j]
    have hcu_eq : c (u0 C a j) = cu * (u0 C a j)⁻¹ := by
      dsimp [cu]; field_simp [u0_ne_zero hC ha j]
    obtain ⟨eu, zu, heu, hzu3, hcu_fac⟩ := pow_six_eq_one_cases hcu_six
    rw [mul_inv_eq_iff_eq_mul]
    obtain ⟨hi, hζ, hs5, hsD, _⟩ := (hmemN3 h).mp hh
    obtain ⟨hi', hζ', hs5', hsD', _⟩ := (hmemN3 h⁻¹).mp (N₃.inv_mem hh)
    obtain ⟨dβ, du, hdβ3, hdu3, hβ, hu⟩ := hN3_act h hh
    obtain ⟨hβ', hu'⟩ := hN3_inv_act h hh dβ du hdβ3 hdu3 hβ hu
    have hfix_cβ : h⁻¹ cβ = cβ := hfix_cube_root h⁻¹ hζ' cβ hcβ_cube
    have hfix_cu : h⁻¹ cu = cu := by
      rw [hcu_fac, map_mul, hfix_cube_root h⁻¹ hζ' zu hzu3]
      rcases heu with rfl | rfl <;> simp
    refine algEquiv_ext_gens hC ha ?_ ?_ ?_ ?_ ?_ ?_
    · change c (h (i0 C a j)) = h⁻¹ (c (i0 C a j))
      rcases aut_i0_cases c with h1 | h1
      · rw [hi, h1, hi']
      · rw [hi, h1, map_neg, hi']
    · change c (h (zeta0 C a j)) = h⁻¹ (c (zeta0 C a j)); rw [hζ, hcζ, hζ']
    · change c (h (s50 C a j)) = h⁻¹ (c (s50 C a j)); rw [hs5, h5, map_neg, hs5']
    · change c (h (sD0 C a j)) = h⁻¹ (c (sD0 C a j)); rw [hsD, hD, hsD']
    · change c (h (beta0 C a j)) = h⁻¹ (c (beta0 C a j))
      rw [hβ, map_mul, hfix_cube_root c hcζ dβ hdβ3, hcβ_eq, map_mul, map_neg, hfix_cβ, map_inv₀,
        hβ', mul_inv, inv_inv]
      ring
    · change c (h (u0 C a j)) = h⁻¹ (c (u0 C a j))
      rw [hu, map_mul, hfix_cube_root c hcζ du hdu3, hcu_eq, map_mul, hfix_cu, map_inv₀,
        hu', mul_inv, inv_inv]
      ring
  -- Helper: every `g : Gal(K0/ℚ)` preserves `Fbase`.
  have hmem_Fbase : ∀ (g : K0 C a j ≃ₐ[ℚ] K0 C a j) (z : K0 C a j), z ∈ Fbase → g z ∈ Fbase := by
    intro g z hz
    have halg : Algebra.adjoin ℚ ({i0 C a j, zeta0 C a j, s50 C a j, sD0 C a j, y0} : Set (K0 C a j)) =
        Fbase.toSubalgebra :=
      (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun w _ =>
        Algebra.IsAlgebraic.isAlgebraic w).symm
    have hz' : z ∈ Algebra.adjoin ℚ ({i0 C a j, zeta0 C a j, s50 C a j, sD0 C a j, y0} : Set (K0 C a j)) := by
      rw [halg]; exact hz
    have hiF : i0 C a j ∈ Fbase := IntermediateField.subset_adjoin _ _ (by simp)
    have hζF : zeta0 C a j ∈ Fbase := IntermediateField.subset_adjoin _ _ (by simp)
    have h5F : s50 C a j ∈ Fbase := IntermediateField.subset_adjoin _ _ (by simp)
    have hDF : sD0 C a j ∈ Fbase := IntermediateField.subset_adjoin _ _ (by simp)
    have hyF : y0 ∈ Fbase := IntermediateField.subset_adjoin _ _ (by simp)
    have hphiF : phi0 C a j ∈ Fbase := by
      unfold phi0; exact Fbase.div_mem (Fbase.add_mem Fbase.one_mem h5F) (Fbase.algebraMap_mem 2)
    have hcEtaF : cEta0 C a j ∈ Fbase := by unfold cEta0; split_ifs <;> [exact hiF; exact Fbase.one_mem]
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz'
    · intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · rcases aut_i0_cases g with h | h <;> rw [h]; exact hiF; exact Fbase.neg_mem hiF
      · rcases aut_zeta0_cases g with h | h <;> rw [h]; exact hζF; exact Fbase.pow_mem hζF 2
      · rcases aut_s50_cases g with h | h <;> rw [h]; exact h5F; exact Fbase.neg_mem h5F
      · rcases aut_sD0_cases g with h | h <;> rw [h]; exact hDF; exact Fbase.neg_mem hDF
      · rcases aut_s50_cases g with h5 | h5 <;> rcases aut_sD0_cases g with hD | hD
        · rcases (hy_act g).1 h5 hD with h | h <;> rw [h]; exact hyF; exact Fbase.neg_mem hyF
        · rcases (hy_act g).2.2.1 h5 hD with h | h <;> rw [h]
          · exact Fbase.mul_mem (Fbase.mul_mem (Fbase.pow_mem hcEtaF 3) (Fbase.pow_mem hphiF j)) (Fbase.inv_mem hyF)
          · exact Fbase.neg_mem (Fbase.mul_mem (Fbase.mul_mem (Fbase.pow_mem hcEtaF 3) (Fbase.pow_mem hphiF j)) (Fbase.inv_mem hyF))
        · rcases (hy_act g).2.1 h5 hD with h | h <;> rw [h]
          · exact Fbase.inv_mem hyF
          · exact Fbase.neg_mem (Fbase.inv_mem hyF)
        · rcases (hy_act g).2.2.2 h5 hD with h | h <;> rw [h]
          · exact Fbase.mul_mem (Fbase.mul_mem (Fbase.pow_mem hcEtaF 3) (Fbase.pow_mem (Fbase.inv_mem hphiF) j)) hyF
          · exact Fbase.neg_mem (Fbase.mul_mem (Fbase.mul_mem (Fbase.pow_mem hcEtaF 3) (Fbase.pow_mem (Fbase.inv_mem hphiF) j)) hyF)
    · intro q; rw [g.commutes q]; exact Fbase.algebraMap_mem q
    · intro w₁ w₂ _ _ h₁ h₂; rw [map_add]; exact Fbase.add_mem h₁ h₂
    · intro w₁ w₂ _ _ h₁ h₂; rw [map_mul]; exact Fbase.mul_mem h₁ h₂
  -- Helper: check `g₁ * g₂ * g₁⁻¹ * g₂⁻¹ ∈ N₃` via `g₁ (g₂ z) = g₂ (g₁ z)` on generators of `Fbase`.
  have hcomm_N3_of_gens : ∀ g₁ g₂ : K0 C a j ≃ₐ[ℚ] K0 C a j,
      (∀ z ∈ ({i0 C a j, zeta0 C a j, s50 C a j, sD0 C a j, y0} : Set (K0 C a j)), g₁ (g₂ z) = g₂ (g₁ z)) →
      g₁ * g₂ * g₁⁻¹ * g₂⁻¹ ∈ N₃ := by
    intro g₁ g₂ hcomm
    have h1 : ∀ z ∈ Fbase, g₁ (g₂ z) = g₂ (g₁ z) := by
      intro z hz
      have halg : Algebra.adjoin ℚ ({i0 C a j, zeta0 C a j, s50 C a j, sD0 C a j, y0} : Set (K0 C a j)) =
          Fbase.toSubalgebra :=
        (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun w _ =>
          Algebra.IsAlgebraic.isAlgebraic w).symm
      have hz' : z ∈ Algebra.adjoin ℚ ({i0 C a j, zeta0 C a j, s50 C a j, sD0 C a j, y0} : Set (K0 C a j)) := by
        rw [halg]; exact hz
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz'
      · exact hcomm
      · intro q; simp
      · intro w₁ w₂ _ _ h₁ h₂; simp only [map_add, h₁, h₂]
      · intro w₁ w₂ _ _ h₁ h₂; simp only [map_mul, h₁, h₂]
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    change g₁ (g₂ (g₁⁻¹ (g₂⁻¹ z))) = z
    have hbz : g₂⁻¹ z ∈ Fbase := hmem_Fbase g₂⁻¹ z hz
    have habz : g₁⁻¹ (g₂⁻¹ z) ∈ Fbase := hmem_Fbase g₁⁻¹ (g₂⁻¹ z) hbz
    rw [h1 _ habz]
    change (g₂ * (g₁ * g₁⁻¹) * g₂⁻¹) z = z
    rw [mul_inv_cancel, mul_one, mul_inv_cancel]; rfl
  -- Helper: check `c * g * c⁻¹ * g ∈ N₃` via `g (c (g z)) = c z` on generators of `Fbase`.
  have hinv_N3_of_gens : ∀ c g : K0 C a j ≃ₐ[ℚ] K0 C a j,
      (∀ z ∈ ({i0 C a j, zeta0 C a j, s50 C a j, sD0 C a j, y0} : Set (K0 C a j)), g (c (g z)) = c z) →
      c * g * c⁻¹ * g ∈ N₃ := by
    intro c g hrel
    suffices h : g * c * g * c⁻¹ ∈ N₃ by
      have hconj := Subgroup.Normal.conj_mem' ‹N₃.Normal› _ h g
      simpa [mul_assoc] using hconj
    have h1 : ∀ z ∈ Fbase, g (c (g z)) = c z := by
      intro z hz
      have halg : Algebra.adjoin ℚ ({i0 C a j, zeta0 C a j, s50 C a j, sD0 C a j, y0} : Set (K0 C a j)) =
          Fbase.toSubalgebra :=
        (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun w _ =>
          Algebra.IsAlgebraic.isAlgebraic w).symm
      have hz' : z ∈ Algebra.adjoin ℚ ({i0 C a j, zeta0 C a j, s50 C a j, sD0 C a j, y0} : Set (K0 C a j)) := by
        rw [halg]; exact hz
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz'
      · exact hrel
      · intro q; simp
      · intro w₁ w₂ _ _ h₁ h₂; simp only [map_add, h₁, h₂]
      · intro w₁ w₂ _ _ h₁ h₂; simp only [map_mul, h₁, h₂]
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    change g (c (g (c⁻¹ z))) = z
    rw [h1 _ (hmem_Fbase c⁻¹ z hz)]
    change (c * c⁻¹) z = z
    rw [mul_inv_cancel]; rfl
  -- Construct `τ_z : K0 ≃ₐ[ℚ] K0` fixing `i0, s50, sD0` with `τ_z(zeta0) = zeta0 ^ 2`.
  have hτ_exists : ∃ τ : K0 C a j ≃ₐ[ℚ] K0 C a j,
      τ (i0 C a j) = i0 C a j ∧ τ (s50 C a j) = s50 C a j ∧
      τ (sD0 C a j) = sD0 C a j ∧ τ (zeta0 C a j) = zeta0 C a j ^ 2 := by
    let B0 : IntermediateField ℚ (K0 C a j) :=
      IntermediateField.adjoin ℚ ({i0 C a j, s50 C a j, sD0 C a j} : Set (K0 C a j))
    let α : K0 C a j := 2 * zeta0 C a j + 1
    have hα_sq : α ^ 2 = algebraMap ℚ (K0 C a j) (-3) := by
      dsimp [α]; simp only [map_neg, map_ofNat]
      linear_combination 4 * zeta0_sq_add C a j
    have hα_sq_mem : α ^ 2 ∈ B0 := by rw [hα_sq]; exact B0.algebraMap_mem (-3)
    have hα_not : α ∉ B0 := by
      intro hmem
      have hD_ne : (deltaZ C a j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (deltaZ_ne_zero hC ha j)
      obtain ⟨e₁, e₂, e₃, q, hq⟩ := sq_in_triple_quad (d₁ := -1) (d₂ := 5) (d₃ := deltaZ C a j)
        (by rw [i0_sq]; simp) (by rw [s50_sq]; simp) (by rw [sD0_sq]; simp)
        (by norm_num) (by norm_num) (by norm_num) hD_ne hmem hα_sq
      have hq_ne : q ≠ 0 := by intro h0; rw [h0, zero_pow two_ne_zero, mul_zero] at hq; norm_num at hq
      cases e₃
      · cases e₁ <;> cases e₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one] at hq
        · exact rat_sq_ne_small (Or.inr (Or.inr (Or.inl rfl))) q (by push_cast; exact hq)
        · exact rat_sq_ne_small (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) (5 * q)
            (by push_cast; linear_combination 5 * hq)
        · exact rat_sq_ne_small (Or.inr (Or.inl rfl)) q (by push_cast; linear_combination -hq)
        · exact rat_sq_ne_small (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (5 * q)
            (by push_cast; linear_combination -5 * hq)
      · cases e₁ <;> cases e₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one] at hq
        · exact deltaZ_ne_three_or_fifteen_rat_sq hC ha j (-3) (Or.inr (Or.inl rfl)) q⁻¹
            (by push_cast; field_simp [hq_ne]; linear_combination hq)
        · exact deltaZ_ne_three_or_fifteen_rat_sq hC ha j (-15) (Or.inr (Or.inr (Or.inr rfl))) (5 * q)⁻¹
            (by push_cast; field_simp [hq_ne]; linear_combination 5 * hq)
        · exact deltaZ_ne_three_or_fifteen_rat_sq hC ha j 3 (Or.inl rfl) q⁻¹
            (by push_cast; field_simp [hq_ne]; linear_combination -hq)
        · exact deltaZ_ne_three_or_fifteen_rat_sq hC ha j 15 (Or.inr (Or.inr (Or.inl rfl))) (5 * q)⁻¹
            (by push_cast; field_simp [hq_ne]; linear_combination -5 * hq)
    obtain ⟨τ, hτ_fix, hτ_neg⟩ := exists_aut_neg_over_subfield B0 hα_sq_mem hα_not
    have hζ_eq : τ (zeta0 C a j) = zeta0 C a j ^ 2 := by
      have h1 : 2 * τ (zeta0 C a j) + 1 = -(2 * zeta0 C a j + 1) := by
        simpa [α, map_add, map_mul, map_ofNat, map_one] using hτ_neg
      linear_combination (h1 / 2) - zeta0_sq_add C a j
    exact ⟨τ, hτ_fix _ (IntermediateField.subset_adjoin _ _ (by simp)),
      hτ_fix _ (IntermediateField.subset_adjoin _ _ (by simp)),
      hτ_fix _ (IntermediateField.subset_adjoin _ _ (by simp)), hζ_eq⟩
  obtain ⟨τ, hτi, hτ5, hτD, hτζ⟩ := hτ_exists
  -- Verify hypothesis (3) for `τ`: inverts `N₃` and commutes with every `g` mod `N₃`.
  have hτ_hyp : (∀ h ∈ N₃, τ * h * τ⁻¹ = h⁻¹) ∧ (∀ g : K0 C a j ≃ₐ[ℚ] K0 C a j, τ * g * τ⁻¹ * g⁻¹ ∈ N₃) := by
    refine ⟨(hconj_N3_plus τ hτ5 hτD).2 hτζ, fun g => hcomm_N3_of_gens τ g ?_⟩
    have hτphi : τ (phi0 C a j) = phi0 C a j := (hphi_act τ).1 hτ5
    have hτcEta : τ (cEta0 C a j) = cEta0 C a j := by unfold cEta0; split_ifs <;> [exact hτi; exact map_one τ]
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · rcases aut_i0_cases g with h | h <;> simp [h, hτi]
    · rcases aut_zeta0_cases g with h | h <;> simp [h, hτζ]
    · rcases aut_s50_cases g with h | h <;> simp [h, hτ5]
    · rcases aut_sD0_cases g with h | h <;> simp [h, hτD]
    · rcases (hy_act τ).1 hτ5 hτD with hτy | hτy <;>
      rcases aut_s50_cases g with h5 | h5 <;> rcases aut_sD0_cases g with hD | hD
      · rcases (hy_act g).1 h5 hD with h | h <;> simp [h, hτy]
      · rcases (hy_act g).2.2.1 h5 hD with h | h <;> simp [h, hτy, hτcEta, hτphi]
      · rcases (hy_act g).2.1 h5 hD with h | h <;> simp [h, hτy]
      · rcases (hy_act g).2.2.2 h5 hD with h | h <;> simp [h, hτy, hτcEta, hτphi]
      · rcases (hy_act g).1 h5 hD with h | h <;> simp [h, hτy]
      · rcases (hy_act g).2.2.1 h5 hD with h | h <;> simp [h, hτy, hτcEta, hτphi]
      · rcases (hy_act g).2.1 h5 hD with h | h <;> simp [h, hτy]
      · rcases (hy_act g).2.2.2 h5 hD with h | h <;> simp [h, hτy, hτcEta, hτphi]
  -- Construct `c` and verify hypothesis (4) by splitting on `j % 2 = 0`!
  have hc_hyp : ∃ c : K0 C a j ≃ₐ[ℚ] K0 C a j,
      ((∀ h ∈ N₃, c * h * c⁻¹ = h) ∨ (∀ h ∈ N₃, c * h * c⁻¹ = h⁻¹)) ∧
      (∀ g : K0 C a j ≃ₐ[ℚ] K0 C a j, g ^ 2 ∉ N₃ → c * g * c⁻¹ * g ∈ N₃) := by
    by_cases hj_even : j % 2 = 0
    · -- Case 1: `j % 2 = 0` (`Δ > 0`, `etaZ j = 1`, `cEta0 = i0`).
      -- Take `c` fixing `2 * zeta0 + 1, s50, sD0` with `c(i0) = -i0`.
      let α3 : K0 C a j := 2 * zeta0 C a j + 1
      have hα3_sq : α3 ^ 2 = algebraMap ℚ (K0 C a j) (-3) := by
        dsimp [α3]; simp only [map_neg, map_ofNat]; linear_combination 4 * zeta0_sq_add C a j
      let B1 : IntermediateField ℚ (K0 C a j) :=
        IntermediateField.adjoin ℚ ({α3, s50 C a j, sD0 C a j} : Set (K0 C a j))
      have hi_sq_mem : i0 C a j ^ 2 ∈ B1 := by rw [i0_sq]; exact B1.neg_mem B1.one_mem
      have hi_not : i0 C a j ∉ B1 := by
        intro hmem
        have hD_pos : (0 : ℚ) < (deltaZ C a j : ℚ) := by exact_mod_cast deltaZ_pos_of_even hC hj_even
        obtain ⟨e₁, e₂, e₃, q, hq⟩ := sq_in_triple_quad (d₁ := -3) (d₂ := 5) (d₃ := deltaZ C a j) (c := -1)
          hα3_sq (by rw [s50_sq]; simp) (by rw [sD0_sq]; simp)
          (by norm_num) (by norm_num) (by norm_num) hD_pos.ne' hmem (by rw [i0_sq]; simp)
        have hq_ne : q ≠ 0 := by intro h0; rw [h0, zero_pow two_ne_zero, mul_zero] at hq; norm_num at hq
        cases e₃
        · cases e₁ <;> cases e₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one] at hq
          · nlinarith [sq_nonneg q]
          · nlinarith [sq_nonneg q]
          · exact rat_sq_ne_small (Or.inr (Or.inl rfl)) (3 * q) (by push_cast; linear_combination -3 * hq)
          · exact rat_sq_ne_small (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (15 * q)
              (by push_cast; linear_combination -15 * hq)
        · cases e₁ <;> cases e₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one] at hq
          · nlinarith [sq_nonneg q, hD_pos]
          · nlinarith [sq_nonneg q, hD_pos]
          · exact deltaZ_ne_three_or_fifteen_rat_sq hC ha j 3 (Or.inl rfl) (3 * q)⁻¹
              (by push_cast; field_simp [hq_ne]; linear_combination -hq)
          · exact deltaZ_ne_three_or_fifteen_rat_sq hC ha j 15 (Or.inr (Or.inr (Or.inl rfl))) (15 * q)⁻¹
              (by push_cast; field_simp [hq_ne]; linear_combination -hq)
      obtain ⟨c, hc_fix, hci⟩ := exists_aut_neg_over_subfield B1 hi_sq_mem hi_not
      have hc5 : c (s50 C a j) = s50 C a j := hc_fix _ (IntermediateField.subset_adjoin _ _ (by simp))
      have hcD : c (sD0 C a j) = sD0 C a j := hc_fix _ (IntermediateField.subset_adjoin _ _ (by simp))
      have hcζ : c (zeta0 C a j) = zeta0 C a j := by
        have h1 : 2 * c (zeta0 C a j) + 1 = 2 * zeta0 C a j + 1 := by
          have := hc_fix α3 (IntermediateField.subset_adjoin _ _ (by simp))
          simpa [α3, map_add, map_mul, map_ofNat, map_one] using this
        linear_combination h1 / 2
      have hcphi : c (phi0 C a j) = phi0 C a j := (hphi_act c).1 hc5
      have hcEta_eq : cEta0 C a j = i0 C a j := by unfold cEta0; rw [ite_eq_left hj_even]
      have heta_eq : (etaZ j : K0 C a j) = 1 := by unfold etaZ; rw [ite_eq_left hj_even]; simp
      have hphic : phi0 C a j ^ j * (phi0 C a j)⁻¹ ^ j = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (phi0_ne_zero C a j), one_pow]
      refine ⟨c, Or.inl ((hconj_N3_plus c hc5 hcD).1 hcζ), fun g hg2 => hinv_N3_of_gens c g ?_⟩
      have hg_neg_y : g (g y0) = -y0 := by
        refine (hsq_y0 g).resolve_left fun heq => hg2 ?_
        obtain ⟨hi, hζ, hs5, hsD⟩ := hsq_base g
        exact (hmemN3 _).mpr ⟨hi, hζ, hs5, hsD, heq⟩
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · rcases aut_i0_cases g with h | h <;> simp [h, hci]
      · rcases aut_zeta0_cases g with h | h
        · rw [h, hcζ, h]
        · rw [h, map_pow, hcζ, map_pow, h, ← pow_mul]
          calc zeta0 C a j ^ 4 = zeta0 C a j ^ 3 * zeta0 C a j := by ring
            _ = zeta0 C a j := by rw [zeta0_cube, one_mul]
      · rcases aut_s50_cases g with h | h <;> simp [h, hc5]
      · rcases aut_sD0_cases g with h | h <;> simp [h, hcD]
      · have hi3 : i0 C a j ^ 3 = -i0 C a j := by linear_combination i0 C a j * i0_sq C a j
        have hi_inv : (i0 C a j)⁻¹ = -i0 C a j :=
          inv_eq_of_mul_eq_one_right (by linear_combination -i0_sq C a j)
        have hneg_ne : ∀ {x : K0 C a j}, x ≠ 0 → x = -x → False := fun hx h =>
          hx (by linear_combination h / 2)
        have hphi_cancel : phi0 C a j ^ j * (phi0 C a j ^ j)⁻¹ = 1 :=
          mul_inv_cancel₀ (pow_ne_zero j (phi0_ne_zero C a j))
        have hgi_case1 : g (s50 C a j) = s50 C a j → g (sD0 C a j) = -sD0 C a j →
            g (i0 C a j) = -i0 C a j := fun h5 hD => by
          have hgphi : g (phi0 C a j ^ j) = phi0 C a j ^ j := by rw [map_pow, (hphi_act g).1 h5]
          rcases aut_i0_cases g with hi | hi
          · exfalso
            rcases (hy_act g).2.2.1 h5 hD with h | h <;>
              (rw [hcEta_eq, hi3] at h; rw [h] at hg_neg_y
               simp only [map_neg, map_mul, map_inv₀, hi, hgphi, h, inv_neg, inv_inv, mul_inv,
                 hi_inv, neg_neg] at hg_neg_y
               apply hneg_ne hy0_ne
               calc y0 = -(i0 C a j ^ 2) * (phi0 C a j ^ j * (phi0 C a j ^ j)⁻¹) * y0 := by
                     rw [i0_sq, hphi_cancel]; ring
                 _ = _ := by ring
                 _ = -y0 := hg_neg_y)
          · exact hi
        have hgi_case2 : g (s50 C a j) = -s50 C a j → g (sD0 C a j) = -sD0 C a j →
            g (i0 C a j) = i0 C a j := fun h5 hD => by
          have hgphi_inv : g ((phi0 C a j)⁻¹ ^ j) = phi0 C a j ^ j := by
            rw [hphi_inv_pow_neg g h5, heta_eq, one_mul]
          rcases aut_i0_cases g with hi | hi
          · exact hi
          · exfalso
            rcases (hy_act g).2.2.2 h5 hD with h | h <;>
              (rw [hcEta_eq, hi3] at h; rw [h] at hg_neg_y
               simp only [map_neg, map_mul, hi, hgphi_inv, h, neg_neg] at hg_neg_y
               apply hneg_ne hy0_ne
               calc y0 = -(i0 C a j ^ 2) * (phi0 C a j ^ j * (phi0 C a j)⁻¹ ^ j) * y0 := by
                     rw [i0_sq, hphic]; ring
                 _ = _ := by ring
                 _ = -y0 := hg_neg_y)
        rcases (hy_act c).1 hc5 hcD with hcy | hcy <;>
        rcases aut_s50_cases g with h5 | h5 <;> rcases aut_sD0_cases g with hD | hD
        · exfalso; rcases (hy_act g).1 h5 hD with h | h <;>
            (rw [h] at hg_neg_y; simp [h] at hg_neg_y; exact hneg_ne hy0_ne hg_neg_y)
        · have hgphi : g (phi0 C a j ^ j) = phi0 C a j ^ j := by rw [map_pow, (hphi_act g).1 h5]
          have hgi := hgi_case1 h5 hD
          rcases (hy_act g).2.2.1 h5 hD with h | h <;>
            (rw [hcEta_eq, hi3] at h; rw [h]
             simp only [map_neg, map_mul, map_inv₀, map_pow, hci, hcphi, hgi, hgphi, hcy, h,
               inv_neg, inv_inv, mul_inv, hi_inv, neg_neg]
             calc _ = -(i0 C a j ^ 2) * (phi0 C a j ^ j * (phi0 C a j ^ j)⁻¹) * y0 := by ring
               _ = y0 := by rw [i0_sq, hphi_cancel]; ring)
        · exfalso; rcases (hy_act g).2.1 h5 hD with h | h <;>
            (rw [h] at hg_neg_y; simp [h] at hg_neg_y; exact hneg_ne hy0_ne hg_neg_y)
        · have hgphi_inv : g ((phi0 C a j)⁻¹ ^ j) = phi0 C a j ^ j := by
            rw [hphi_inv_pow_neg g h5, heta_eq, one_mul]
          have hgi := hgi_case2 h5 hD
          rcases (hy_act g).2.2.2 h5 hD with h | h <;>
            (rw [hcEta_eq, hi3] at h; rw [h]
             simp only [map_neg, map_mul, map_inv₀, map_pow, hci, hcphi, hgi, hgphi_inv, hcy, h, neg_neg]
             calc _ = -(i0 C a j ^ 2) * (phi0 C a j ^ j * (phi0 C a j)⁻¹ ^ j) * y0 := by ring
               _ = y0 := by rw [i0_sq, hphic]; ring)
        -- Second half (`hcy : c y0 = -y0`): identical algebra!
        · exfalso; rcases (hy_act g).1 h5 hD with h | h <;>
            (rw [h] at hg_neg_y; simp [h] at hg_neg_y; exact hneg_ne hy0_ne hg_neg_y)
        · have hgphi : g (phi0 C a j ^ j) = phi0 C a j ^ j := by rw [map_pow, (hphi_act g).1 h5]
          have hgi := hgi_case1 h5 hD
          rcases (hy_act g).2.2.1 h5 hD with h | h <;>
            (rw [hcEta_eq, hi3] at h; rw [h]
             simp only [map_neg, map_mul, map_inv₀, map_pow, hci, hcphi, hgi, hgphi, hcy, h,
               inv_neg, inv_inv, mul_inv, hi_inv, neg_neg]
             calc _ = i0 C a j ^ 2 * (phi0 C a j ^ j * (phi0 C a j ^ j)⁻¹) * y0 := by ring
               _ = -y0 := by rw [i0_sq, hphi_cancel]; ring)
        · exfalso; rcases (hy_act g).2.1 h5 hD with h | h <;>
            (rw [h] at hg_neg_y; simp [h] at hg_neg_y; exact hneg_ne hy0_ne hg_neg_y)
        · have hgphi_inv : g ((phi0 C a j)⁻¹ ^ j) = phi0 C a j ^ j := by
            rw [hphi_inv_pow_neg g h5, heta_eq, one_mul]
          have hgi := hgi_case2 h5 hD
          rcases (hy_act g).2.2.2 h5 hD with h | h <;>
            (rw [hcEta_eq, hi3] at h; rw [h]
             simp only [map_neg, map_mul, map_inv₀, map_pow, hci, hcphi, hgi, hgphi_inv, hcy, h, neg_neg]
             calc _ = i0 C a j ^ 2 * (phi0 C a j ^ j * (phi0 C a j)⁻¹ ^ j) * y0 := by ring
               _ = -y0 := by rw [i0_sq, hphic]; ring)
    · -- Case 2: `j % 2 ≠ 0` (`j % 2 = 1`) and `∀ m, 5 C² ≠ 4 a² + 5 m²`.
      have hno5 : ∀ m : ℕ, 5 * C ^ 2 ≠ 4 * a ^ 2 + 5 * m ^ 2 := hnotRow4.resolve_left hj_even
      have hj_odd : j % 2 = 1 := by omega
      have heta_eq : (etaZ j : K0 C a j) = -1 := by unfold etaZ; rw [ite_eq_right (by omega)]; simp
      have hcEta_eq : cEta0 C a j = 1 := by unfold cEta0; rw [ite_eq_right (by omega)]
      -- Construct `c` with `c(s50) = -s50, c(sD0) = sD0, c(zeta0) = zeta0` (splitting on `∃ q, Δ = -5 q²`)!
      have hc_ex : ∃ c : K0 C a j ≃ₐ[ℚ] K0 C a j,
          c (s50 C a j) = -s50 C a j ∧ c (sD0 C a j) = sD0 C a j ∧ c (zeta0 C a j) = zeta0 C a j := by
        let α3 : K0 C a j := 2 * zeta0 C a j + 1
        have hα3_sq : α3 ^ 2 = algebraMap ℚ (K0 C a j) (-3) := by
          dsimp [α3]; simp only [map_neg, map_ofNat]; linear_combination 4 * zeta0_sq_add C a j
        by_cases hneg5 : ∃ q : ℚ, (deltaZ C a j : ℚ) = -5 * q ^ 2
        · obtain ⟨q, hq⟩ := hneg5
          let F2 : IntermediateField ℚ (K0 C a j) :=
            IntermediateField.adjoin ℚ ({α3, i0 C a j * s50 C a j, (1 : K0 C a j)} : Set (K0 C a j))
          have hs5_sq_mem : s50 C a j ^ 2 ∈ F2 := by rw [s50_sq]; exact F2.algebraMap_mem 5
          have hs5_not : s50 C a j ∉ F2 := by
            intro hmem
            obtain ⟨e₁, e₂, e₃, r, hr⟩ := sq_in_triple_quad (d₁ := -3) (d₂ := -5) (d₃ := 1) (c := 5)
              hα3_sq (by rw [mul_pow, i0_sq, s50_sq]; simp) (by simp)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmem (by rw [s50_sq]; simp)
            cases e₃ <;> cases e₁ <;> cases e₂ <;>
              simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one] at hr
            · exact rat_sq_ne_small (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) r (by push_cast; exact hr)
            · nlinarith [sq_nonneg r]
            · nlinarith [sq_nonneg r]
            · exact rat_sq_ne_small (Or.inr (Or.inl rfl)) (3 * r)
                (by push_cast; linear_combination (3 / 5 : ℚ) * hr)
            · exact rat_sq_ne_small (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) r (by push_cast; exact hr)
            · nlinarith [sq_nonneg r]
            · nlinarith [sq_nonneg r]
            · exact rat_sq_ne_small (Or.inr (Or.inl rfl)) (3 * r)
                (by push_cast; linear_combination (3 / 5 : ℚ) * hr)
          obtain ⟨c, hc_fix, hc5⟩ := exists_aut_neg_over_subfield F2 hs5_sq_mem hs5_not
          have hcζ : c (zeta0 C a j) = zeta0 C a j := by
            have h1 := hc_fix α3 (IntermediateField.subset_adjoin _ _ (by simp))
            simp only [α3, map_add, map_mul, map_ofNat, map_one] at h1
            linear_combination h1 / 2
          have hcD : c (sD0 C a j) = sD0 C a j := by
            have hsq : sD0 C a j ^ 2 = (algebraMap ℚ (K0 C a j) q * (i0 C a j * s50 C a j)) ^ 2 := by
              rw [sD0_sq, mul_pow, mul_pow, i0_sq, s50_sq]
              have hqK := congrArg (algebraMap ℚ (K0 C a j)) hq
              simp only [map_intCast, map_mul, map_neg, map_ofNat, map_pow] at hqK
              rw [hqK]; ring
            have hmem_is5 : i0 C a j * s50 C a j ∈ F2 :=
              IntermediateField.subset_adjoin _ _ (by simp)
            have hq_mem : algebraMap ℚ (K0 C a j) q * (i0 C a j * s50 C a j) ∈ F2 :=
              F2.mul_mem (F2.algebraMap_mem q) hmem_is5
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
            · rw [h]; exact hc_fix _ hq_mem
            · rw [h, map_neg, hc_fix _ hq_mem]
          exact ⟨c, hc5, hcD, hcζ⟩
        · push Not at hneg5
          let F2 : IntermediateField ℚ (K0 C a j) :=
            IntermediateField.adjoin ℚ ({i0 C a j, α3, sD0 C a j} : Set (K0 C a j))
          have hs5_sq_mem : s50 C a j ^ 2 ∈ F2 := by rw [s50_sq]; exact F2.algebraMap_mem 5
          have hs5_not : s50 C a j ∉ F2 := by
            intro hmem
            have hD_ne : (deltaZ C a j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (deltaZ_ne_zero hC ha j)
            obtain ⟨e₁, e₂, e₃, q, hq⟩ := sq_in_triple_quad (d₁ := -1) (d₂ := -3) (d₃ := deltaZ C a j) (c := 5)
              (by rw [i0_sq]; simp) hα3_sq (by rw [sD0_sq]; simp)
              (by norm_num) (by norm_num) (by norm_num) hD_ne hmem (by rw [s50_sq]; simp)
            have hq_ne : q ≠ 0 := by intro h0; rw [h0, zero_pow two_ne_zero, mul_zero] at hq; norm_num at hq
            cases e₃
            · cases e₁ <;> cases e₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one] at hq
              · exact rat_sq_ne_small (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) q (by push_cast; exact hq)
              · nlinarith [sq_nonneg q]
              · nlinarith [sq_nonneg q]
              · exact rat_sq_ne_small (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (3 * q)
                  (by push_cast; linear_combination 3 * hq)
            · cases e₁ <;> cases e₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one] at hq
              · exact deltaZ_ne_five_rat_sq hj_odd hno5 q⁻¹
                  (by field_simp [hq_ne]; linear_combination hq)
              · exact deltaZ_ne_three_or_fifteen_rat_sq hC ha j (-15) (Or.inr (Or.inr (Or.inr rfl))) (3 * q)⁻¹
                  (by push_cast; field_simp [hq_ne]; linear_combination -3 * hq)
              · exact hneg5 q⁻¹ (by field_simp [hq_ne]; linear_combination -hq)
              · exact deltaZ_ne_three_or_fifteen_rat_sq hC ha j 15 (Or.inr (Or.inr (Or.inl rfl))) (3 * q)⁻¹
                  (by push_cast; field_simp [hq_ne]; linear_combination 3 * hq)
          obtain ⟨c, hc_fix, hc5⟩ := exists_aut_neg_over_subfield F2 hs5_sq_mem hs5_not
          have hcD : c (sD0 C a j) = sD0 C a j := hc_fix _ (IntermediateField.subset_adjoin _ _ (by simp))
          have hcζ : c (zeta0 C a j) = zeta0 C a j := by
            have h1 := hc_fix α3 (IntermediateField.subset_adjoin _ _ (by simp))
            simp only [α3, map_add, map_mul, map_ofNat, map_one] at h1
            linear_combination h1 / 2
          exact ⟨c, hc5, hcD, hcζ⟩
      obtain ⟨c, hc5, hcD, hcζ⟩ := hc_ex
      refine ⟨c, Or.inr (hconj_N3_minus c hc5 hcD hcζ), fun g hg2 => hinv_N3_of_gens c g ?_⟩
      have hg_neg_y : g (g y0) = -y0 := by
        refine (hsq_y0 g).resolve_left fun heq => hg2 ?_
        obtain ⟨hi, hζ, hs5, hsD⟩ := hsq_base g
        exact (hmemN3 _).mpr ⟨hi, hζ, hs5, hsD, heq⟩
      have hneg_ne : ∀ {x : K0 C a j}, x ≠ 0 → x = -x → False := fun hx h =>
        hx (by linear_combination h / 2)
      have hg_5D : g (s50 C a j) = -s50 C a j ∧ g (sD0 C a j) = -sD0 C a j := by
        rcases aut_s50_cases g with h5 | h5 <;> rcases aut_sD0_cases g with hD | hD
        · exfalso; rcases (hy_act g).1 h5 hD with h | h <;>
            (rw [h] at hg_neg_y; simp [h] at hg_neg_y; exact hneg_ne hy0_ne hg_neg_y)
        · exfalso
          have hgphi : g (phi0 C a j ^ j) = phi0 C a j ^ j := by rw [map_pow, (hphi_act g).1 h5]
          have hphi_cancel : phi0 C a j ^ j * (phi0 C a j ^ j)⁻¹ = 1 :=
            mul_inv_cancel₀ (pow_ne_zero j (phi0_ne_zero C a j))
          rcases (hy_act g).2.2.1 h5 hD with h | h <;>
            (rw [hcEta_eq, one_pow, one_mul] at h; rw [h] at hg_neg_y
             simp only [map_neg, map_mul, map_inv₀, hgphi, h, inv_neg, inv_inv, mul_inv] at hg_neg_y
             apply hneg_ne hy0_ne
             calc y0 = (phi0 C a j ^ j * (phi0 C a j ^ j)⁻¹) * y0 := by rw [hphi_cancel, one_mul]
               _ = _ := by ring
               _ = -y0 := hg_neg_y)
        · exfalso; rcases (hy_act g).2.1 h5 hD with h | h <;>
            (rw [h] at hg_neg_y; simp [h] at hg_neg_y; exact hneg_ne hy0_ne hg_neg_y)
        · exact ⟨h5, hD⟩
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · rcases aut_i0_cases g with h | h <;> rcases aut_i0_cases c with hc' | hc' <;> simp [h, hc']
      · rcases aut_zeta0_cases g with h | h
        · rw [h, hcζ, h]
        · rw [h, map_pow, hcζ, map_pow, h, ← pow_mul]
          calc zeta0 C a j ^ 4 = zeta0 C a j ^ 3 * zeta0 C a j := by ring
            _ = zeta0 C a j := by rw [zeta0_cube, one_mul]
      · rw [hg_5D.1, map_neg, hc5, map_neg, map_neg, hg_5D.1, neg_neg]
      · rw [hg_5D.2, map_neg, hcD, map_neg, hg_5D.2, neg_neg]
      · have hcphi_inv : c ((phi0 C a j)⁻¹ ^ j) = -(phi0 C a j ^ j) := by
          rw [hphi_inv_pow_neg c hc5, heta_eq]; ring
        have hgphi : g (phi0 C a j ^ j) = -((phi0 C a j)⁻¹ ^ j) := by
          rw [hphi_pow_neg g hg_5D.1, heta_eq]; ring
        rcases (hy_act c).2.1 hc5 hcD with hcy | hcy <;>
        rcases (hy_act g).2.2.2 hg_5D.1 hg_5D.2 with hgy | hgy <;>
          (rw [hcEta_eq, one_pow, one_mul] at hgy
           rw [hgy]
           simp only [map_neg, map_mul, map_inv₀, hcphi_inv, hgphi, hcy, hgy, inv_neg, mul_inv]
           field_simp [pow_ne_zero j (phi0_ne_zero C a j), hy0_ne])
  exact isRationalGroup_of_central_inv_three N₃ hN3_pow hN3_comm hpow4 ⟨τ, hτ_hyp⟩ hc_hyp

/-- Packages `K0 C a j` as a `TwoBand.Core.RationalBaseField` whenever `C ≥ 1, a ≥ 1` and
`j % 2 = 0 ∨ ∀ m : ℕ, 5 * C ^ 2 ≠ 4 * a ^ 2 + 5 * m ^ 2`. -/
def rationalBaseField {C a : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (j : ℕ)
    (hnotRow4 : j % 2 = 0 ∨ ∀ m : ℕ, 5 * C ^ 2 ≠ 4 * a ^ 2 + 5 * m ^ 2) :
    TwoBand.Core.RationalBaseField where
  K₀Subfield := K0Subfield C a j
  finDim := instFiniteDimensionalK0 C a j
  isGalois := isGalois_K0 hC ha j
  hRat := isRationalGroup_K0 hC ha j hnotRow4
  conjAut := conjAut hC ha j
  conjAut_invol := conjAut_invol hC ha j
  conjAut_ne_one := conjAut_ne_one hC ha j
  coe_conjAut := fun _ => rfl

end TwoBand.A245046
