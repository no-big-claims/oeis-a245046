import OAI.NumberTheory.ABC.Main
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# A245046 · Row-4 / Fixed-Factor Siegel Finiteness via `OAI.NumberTheory.ABC`

Closes the finitely many bounded-`i` (including Row-4: `5 C² = 4 F_i² + 5 m²`, `j` odd)
cases of `k² + C = F_i * F_j` using `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`.

Credits preserved:
- Fixed-factor cubic reduction (`(X, Y) = (5 k², 5 a k L_j)` on `Y² = X³ + 10 C X² + (25 C² ± 20 a²) X`):
  `@mdunn416` (`reductions/oeis-a245046.R2.lean`).
- Rational `abc` conjecture (`OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`): `openai/math`.

Main exports:
- `siegel_cubic`: finiteness of integral `x`-coordinates on `y² = x³ + A x² + B x` (`B ≠ 0`, `A² ≠ 4 B`).
- `fixed_factor_finite`: for every `C ≥ 1` and fixed `i : ℕ`, `{k | ∃ j, k² + C = F_i * F_j}.Finite`.
- `finite_row4_small_i`: for every `C ≥ 1`, `{k | ∃ i j, 1 ≤ i ∧ 4 * F_i² ≤ 5 * C² ∧ k² + C = F_i * F_j}.Finite`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.A245046

open OAI.NumberTheory.ABC Polynomial

/-! ## Section 1 · Signed Integer ABC Helpers -/

private lemma abc_lt_constant_mul_coprime (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
        (c : ℝ) < K * (radical (a * b * c) : ℝ) ^ (1 + ε) := by
  obtain ⟨K, habc⟩ := abc.variants.lt_constant_mul ε hε
  have hpair : ∀ {a b c : ℕ}, a + b = c → Nat.Coprime a b →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
    intro a b c hsum hcop
    have hac : Nat.Coprime a c := by rw [← hsum]; exact Nat.coprime_self_add_right.mpr hcop
    have hbc : Nat.Coprime b c := by
      rw [← hsum, add_comm]; exact Nat.coprime_self_add_right.mpr hcop.symm
    intro x hx y hy hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hcop
    · exact hac
    · exact hcop.symm
    · exact absurd rfl hne
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact absurd rfl hne
  have hK_pos : 0 < K := by
    have h1 := habc 1 1 2 zero_lt_one zero_lt_one (by decide)
      (hpair rfl (Nat.coprime_one_left 1)) rfl
    have hrad_pos : (0 : ℝ) < (radical (1 * 1 * 2) : ℝ) ^ (1 + ε) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Finset.prod_pos fun p hp =>
        (Nat.prime_of_mem_primeFactors hp).pos)) _
    have h2 : (0 : ℝ) < K * (radical (1 * 1 * 2) : ℝ) ^ (1 + ε) :=
      lt_trans (by norm_num) h1
    exact pos_of_mul_pos_left h2 hrad_pos.le
  exact ⟨K, hK_pos, fun a b c ha hb hc hsum hcop => habc a b c ha hb hc (hpair hsum hcop) hsum⟩

private lemma radical_le_self {n : ℕ} (hn : 0 < n) : radical n ≤ n := by
  unfold radical
  exact Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

private lemma radical_mono_primeFactors {m n : ℕ} (h : m.primeFactors ⊆ n.primeFactors) :
    radical m ≤ radical n := by
  unfold radical
  refine Finset.prod_le_prod_of_subset_of_one_le h ?_
  intro p hp _
  exact (Nat.prime_of_mem_primeFactors hp).one_lt.le

private lemma abc_int_triple {ε K : ℝ} (hε : 0 < ε)
    (habc : ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) < K * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {u v w : ℤ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hsum : u + v = w) :
    ((max u.natAbs (max v.natAbs w.natAbs) : ℕ) : ℝ) <
      (Nat.gcd u.natAbs v.natAbs : ℝ) * K *
        (radical (u.natAbs * v.natAbs * w.natAbs) : ℝ) ^ (1 + ε) := by
  set g : ℕ := Nat.gcd u.natAbs v.natAbs
  have hu_pos : 0 < u.natAbs := Int.natAbs_pos.mpr hu
  have hv_pos : 0 < v.natAbs := Int.natAbs_pos.mpr hv
  have hw_pos : 0 < w.natAbs := Int.natAbs_pos.mpr hw
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left v.natAbs hu_pos
  have hgu_dvd : g ∣ u.natAbs := Nat.gcd_dvd_left u.natAbs v.natAbs
  have hgv_dvd : g ∣ v.natAbs := Nat.gcd_dvd_right u.natAbs v.natAbs
  have hgw_dvd : g ∣ w.natAbs := by
    rw [← Int.ofNat_dvd_left, ← hsum]
    exact dvd_add (Int.ofNat_dvd_left.mpr hgu_dvd) (Int.ofNat_dvd_left.mpr hgv_dvd)
  set a : ℕ := u.natAbs / g
  set b : ℕ := v.natAbs / g
  set c : ℕ := w.natAbs / g
  have hga : g * a = u.natAbs := Nat.mul_div_cancel' hgu_dvd
  have hgb : g * b = v.natAbs := Nat.mul_div_cancel' hgv_dvd
  have hgc : g * c = w.natAbs := Nat.mul_div_cancel' hgw_dvd
  have ha_pos : 0 < a := Nat.pos_of_mul_pos_left (hga.symm ▸ hu_pos)
  have hb_pos : 0 < b := Nat.pos_of_mul_pos_left (hgb.symm ▸ hv_pos)
  have hc_pos : 0 < c := Nat.pos_of_mul_pos_left (hgc.symm ▸ hw_pos)
  have hcop_ab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have habs_cases :
      u.natAbs + v.natAbs = w.natAbs ∨
      u.natAbs + w.natAbs = v.natAbs ∨
      v.natAbs + w.natAbs = u.natAbs := by omega
  have hred_cases : a + b = c ∨ a + c = b ∨ b + c = a := by
    rcases habs_cases with h | h | h
    · exact Or.inl (Nat.eq_of_mul_eq_mul_left hg_pos (by rw [mul_add, hga, hgb, hgc, h]))
    · exact Or.inr (Or.inl (Nat.eq_of_mul_eq_mul_left hg_pos (by rw [mul_add, hga, hgc, hgb, h])))
    · exact Or.inr (Or.inr (Nat.eq_of_mul_eq_mul_left hg_pos (by rw [mul_add, hgb, hgc, hga, h])))
  have hrad_le : radical (a * b * c) ≤ radical (u.natAbs * v.natAbs * w.natAbs) := by
    refine radical_mono_primeFactors ?_
    have hdvd : a * b * c ∣ u.natAbs * v.natAbs * w.natAbs := by
      refine ⟨g ^ 3, ?_⟩
      calc u.natAbs * v.natAbs * w.natAbs = (g * a) * (g * b) * (g * c) := by rw [hga, hgb, hgc]
        _ = a * b * c * g ^ 3 := by ring
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, hp.2.1.trans hdvd, by positivity⟩
  have hmax_lt : ((max a (max b c) : ℕ) : ℝ) < K * (radical (a * b * c) : ℝ) ^ (1 + ε) := by
    rcases hred_cases with h | h | h
    · have hmax : max a (max b c) = c := by omega
      rw [hmax]
      exact habc a b c ha_pos hb_pos hc_pos h hcop_ab
    · have hmax : max a (max b c) = b := by omega
      have hcop_ac : Nat.Coprime a c := by
        have h1 : Nat.Coprime (c + a) a := by rw [add_comm, h]; exact hcop_ab.symm
        exact (Nat.coprime_add_self_left.mp h1).symm
      rw [hmax]
      have hlt := habc a c b ha_pos hc_pos hb_pos h hcop_ac
      rwa [show a * c * b = a * b * c by ring] at hlt
    · have hmax : max a (max b c) = a := by omega
      have hcop_bc : Nat.Coprime b c := by
        have h1 : Nat.Coprime (c + b) b := by rw [add_comm, h]; exact hcop_ab
        exact (Nat.coprime_add_self_left.mp h1).symm
      rw [hmax]
      have hlt := habc b c a hb_pos hc_pos ha_pos h hcop_bc
      rwa [show b * c * a = a * b * c by ring] at hlt
  have hmax_eq : max u.natAbs (max v.natAbs w.natAbs) = g * max a (max b c) := by
    rw [← hga, ← hgb, ← hgc, Nat.mul_max_mul_left, Nat.mul_max_mul_left]
  have hrad_pow :
      (radical (a * b * c) : ℝ) ^ (1 + ε) ≤
        (radical (u.natAbs * v.natAbs * w.natAbs) : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_le) (by positivity)
  have hK_pos : 0 < K := by
    have h1 := habc 1 1 2 zero_lt_one zero_lt_one (by decide) rfl (Nat.coprime_one_left 1)
    have hrad_pos : (0 : ℝ) < (radical (1 * 1 * 2) : ℝ) ^ (1 + ε) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Finset.prod_pos fun p hp =>
        (Nat.prime_of_mem_primeFactors hp).pos)) _
    have h2 : (0 : ℝ) < K * (radical (1 * 1 * 2) : ℝ) ^ (1 + ε) :=
      lt_trans (by norm_num) h1
    exact pos_of_mul_pos_left h2 hrad_pos.le
  have hg_pos_R : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
  calc ((max u.natAbs (max v.natAbs w.natAbs) : ℕ) : ℝ)
      = (g : ℝ) * ((max a (max b c) : ℕ) : ℝ) := by rw [hmax_eq, Nat.cast_mul]
    _ < (g : ℝ) * (K * (radical (a * b * c) : ℝ) ^ (1 + ε)) :=
        mul_lt_mul_of_pos_left hmax_lt hg_pos_R
    _ ≤ (g : ℝ) * (K * (radical (u.natAbs * v.natAbs * w.natAbs) : ℝ) ^ (1 + ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad_pow hK_pos.le) hg_pos_R.le
    _ = (g : ℝ) * K * (radical (u.natAbs * v.natAbs * w.natAbs) : ℝ) ^ (1 + ε) := by ring

private lemma set_finite_of_natAbs_bdd {S : Set ℤ} (h : ∃ N : ℕ, ∀ x ∈ S, x.natAbs ≤ N) :
    S.Finite := by
  obtain ⟨N, hN⟩ := h
  refine (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset fun x hx => ?_
  have hle := hN x hx
  exact ⟨by omega, by omega⟩

/-! ## Section 2 · Siegel Finiteness for `y² = x³ + A x² + B x` (`A ≠ 0` and `A = 0`) -/

private lemma case_A_zero (B : ℤ) (hB : B ≠ 0) :
    {x : ℤ | ∃ y : ℤ, y ^ 2 = x ^ 3 + B * x}.Finite := by
  obtain ⟨K, hK_pos, habc⟩ := abc_lt_constant_mul_coprime (1 / 6 : ℝ) (by norm_num)
  set b : ℕ := B.natAbs
  have hb_pos : 0 < b := Int.natAbs_pos.mpr hB
  have hb_pos_R : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  set C_tot : ℝ := (b : ℝ) * K * ((2 * (b : ℝ)) ^ (7 / 6 : ℝ))
  have hC_pos : 0 < C_tot := by positivity
  obtain ⟨N_big, hN_big⟩ := exists_nat_gt (C_tot ^ (4 : ℕ))
  refine set_finite_of_natAbs_bdd ⟨max (b + 1) N_big, ?_⟩
  rintro x ⟨y, hy⟩
  by_contra hgt
  have hx_gt : max (b + 1) N_big < x.natAbs := not_le.mp hgt
  have hx_b : b + 1 ≤ x.natAbs := le_trans (le_max_left _ _) hx_gt.le
  have hx_big : N_big < x.natAbs := lt_of_le_of_lt (le_max_right _ _) hx_gt
  have hx_pos : 0 < x.natAbs := by omega
  have hx_pos_R : (0 : ℝ) < x.natAbs := Nat.cast_pos.mpr hx_pos
  have hx2_gt_b : b < x.natAbs ^ 2 := by nlinarith
  have hu_ne : x ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natAbs_ne_zero.mp hx_pos.ne')
  have hw_ne : x ^ 2 + B ≠ 0 := by
    intro h0
    have h1 : (x ^ 2).natAbs = (-B).natAbs := congrArg Int.natAbs (eq_neg_of_add_eq_zero_left h0)
    simp only [Int.natAbs_pow, Int.natAbs_neg] at h1
    omega
  have hy_sq : y.natAbs ^ 2 = x.natAbs * (x ^ 2 + B).natAbs := by
    have h1 : y ^ 2 = x * (x ^ 2 + B) := by linarith
    have h2 := congrArg Int.natAbs h1
    simpa only [Int.natAbs_pow, Int.natAbs_mul] using h2
  have hy_pos : 0 < y.natAbs := by
    have h1 : 0 < x.natAbs * (x ^ 2 + B).natAbs :=
      Nat.mul_pos hx_pos (Int.natAbs_pos.mpr hw_ne)
    exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hy_sq; omega
  have hrad_le : radical ((x ^ 2).natAbs * B.natAbs * (x ^ 2 + B).natAbs) ≤ b * y.natAbs := by
    have hsub : ((x ^ 2).natAbs * B.natAbs * (x ^ 2 + B).natAbs).primeFactors ⊆
        (b * y.natAbs).primeFactors := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp ⊢
      refine ⟨hp.1, ?_, by positivity⟩
      rcases hp.1.dvd_mul.mp hp.2.1 with hleft | hright
      · rcases hp.1.dvd_mul.mp hleft with hx2 | hB'
        · rw [Int.natAbs_pow] at hx2
          have hpx : p ∣ x.natAbs := hp.1.dvd_of_dvd_pow hx2
          have hpy2 : p ∣ y.natAbs ^ 2 := hy_sq ▸ dvd_mul_of_dvd_left hpx _
          exact dvd_mul_of_dvd_right (hp.1.dvd_of_dvd_pow hpy2) _
        · exact dvd_mul_of_dvd_left hB' _
      · have hpy2 : p ∣ y.natAbs ^ 2 := hy_sq ▸ dvd_mul_of_dvd_right hright _
        exact dvd_mul_of_dvd_right (hp.1.dvd_of_dvd_pow hpy2) _
    exact (radical_mono_primeFactors hsub).trans (radical_le_self (Nat.mul_pos hb_pos hy_pos))
  have hy_le : (y.natAbs : ℝ) ≤ 2 * (x.natAbs : ℝ) ^ (3 / 2 : ℝ) := by
    have hxb_le : (x ^ 2 + B).natAbs ≤ 2 * x.natAbs ^ 2 := by
      have h1 : (x ^ 2 + B).natAbs ≤ (x ^ 2).natAbs + B.natAbs := Int.natAbs_add_le _ _
      rw [Int.natAbs_pow] at h1
      omega
    have hy2_le : y.natAbs ^ 2 ≤ 4 * x.natAbs ^ 3 := by
      calc y.natAbs ^ 2 = x.natAbs * (x ^ 2 + B).natAbs := hy_sq
        _ ≤ x.natAbs * (2 * x.natAbs ^ 2) := Nat.mul_le_mul_left _ hxb_le
        _ = 2 * x.natAbs ^ 3 := by ring
        _ ≤ 4 * x.natAbs ^ 3 := by omega
    have hrhs_sq : (2 * (x.natAbs : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 4 * (x.natAbs : ℝ) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((x.natAbs : ℝ) ^ (3 / 2 : ℝ)),
        ← Real.rpow_mul hx_pos_R.le,
        show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    have hy2_R : (y.natAbs : ℝ) ^ 2 ≤ (2 * (x.natAbs : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [hrhs_sq]; exact_mod_cast hy2_le
    nlinarith [Real.rpow_nonneg hx_pos_R.le (3 / 2 : ℝ)]
  have habc_x := abc_int_triple (by norm_num) habc hu_ne hB hw_ne rfl
  have hg_le : (Nat.gcd (x ^ 2).natAbs B.natAbs : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hb_pos (Nat.gcd_dvd_right _ _)
  have hlhs_le : (x.natAbs : ℝ) ^ 2 ≤
      ((max (x ^ 2).natAbs (max B.natAbs (x ^ 2 + B).natAbs) : ℕ) : ℝ) := by
    have h1 : x.natAbs ^ 2 ≤ max (x ^ 2).natAbs (max B.natAbs (x ^ 2 + B).natAbs) := by
      rw [← Int.natAbs_pow]; exact le_max_left _ _
    exact_mod_cast h1
  have hrad_R : (radical ((x ^ 2).natAbs * B.natAbs * (x ^ 2 + B).natAbs) : ℝ) ≤
      2 * (b : ℝ) * (x.natAbs : ℝ) ^ (3 / 2 : ℝ) := by
    have h1 : (radical ((x ^ 2).natAbs * B.natAbs * (x ^ 2 + B).natAbs) : ℝ) ≤
        (b : ℝ) * (y.natAbs : ℝ) := by exact_mod_cast hrad_le
    calc (radical ((x ^ 2).natAbs * B.natAbs * (x ^ 2 + B).natAbs) : ℝ)
        ≤ (b : ℝ) * (y.natAbs : ℝ) := h1
      _ ≤ (b : ℝ) * (2 * (x.natAbs : ℝ) ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hy_le hb_pos_R.le
      _ = 2 * (b : ℝ) * (x.natAbs : ℝ) ^ (3 / 2 : ℝ) := by ring
  have hrad_pow :
      (radical ((x ^ 2).natAbs * B.natAbs * (x ^ 2 + B).natAbs) : ℝ) ^ (1 + (1 / 6 : ℝ)) ≤
        (2 * (b : ℝ)) ^ (7 / 6 : ℝ) * (x.natAbs : ℝ) ^ (7 / 4 : ℝ) := by
    rw [show (1 : ℝ) + 1 / 6 = 7 / 6 by norm_num]
    calc (radical ((x ^ 2).natAbs * B.natAbs * (x ^ 2 + B).natAbs) : ℝ) ^ (7 / 6 : ℝ)
        ≤ (2 * (b : ℝ) * (x.natAbs : ℝ) ^ (3 / 2 : ℝ)) ^ (7 / 6 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_R (by norm_num)
      _ = (2 * (b : ℝ)) ^ (7 / 6 : ℝ) * ((x.natAbs : ℝ) ^ (3 / 2 : ℝ)) ^ (7 / 6 : ℝ) :=
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hx_pos_R.le _)
      _ = (2 * (b : ℝ)) ^ (7 / 6 : ℝ) * (x.natAbs : ℝ) ^ (7 / 4 : ℝ) := by
            rw [← Real.rpow_mul hx_pos_R.le]; norm_num
  have hfinal : (x.natAbs : ℝ) ^ (2 : ℝ) < C_tot * (x.natAbs : ℝ) ^ (7 / 4 : ℝ) := by
    calc (x.natAbs : ℝ) ^ (2 : ℝ) = (x.natAbs : ℝ) ^ (2 : ℕ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ ((max (x ^ 2).natAbs (max B.natAbs (x ^ 2 + B).natAbs) : ℕ) : ℝ) := hlhs_le
      _ < (Nat.gcd (x ^ 2).natAbs B.natAbs : ℝ) * K *
            (radical ((x ^ 2).natAbs * B.natAbs * (x ^ 2 + B).natAbs) : ℝ) ^ (1 + (1 / 6 : ℝ)) := habc_x
      _ ≤ (b : ℝ) * K * ((2 * (b : ℝ)) ^ (7 / 6 : ℝ) * (x.natAbs : ℝ) ^ (7 / 4 : ℝ)) := by
            have h1 : (Nat.gcd (x ^ 2).natAbs B.natAbs : ℝ) * K ≤ (b : ℝ) * K :=
              mul_le_mul_of_nonneg_right hg_le hK_pos.le
            exact mul_le_mul h1 hrad_pow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      _ = C_tot * (x.natAbs : ℝ) ^ (7 / 4 : ℝ) := by dsimp only [C_tot]; ring
  have h14 : (x.natAbs : ℝ) ^ (1 / 4 : ℝ) < C_tot := by
    have hmul := mul_lt_mul_of_pos_right hfinal (Real.rpow_pos_of_pos hx_pos_R (-(7 / 4 : ℝ)))
    rw [← Real.rpow_add hx_pos_R, show (2 : ℝ) + -(7 / 4) = 1 / 4 by norm_num] at hmul
    rw [mul_assoc, ← Real.rpow_add hx_pos_R, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
    exact hmul
  have hx_lt : (x.natAbs : ℝ) < C_tot ^ (4 : ℕ) := by
    have h4 := pow_lt_pow_left₀ h14 (Real.rpow_nonneg hx_pos_R.le _) (by decide : 4 ≠ 0)
    rw [← Real.rpow_natCast ((x.natAbs : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hx_pos_R.le,
      show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one] at h4
    exact h4
  have hN_lt : (N_big : ℝ) < (x.natAbs : ℝ) := by exact_mod_cast hx_big
  linarith

private lemma sort_three_distinct {a b c : ℤ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ c₁ c₂ c₃ : ℤ, c₁ < c₂ ∧ c₂ < c₃ ∧
      ∀ T : ℤ, (T - c₁) * (T - c₂) * (T - c₃) = (T - a) * (T - b) * (T - c) := by
  by_cases h1 : a < b
  · by_cases h2 : b < c
    · exact ⟨a, b, c, h1, h2, fun _ => by ring⟩
    · have hcb : c < b := lt_of_le_of_ne (not_lt.mp h2) hbc.symm
      by_cases h3 : a < c
      · exact ⟨a, c, b, h3, hcb, fun _ => by ring⟩
      · have hca : c < a := lt_of_le_of_ne (not_lt.mp h3) hac.symm
        exact ⟨c, a, b, hca, h1, fun _ => by ring⟩
  · have hba : b < a := lt_of_le_of_ne (not_lt.mp h1) hab.symm
    by_cases h2 : a < c
    · exact ⟨b, a, c, hba, h2, fun _ => by ring⟩
    · have hca : c < a := lt_of_le_of_ne (not_lt.mp h2) hac.symm
      by_cases h3 : b < c
      · exact ⟨b, c, a, h3, hca, fun _ => by ring⟩
      · have hcb : c < b := lt_of_le_of_ne (not_lt.mp h3) hbc.symm
        exact ⟨c, b, a, hcb, hba, fun _ => by ring⟩

private lemma double_root_belyi_int {c₁ c₂ c₃ : ℤ} (h12 : c₁ < c₂) (h23 : c₂ < c₃) :
    let m : ℕ := (c₂ - c₁).toNat
    let n : ℕ := (c₃ - c₂).toNat
    ∃ H : Polynomial ℤ,
      H.natDegree = m + n - 2 ∧
      H.leadingCoeff = 1 ∧
      (X - C c₁) ^ m * (X - C c₃) ^ n - C ((-1 : ℤ) ^ n * (m : ℤ) ^ m * (n : ℤ) ^ n) =
        (X - C c₂) ^ 2 * H := by
  intro m n
  have hm_cast : (m : ℤ) = c₂ - c₁ := Int.toNat_of_nonneg (by omega)
  have hn_cast : (n : ℤ) = c₃ - c₂ := Int.toNat_of_nonneg (by omega)
  have hm_pos : 0 < m := by omega
  have hn_pos : 0 < n := by omega
  set K₀ : ℤ := (-1 : ℤ) ^ n * (m : ℤ) ^ m * (n : ℤ) ^ n
  set f : Polynomial ℤ := (X - C c₁) ^ m * (X - C c₃) ^ n - C K₀
  have hc21 : c₂ - c₁ = (m : ℤ) := hm_cast.symm
  have hc23 : c₂ - c₃ = -(n : ℤ) := by omega
  have hf_root : f.eval c₂ = 0 := by
    simp only [f, K₀, eval_sub, eval_mul, eval_pow, eval_X, eval_C, hc21, hc23]
    rw [neg_eq_neg_one_mul (n : ℤ), mul_pow]
    ring
  have hf'_root : (derivative f).eval c₂ = 0 := by
    have hder : derivative f =
        C (m : ℤ) * (X - C c₁) ^ (m - 1) * (X - C c₃) ^ n +
        (X - C c₁) ^ m * (C (n : ℤ) * (X - C c₃) ^ (n - 1)) := by
      simp [f, derivative_mul, derivative_pow]
    rw [hder]
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_pow, eval_X, hc21, hc23]
    have hm1 : (m : ℤ) * (m : ℤ) ^ (m - 1) = (m : ℤ) ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel hm_pos]
    have hn1 : (-(n : ℤ)) ^ n = (-(n : ℤ)) * (-(n : ℤ)) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn_pos]
    calc (m : ℤ) * (m : ℤ) ^ (m - 1) * (-(n : ℤ)) ^ n +
          (m : ℤ) ^ m * ((n : ℤ) * (-(n : ℤ)) ^ (n - 1))
        = (m : ℤ) ^ m * ((-(n : ℤ)) * (-(n : ℤ)) ^ (n - 1)) +
          (m : ℤ) ^ m * ((n : ℤ) * (-(n : ℤ)) ^ (n - 1)) := by rw [hm1, hn1]
      _ = 0 := by ring
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr hf_root
  have hg_root : g.eval c₂ = 0 := by
    have hder := congrArg (fun p => (derivative p).eval c₂) hg
    simp only [hf'_root, derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hder
    exact hder.symm
  obtain ⟨H, hH⟩ := dvd_iff_isRoot.mpr hg_root
  have hf_eq : f = (X - C c₂) ^ 2 * H := by rw [hg, hH, pow_two, mul_assoc]
  have hprod_monic : ((X - C c₁) ^ m * (X - C c₃) ^ n : Polynomial ℤ).Monic :=
    ((monic_X_sub_C c₁).pow m).mul ((monic_X_sub_C c₃).pow n)
  have hprod_deg : ((X - C c₁) ^ m * (X - C c₃) ^ n : Polynomial ℤ).natDegree = m + n := by
    rw [Monic.natDegree_mul ((monic_X_sub_C c₁).pow m) ((monic_X_sub_C c₃).pow n),
      natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C, mul_one, mul_one]
  have hf_deg : f.natDegree = m + n := by
    have hlt : (C K₀ : Polynomial ℤ).natDegree <
        ((X - C c₁) ^ m * (X - C c₃) ^ n : Polynomial ℤ).natDegree := by
      rw [natDegree_C, hprod_deg]; omega
    exact (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hprod_deg
  have hf_lead : f.leadingCoeff = 1 := by
    have hlt : (C K₀ : Polynomial ℤ).natDegree <
        ((X - C c₁) ^ m * (X - C c₃) ^ n : Polynomial ℤ).natDegree := by
      rw [natDegree_C, hprod_deg]; omega
    rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt)]
    exact hprod_monic.leadingCoeff
  have hc2_monic : ((X - C c₂) ^ 2 : Polynomial ℤ).Monic := (monic_X_sub_C c₂).pow 2
  have hc2_deg : ((X - C c₂) ^ 2 : Polynomial ℤ).natDegree = 2 := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hH_ne : H ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hf_eq
    have := congrArg Polynomial.natDegree hf_eq
    rw [hf_deg, natDegree_zero] at this
    omega
  have hH_deg : H.natDegree = m + n - 2 := by
    have h1 := congrArg Polynomial.natDegree hf_eq
    rw [hf_deg, natDegree_mul hc2_monic.ne_zero hH_ne, hc2_deg] at h1
    omega
  have hH_lead : H.leadingCoeff = 1 := by
    have h1 := congrArg Polynomial.leadingCoeff hf_eq
    rw [hf_lead, leadingCoeff_mul, hc2_monic.leadingCoeff, one_mul] at h1
    exact h1.symm
  exact ⟨H, hH_deg, hH_lead, hf_eq⟩

private lemma int_poly_eval_abs_le (f : Polynomial ℤ) (T : ℕ) (hT : 1 ≤ T) :
    (f.eval (T : ℤ)).natAbs ≤
      (∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).natAbs) * T ^ f.natDegree := by
  have heval : f.eval (T : ℤ) = ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * (T : ℤ) ^ i := by
    rw [eval_eq_sum_range]
  have habs : ((f.eval (T : ℤ)).natAbs : ℤ) ≤
      ((∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).natAbs) * T ^ f.natDegree : ℕ) := by
    rw [← Int.abs_eq_natAbs, heval]
    calc |∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * (T : ℤ) ^ i|
        ≤ ∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i * (T : ℤ) ^ i| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i).natAbs : ℤ) * (T : ℤ) ^ i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [abs_mul, Int.abs_eq_natAbs, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg T) i)]
      _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i).natAbs : ℤ) * (T : ℤ) ^ f.natDegree := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mem_range] at hi
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact_mod_cast Nat.pow_le_pow_right hT (Nat.lt_succ_iff.mp hi)
      _ = (∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i).natAbs : ℤ)) * (T : ℤ) ^ f.natDegree := by
            rw [Finset.sum_mul]
      _ = ((∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).natAbs) * T ^ f.natDegree : ℕ) := by
            push_cast; rfl
  exact_mod_cast habs

private lemma int_poly_eval_lower (f : Polynomial ℤ) (hlead : 0 < f.leadingCoeff) :
    ∃ N : ℕ, ∀ T : ℕ, N ≤ T → (T ^ f.natDegree : ℤ) ≤ 2 * f.eval (T : ℤ) := by
  by_cases hd : f.natDegree = 0
  · refine ⟨1, fun T _ => ?_⟩
    rw [hd, pow_zero]
    have hf : f = C f.leadingCoeff := by
      rw [leadingCoeff, hd]; exact eq_C_of_natDegree_eq_zero hd
    rw [hf, eval_C]; omega
  · let S : ℕ := ∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs
    refine ⟨max 1 (2 * S), fun T hT => ?_⟩
    have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
    have hT2S : 2 * S ≤ T := (le_max_right _ _).trans hT
    have heval : f.eval (T : ℤ) =
        f.leadingCoeff * (T : ℤ) ^ f.natDegree +
          ∑ i ∈ Finset.range f.natDegree, f.coeff i * (T : ℤ) ^ i := by
      rw [eval_eq_sum_range, Finset.sum_range_succ, leadingCoeff, add_comm]
    have htail : |∑ i ∈ Finset.range f.natDegree, f.coeff i * (T : ℤ) ^ i| ≤
        (S : ℤ) * (T : ℤ) ^ (f.natDegree - 1) := by
      calc |∑ i ∈ Finset.range f.natDegree, f.coeff i * (T : ℤ) ^ i|
          ≤ ∑ i ∈ Finset.range f.natDegree, |f.coeff i * (T : ℤ) ^ i| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range f.natDegree, ((f.coeff i).natAbs : ℤ) * (T : ℤ) ^ i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [abs_mul, Int.abs_eq_natAbs, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg T) i)]
        _ ≤ ∑ i ∈ Finset.range f.natDegree, ((f.coeff i).natAbs : ℤ) * (T : ℤ) ^ (f.natDegree - 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [Finset.mem_range] at hi
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              exact_mod_cast Nat.pow_le_pow_right hT1 (by omega)
        _ = (S : ℤ) * (T : ℤ) ^ (f.natDegree - 1) := by
              rw [← Finset.sum_mul]; push_cast [S]; rfl
    have h2S : 2 * ((S : ℤ) * (T : ℤ) ^ (f.natDegree - 1)) ≤ (T : ℤ) ^ f.natDegree := by
      have h1 : (2 * S : ℤ) * (T : ℤ) ^ (f.natDegree - 1) ≤ (T : ℤ) * (T : ℤ) ^ (f.natDegree - 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hT2S) (pow_nonneg (Nat.cast_nonneg T) _)
      have h2 : (T : ℤ) * (T : ℤ) ^ (f.natDegree - 1) = (T : ℤ) ^ f.natDegree := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)]
      linarith
    have hlead1 : (1 : ℤ) ≤ f.leadingCoeff := by omega
    have hlead_mul : (T : ℤ) ^ f.natDegree ≤ f.leadingCoeff * (T : ℤ) ^ f.natDegree := by
      simpa using mul_le_mul_of_nonneg_right hlead1 (pow_nonneg (Nat.cast_nonneg T) f.natDegree)
    have htail_neg : -((S : ℤ) * (T : ℤ) ^ (f.natDegree - 1)) ≤
        ∑ i ∈ Finset.range f.natDegree, f.coeff i * (T : ℤ) ^ i := (abs_le.mp htail).1
    rw [heval]; linarith

private lemma real_siegel_bound {D : ℕ} {C_tot x_val : ℝ}
    (hD : 2 ≤ D) (hC : 0 < C_tot) (hx_ge1 : 1 ≤ x_val)
    (hlt : x_val ^ ((2 * D : ℕ) : ℝ) <
      C_tot * (x_val ^ ((2 * (D : ℝ)) - 1 / 2)) ^ (1 + 1 / (8 * (D : ℝ)))) :
    x_val < C_tot ^ (4 : ℕ) := by
  have hx_pos : 0 < x_val := lt_of_lt_of_le zero_lt_one hx_ge1
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hexp_le : (2 * (D : ℝ) - 1 / 2) * (1 + 1 / (8 * (D : ℝ))) ≤ 2 * (D : ℝ) - 1 / 4 := by
    have heq : (2 * (D : ℝ) - 1 / 2) * (1 + 1 / (8 * (D : ℝ))) =
        2 * (D : ℝ) - 1 / 4 - 1 / (16 * (D : ℝ)) := by
      field_simp [hD_pos.ne']; ring
    rw [heq]
    have hpos : 0 < 1 / (16 * (D : ℝ)) := by positivity
    linarith
  have h1 : x_val ^ (2 * (D : ℝ)) < C_tot * x_val ^ (2 * (D : ℝ) - 1 / 4) := by
    have h2 : (x_val ^ (2 * (D : ℝ) - 1 / 2)) ^ (1 + 1 / (8 * (D : ℝ))) ≤
        x_val ^ (2 * (D : ℝ) - 1 / 4) := by
      rw [← Real.rpow_mul hx_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hx_ge1 hexp_le
    have hcast : ((2 * D : ℕ) : ℝ) = 2 * (D : ℝ) := by push_cast; ring
    rw [hcast] at hlt
    exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left h2 hC.le)
  have h14 : x_val ^ (1 / 4 : ℝ) < C_tot := by
    have hmul := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hx_pos (-(2 * (D : ℝ) - 1 / 4)))
    rw [← Real.rpow_add hx_pos,
      show 2 * (D : ℝ) + -(2 * (D : ℝ) - 1 / 4) = 1 / 4 by ring] at hmul
    rw [mul_assoc, ← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
    exact hmul
  have h4 := pow_lt_pow_left₀ h14 (Real.rpow_nonneg hx_pos.le _) (by decide : 4 ≠ 0)
  rw [← Real.rpow_natCast (x_val ^ (1 / 4 : ℝ)), ← Real.rpow_mul hx_pos.le,
    show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one] at h4
  exact h4

private lemma half_sub_natAbs {T_nat : ℕ} {T c : ℤ} (hT : (T_nat : ℤ) = T)
    (h : 2 * c.natAbs ≤ T_nat) : T_nat ≤ 2 * (T - c).natAbs := by
  have h1 : (T_nat : ℤ) ≤ 2 * (T - c) := by omega
  have h2 : 0 ≤ T - c := by omega
  have h3 : ((T - c).natAbs : ℤ) = T - c := Int.natAbs_of_nonneg h2
  omega

private lemma siegel_y_le {A B x y : ℤ}
    (hy : y ^ 2 = x ^ 3 + A * x ^ 2 + B * x)
    (hx_AB : A.natAbs + B.natAbs + 1 ≤ x.natAbs) :
    (y.natAbs : ℝ) ≤ 2 * (x.natAbs : ℝ) ^ (3 / 2 : ℝ) := by
  have hx_pos : 0 < x.natAbs := by omega
  have hx_pos_R : (0 : ℝ) < x.natAbs := Nat.cast_pos.mpr hx_pos
  have hy2_le : y.natAbs ^ 2 ≤ 4 * x.natAbs ^ 3 := by
    have h1 : (y ^ 2).natAbs ≤ (x ^ 3).natAbs + (A * x ^ 2).natAbs + (B * x).natAbs := by
      rw [hy]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)
    simp only [Int.natAbs_pow, Int.natAbs_mul] at h1
    have h2 : A.natAbs * x.natAbs ^ 2 ≤ x.natAbs ^ 3 := by
      calc A.natAbs * x.natAbs ^ 2 ≤ x.natAbs * x.natAbs ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = x.natAbs ^ 3 := by ring
    have h3 : B.natAbs * x.natAbs ≤ x.natAbs ^ 3 := by
      have hBx : B.natAbs ≤ x.natAbs ^ 2 :=
        le_trans (by omega : B.natAbs ≤ x.natAbs) (Nat.le_self_pow (by decide) _)
      calc B.natAbs * x.natAbs ≤ x.natAbs ^ 2 * x.natAbs := Nat.mul_le_mul_right _ hBx
        _ = x.natAbs ^ 3 := by ring
    omega
  have hrhs_sq : (2 * (x.natAbs : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 4 * (x.natAbs : ℝ) ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast ((x.natAbs : ℝ) ^ (3 / 2 : ℝ)),
      ← Real.rpow_mul hx_pos_R.le,
      show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hy2_R : (y.natAbs : ℝ) ^ 2 ≤ (2 * (x.natAbs : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [hrhs_sq]; exact_mod_cast hy2_le
  nlinarith only [hy2_R, Real.rpow_nonneg hx_pos_R.le (3 / 2 : ℝ), Nat.cast_nonneg (α := ℝ) y.natAbs]

private lemma siegel_rad_le {m n u_abs v_abs w_abs t1 t2 t3 s1 s2 y_abs h_abs : ℕ}
    (hu : u_abs = t1 ^ m * t3 ^ n)
    (hv : v_abs = m ^ m * n ^ n)
    (hw : w_abs = t2 ^ 2 * h_abs)
    (hprod : t1 * t2 * t3 = 16 * s1 ^ 2 * s2 * y_abs ^ 2)
    (hR_pos : 0 < 2 * m * n * s1 * s2 * y_abs * h_abs) :
    radical (u_abs * v_abs * w_abs) ≤ 2 * m * n * s1 * s2 * y_abs * h_abs := by
  let R := 2 * m * n * s1 * s2 * y_abs * h_abs
  have hsub : (u_abs * v_abs * w_abs).primeFactors ⊆ R.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    refine ⟨hp.1, ?_, hR_pos.ne'⟩
    have hTc_dvd : ∀ d : ℕ, d ∣ t1 * t2 * t3 → p ∣ d → p ∣ R := by
      intro d hd hpd
      have h1 : p ∣ 16 * s1 ^ 2 * s2 * y_abs ^ 2 := hprod ▸ hpd.trans hd
      dsimp only [R]
      rcases hp.1.dvd_mul.mp h1 with h123 | hy2
      · rcases hp.1.dvd_mul.mp h123 with h12 | hs2
        · rcases hp.1.dvd_mul.mp h12 with h16 | hs12
          · have hp2 : p ∣ 2 := hp.1.dvd_of_dvd_pow (show p ∣ 2 ^ 4 by simpa using h16)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp2 _) _) _) _) _) _
          · have hps1 : p ∣ s1 := hp.1.dvd_of_dvd_pow hs12
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right hps1 _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hs2 _) _) _
      · have hpy : p ∣ y_abs := hp.1.dvd_of_dvd_pow hy2
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpy _) _
    rcases hp.1.dvd_mul.mp hp.2.1 with huv | hw'
    · rcases hp.1.dvd_mul.mp huv with hu' | hv'
      · rw [hu] at hu'
        rcases hp.1.dvd_mul.mp hu' with h1 | h3
        · exact hTc_dvd t1 (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (hp.1.dvd_of_dvd_pow h1)
        · exact hTc_dvd t3 (dvd_mul_left _ _) (hp.1.dvd_of_dvd_pow h3)
      · rw [hv] at hv'
        rcases hp.1.dvd_mul.mp hv' with hm' | hn'
        · have hpm : p ∣ m := hp.1.dvd_of_dvd_pow hm'
          dsimp only [R]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpm _) _) _) _) _) _
        · have hpn : p ∣ n := hp.1.dvd_of_dvd_pow hn'
          dsimp only [R]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpn _) _) _) _) _
    · rw [hw] at hw'
      rcases hp.1.dvd_mul.mp hw' with h2 | hHT
      · exact hTc_dvd t2 (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (hp.1.dvd_of_dvd_pow h2)
      · exact dvd_mul_of_dvd_right hHT _
  exact (radical_mono_primeFactors hsub).trans (radical_le_self hR_pos)

private lemma case_A_ne_zero (A B : ℤ) (hA : A ≠ 0) (hB : B ≠ 0) (hdisc : A ^ 2 ≠ 4 * B) :
    {x : ℤ | ∃ y : ℤ, y ^ 2 = x ^ 3 + A * x ^ 2 + B * x}.Finite := by
  have h01 : (0 : ℤ) ≠ A ^ 2 - 4 * B := by intro h; exact hdisc (by linarith)
  have h02 : (0 : ℤ) ≠ A ^ 2 := (pow_ne_zero 2 hA).symm
  have h12 : A ^ 2 - 4 * B ≠ A ^ 2 := by intro h; exact hB (by linarith)
  obtain ⟨c₁, c₂, c₃, h12_lt, h23_lt, hsort⟩ := sort_three_distinct h01 h02 h12
  set m : ℕ := (c₂ - c₁).toNat
  set n : ℕ := (c₃ - c₂).toNat
  set D : ℕ := m + n
  have hm_pos : 0 < m := by omega
  have hn_pos : 0 < n := by omega
  have hD : 2 ≤ D := by omega
  have hD_pos_R : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  obtain ⟨H, hH_deg, hH_lead, hH_eq⟩ := double_root_belyi_int h12_lt h23_lt
  obtain ⟨N_H, hN_H⟩ := int_poly_eval_lower H (by omega)
  set C_H : ℕ := ∑ i ∈ Finset.range (H.natDegree + 1), (H.coeff i).natAbs
  have hCH_pos : 0 < C_H := by
    have hmem : H.natDegree ∈ Finset.range (H.natDegree + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_self _)
    have hlead_pos : 0 < (H.coeff H.natDegree).natAbs := by
      have : H.coeff H.natDegree = H.leadingCoeff := rfl
      omega
    exact lt_of_lt_of_le hlead_pos
      (Finset.single_le_sum (f := fun i => (H.coeff i).natAbs) (fun _ _ => Nat.zero_le _) hmem)
  set ε : ℝ := 1 / (8 * (D : ℝ))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨K, hK_pos, habc⟩ := abc_lt_constant_mul_coprime ε hε_pos
  set M_c : ℕ := m ^ m * n ^ n
  have hMc_pos : 0 < M_c := by positivity
  set C_rad : ℝ := ((2 * m * n * 3 * 2 * 2 * C_H * 9 ^ (D - 2) : ℕ) : ℝ)
  have hCrad_pos : 0 < C_rad := by
    dsimp only [C_rad]
    exact_mod_cast (show 0 < 2 * m * n * 3 * 2 * 2 * C_H * 9 ^ (D - 2) by positivity)
  set C_tot : ℝ := (2 : ℝ) ^ D * (M_c : ℝ) * K * C_rad ^ (1 + ε)
  have hCtot_pos : 0 < C_tot := by positivity
  obtain ⟨N_big, hN_big⟩ := exists_nat_gt (C_tot ^ (4 : ℕ))
  set N₀ : ℕ :=
    max (max (A.natAbs + B.natAbs + 1) (2 * (c₁.natAbs + c₃.natAbs) + 2))
        (max N_H N_big)
  refine set_finite_of_natAbs_bdd ⟨N₀, ?_⟩
  rintro x ⟨y, hy⟩
  by_contra hgt
  have hx_N₀ : N₀ < x.natAbs := by omega
  have hx_AB : A.natAbs + B.natAbs + 1 ≤ x.natAbs :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx_N₀.le
  have hx_c : 2 * (c₁.natAbs + c₃.natAbs) + 2 ≤ x.natAbs :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx_N₀.le
  have hx_NH : N_H ≤ x.natAbs :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx_N₀.le
  have hx_big : N_big < x.natAbs :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hx_N₀
  have hx_pos : 0 < x.natAbs := by omega
  have hx_ge1 : (1 : ℝ) ≤ x.natAbs := by exact_mod_cast hx_pos
  have hx_pos_R : (0 : ℝ) < x.natAbs := Nat.cast_pos.mpr hx_pos
  set T_nat : ℕ := (2 * x + A).natAbs ^ 2
  set T : ℤ := (2 * x + A) ^ 2
  have hT_cast : (T_nat : ℤ) = T := by
    dsimp only [T_nat, T]; rw [Nat.cast_pow, Int.natAbs_sq]
  have h2xA_lo : x.natAbs ≤ (2 * x + A).natAbs := by omega
  have h2xA_hi : (2 * x + A).natAbs ≤ 3 * x.natAbs := by omega
  have hxA_pos : 0 < (x + A).natAbs := by omega
  have hxA_hi : (x + A).natAbs ≤ 2 * x.natAbs := by omega
  have hT_lo : x.natAbs ^ 2 ≤ T_nat := Nat.pow_le_pow_left h2xA_lo 2
  have hT_hi : T_nat ≤ 9 * x.natAbs ^ 2 := by
    calc T_nat = (2 * x + A).natAbs ^ 2 := rfl
      _ ≤ (3 * x.natAbs) ^ 2 := Nat.pow_le_pow_left h2xA_hi 2
      _ = 9 * x.natAbs ^ 2 := by ring
  have hT_ge_NH : N_H ≤ T_nat := le_trans hx_NH (le_trans (Nat.le_self_pow (by decide) _) hT_lo)
  have hT_ge1 : 1 ≤ T_nat := le_trans (Nat.one_le_pow 2 _ hx_pos) hT_lo
  have hx_ne : x ≠ 0 := Int.natAbs_ne_zero.mp hx_pos.ne'
  have hquad_ne : x ^ 2 + A * x + B ≠ 0 := by
    intro h0
    have h0' : x ^ 2 + (A * x + B) = 0 := (add_assoc _ _ _).symm.trans h0
    have h1 : (x ^ 2).natAbs = (-(A * x + B)).natAbs :=
      congrArg Int.natAbs (eq_neg_of_add_eq_zero_left h0')
    rw [Int.natAbs_pow, Int.natAbs_neg] at h1
    have h2 : (A * x + B).natAbs ≤ A.natAbs * x.natAbs + B.natAbs := by
      calc (A * x + B).natAbs ≤ (A * x).natAbs + B.natAbs := Int.natAbs_add_le _ _
        _ = A.natAbs * x.natAbs + B.natAbs := by rw [Int.natAbs_mul]
    have h3 : A.natAbs * x.natAbs + B.natAbs < x.natAbs ^ 2 := by
      have hB_le : B.natAbs ≤ B.natAbs * x.natAbs := Nat.le_mul_of_pos_right _ hx_pos
      calc A.natAbs * x.natAbs + B.natAbs
          ≤ A.natAbs * x.natAbs + B.natAbs * x.natAbs := Nat.add_le_add_left hB_le _
        _ = (A.natAbs + B.natAbs) * x.natAbs := (Nat.add_mul _ _ _).symm
        _ < x.natAbs * x.natAbs := Nat.mul_lt_mul_of_pos_right (by omega) hx_pos
        _ = x.natAbs ^ 2 := (pow_two _).symm
    omega
  have hy_ne : y ≠ 0 := by
    intro h0
    have h1 : x * (x ^ 2 + A * x + B) = 0 := by
      have h2 : x ^ 3 + A * x ^ 2 + B * x = 0 := by
        rw [← hy, h0, zero_pow (by decide : 2 ≠ 0)]
      calc x * (x ^ 2 + A * x + B) = x ^ 3 + A * x ^ 2 + B * x := by ring
        _ = 0 := h2
    rcases mul_eq_zero.mp h1 with hx0 | hq0
    · exact hx_ne hx0
    · exact hquad_ne hq0
  have hy_pos : 0 < y.natAbs := Int.natAbs_pos.mpr hy_ne
  have hprod_c :
      (T - c₁) * (T - c₂) * (T - c₃) = 16 * (2 * x + A) ^ 2 * (x + A) * y ^ 2 := by
    rw [hsort T]
    dsimp only [T]
    have hy' : x * (x ^ 2 + A * x + B) = y ^ 2 := by rw [hy]; ring
    calc ((2 * x + A) ^ 2 - 0) * ((2 * x + A) ^ 2 - (A ^ 2 - 4 * B)) * ((2 * x + A) ^ 2 - A ^ 2)
        = 16 * (2 * x + A) ^ 2 * (x + A) * (x * (x ^ 2 + A * x + B)) := by ring
      _ = 16 * (2 * x + A) ^ 2 * (x + A) * y ^ 2 := by rw [hy']
  have hprod_c_ne : (T - c₁) * (T - c₂) * (T - c₃) ≠ 0 := by
    rw [hprod_c]
    have h2xA_ne : 2 * x + A ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
    have hxA_ne : x + A ≠ 0 := Int.natAbs_ne_zero.mp hxA_pos.ne'
    positivity
  have hTc1_ne : T - c₁ ≠ 0 := fun h => hprod_c_ne (by simp [h])
  have hTc2_ne : T - c₂ ≠ 0 := fun h => hprod_c_ne (by simp [h])
  have hTc3_ne : T - c₃ ≠ 0 := fun h => hprod_c_ne (by simp [h])
  have hHT_low : (T_nat ^ H.natDegree : ℤ) ≤ 2 * H.eval T := by
    rw [← hT_cast]; exact hN_H T_nat hT_ge_NH
  have hHT_pos : 0 < H.eval T := by
    have : (0 : ℤ) < (T_nat ^ H.natDegree : ℤ) := pow_pos (by omega) _
    omega
  have hHT_abs_pos : 0 < (H.eval T).natAbs := Int.natAbs_pos.mpr hHT_pos.ne'
  set u : ℤ := (T - c₁) ^ m * (T - c₃) ^ n
  set v : ℤ := -((-1 : ℤ) ^ n * (m : ℤ) ^ m * (n : ℤ) ^ n)
  set w : ℤ := (T - c₂) ^ 2 * H.eval T
  have hu_ne : u ≠ 0 := mul_ne_zero (pow_ne_zero m hTc1_ne) (pow_ne_zero n hTc3_ne)
  have hv_abs : v.natAbs = M_c := by
    dsimp only [v, M_c]
    rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
      Int.natAbs_pow]
    simp
  have hv_ne : v ≠ 0 := Int.natAbs_ne_zero.mp (hv_abs.symm ▸ hMc_pos.ne')
  have hw_ne : w ≠ 0 := mul_ne_zero (pow_ne_zero 2 hTc2_ne) hHT_pos.ne'
  have hsum : u + v = w := by
    have hev := congrArg (fun p => p.eval T) hH_eq
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hev
    dsimp only [u, v, w]
    rw [← sub_eq_add_neg]
    exact hev
  have hu_low : x.natAbs ^ (2 * D) ≤ 2 ^ D * u.natAbs := by
    have hTc1_ge : x.natAbs ^ 2 ≤ 2 * (T - c₁).natAbs := by
      have hsq : 2 * c₁.natAbs ≤ T_nat :=
        le_trans (le_trans (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _))
          (le_trans (Nat.le_add_right _ 2) hx_c)) (Nat.le_self_pow (by decide) _)) hT_lo
      exact hT_lo.trans (half_sub_natAbs hT_cast hsq)
    have hTc3_ge : x.natAbs ^ 2 ≤ 2 * (T - c₃).natAbs := by
      have hsq : 2 * c₃.natAbs ≤ T_nat :=
        le_trans (le_trans (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_add_left _ _))
          (le_trans (Nat.le_add_right _ 2) hx_c)) (Nat.le_self_pow (by decide) _)) hT_lo
      exact hT_lo.trans (half_sub_natAbs hT_cast hsq)
    have hm_pow := Nat.pow_le_pow_left hTc1_ge m
    have hn_pow := Nat.pow_le_pow_left hTc3_ge n
    have hmul := Nat.mul_le_mul hm_pow hn_pow
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hmul
    have hu_abs : u.natAbs = (T - c₁).natAbs ^ m * (T - c₃).natAbs ^ n := by
      dsimp only [u]; rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    rw [hu_abs]
    calc x.natAbs ^ (2 * D) = x.natAbs ^ (2 * m) * x.natAbs ^ (2 * n) := by
          rw [← pow_add]; congr 1; dsimp only [D]; ring
      _ ≤ 2 ^ m * (T - c₁).natAbs ^ m * (2 ^ n * (T - c₃).natAbs ^ n) := hmul
      _ = 2 ^ D * ((T - c₁).natAbs ^ m * (T - c₃).natAbs ^ n) := by
          dsimp only [D]; rw [pow_add]; ring
  set R_nat : ℕ := 2 * m * n * (2 * x + A).natAbs * (x + A).natAbs * y.natAbs * (H.eval T).natAbs
  have hR_pos : 0 < R_nat := by
    have h2xA_pos : 0 < (2 * x + A).natAbs := lt_of_lt_of_le hx_pos h2xA_lo
    dsimp only [R_nat]
    positivity
  have hrad_le : radical (u.natAbs * v.natAbs * w.natAbs) ≤ R_nat := by
    have hu_abs : u.natAbs = (T - c₁).natAbs ^ m * (T - c₃).natAbs ^ n := by
      dsimp only [u]; rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    have hw_abs : w.natAbs = (T - c₂).natAbs ^ 2 * (H.eval T).natAbs := by
      dsimp only [w]; rw [Int.natAbs_mul, Int.natAbs_pow]
    have hprod_abs : (T - c₁).natAbs * (T - c₂).natAbs * (T - c₃).natAbs =
        16 * (2 * x + A).natAbs ^ 2 * (x + A).natAbs * y.natAbs ^ 2 := by
      have h1 := congrArg Int.natAbs hprod_c
      simp only [Int.natAbs_mul, Int.natAbs_pow] at h1
      exact h1
    exact siegel_rad_le hu_abs hv_abs hw_abs hprod_abs hR_pos
  have hy_le : (y.natAbs : ℝ) ≤ 2 * (x.natAbs : ℝ) ^ (3 / 2 : ℝ) := siegel_y_le hy hx_AB
  have hHT_le : (H.eval T).natAbs ≤ C_H * 9 ^ (D - 2) * x.natAbs ^ (2 * (D - 2)) := by
    have h1 : (H.eval T).natAbs ≤ C_H * T_nat ^ (D - 2) := by
      rw [← hT_cast]
      simpa [C_H, hH_deg] using int_poly_eval_abs_le H T_nat hT_ge1
    calc (H.eval T).natAbs ≤ C_H * T_nat ^ (D - 2) := h1
      _ ≤ C_H * (9 * x.natAbs ^ 2) ^ (D - 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_hi _)
      _ = C_H * 9 ^ (D - 2) * x.natAbs ^ (2 * (D - 2)) := by
          rw [mul_pow, ← pow_mul]; ring
  have hrad_R : (radical (u.natAbs * v.natAbs * w.natAbs) : ℝ) ≤
      C_rad * (x.natAbs : ℝ) ^ (2 * (D : ℝ) - 1 / 2) := by
    have hnat_part :
        2 * m * n * (2 * x + A).natAbs * (x + A).natAbs * (H.eval T).natAbs ≤
          2 * m * n * 3 * 2 * C_H * 9 ^ (D - 2) * x.natAbs ^ (2 * (D - 2) + 2) := by
      have h1 := Nat.mul_le_mul h2xA_hi hxA_hi
      have h2 := Nat.mul_le_mul h1 hHT_le
      have h3 := Nat.mul_le_mul_left (2 * m * n) h2
      calc 2 * m * n * (2 * x + A).natAbs * (x + A).natAbs * (H.eval T).natAbs
          = 2 * m * n * ((2 * x + A).natAbs * (x + A).natAbs * (H.eval T).natAbs) := by ring
        _ ≤ 2 * m * n * (3 * x.natAbs * (2 * x.natAbs) *
              (C_H * 9 ^ (D - 2) * x.natAbs ^ (2 * (D - 2)))) := h3
        _ = 2 * m * n * 3 * 2 * C_H * 9 ^ (D - 2) *
              (x.natAbs ^ (2 * (D - 2)) * x.natAbs ^ 2) := by ring
        _ = 2 * m * n * 3 * 2 * C_H * 9 ^ (D - 2) * x.natAbs ^ (2 * (D - 2) + 2) := by
              rw [← pow_add]
    have hR_eq : (R_nat : ℝ) =
        ((2 * m * n * (2 * x + A).natAbs * (x + A).natAbs * (H.eval T).natAbs : ℕ) : ℝ) *
          (y.natAbs : ℝ) := by
      dsimp only [R_nat]; push_cast; ring
    have hpow_comb :
        (x.natAbs : ℝ) ^ (2 * (D - 2) + 2 : ℕ) * (x.natAbs : ℝ) ^ (3 / 2 : ℝ) =
          (x.natAbs : ℝ) ^ (2 * (D : ℝ) - 1 / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx_pos_R]
      congr 1
      have hD2 : (D - 2 : ℕ) + 2 = D := Nat.sub_add_cancel hD
      have hD2_R : ((D - 2 : ℕ) : ℝ) + 2 = (D : ℝ) := by exact_mod_cast hD2
      push_cast
      linarith only [hD2_R]
    calc (radical (u.natAbs * v.natAbs * w.natAbs) : ℝ) ≤ (R_nat : ℝ) := by exact_mod_cast hrad_le
      _ = ((2 * m * n * (2 * x + A).natAbs * (x + A).natAbs * (H.eval T).natAbs : ℕ) : ℝ) *
            (y.natAbs : ℝ) := hR_eq
      _ ≤ ((2 * m * n * 3 * 2 * C_H * 9 ^ (D - 2) * x.natAbs ^ (2 * (D - 2) + 2) : ℕ) : ℝ) *
            (2 * (x.natAbs : ℝ) ^ (3 / 2 : ℝ)) :=
          mul_le_mul (by exact_mod_cast hnat_part) hy_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = C_rad * ((x.natAbs : ℝ) ^ (2 * (D - 2) + 2 : ℕ) * (x.natAbs : ℝ) ^ (3 / 2 : ℝ)) := by
          dsimp only [C_rad]; push_cast; ring
      _ = C_rad * (x.natAbs : ℝ) ^ (2 * (D : ℝ) - 1 / 2) := by rw [hpow_comb]
  have habc_x := abc_int_triple hε_pos habc hu_ne hv_ne hw_ne hsum
  have hg_le : (Nat.gcd u.natAbs v.natAbs : ℝ) ≤ (M_c : ℝ) := by
    have h1 : Nat.gcd u.natAbs v.natAbs ≤ M_c :=
      (Nat.le_of_dvd (hv_abs.symm ▸ hMc_pos) (Nat.gcd_dvd_right u.natAbs v.natAbs)).trans_eq hv_abs
    exact_mod_cast h1
  have hu_le_max : (u.natAbs : ℝ) ≤ ((max u.natAbs (max v.natAbs w.natAbs) : ℕ) : ℝ) := by
    exact_mod_cast le_max_left u.natAbs (max v.natAbs w.natAbs)
  have hu_low_R : (x.natAbs : ℝ) ^ ((2 * D : ℕ) : ℝ) ≤ (2 : ℝ) ^ D * (u.natAbs : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hu_low
  have hmain_lt :
      (x.natAbs : ℝ) ^ ((2 * D : ℕ) : ℝ) <
        C_tot * ((x.natAbs : ℝ) ^ (2 * (D : ℝ) - 1 / 2)) ^ (1 + ε) := by
    have hrad_pow :
        (radical (u.natAbs * v.natAbs * w.natAbs) : ℝ) ^ (1 + ε) ≤
          C_rad ^ (1 + ε) * ((x.natAbs : ℝ) ^ (2 * (D : ℝ) - 1 / 2)) ^ (1 + ε) := by
      calc (radical (u.natAbs * v.natAbs * w.natAbs) : ℝ) ^ (1 + ε)
          ≤ (C_rad * (x.natAbs : ℝ) ^ (2 * (D : ℝ) - 1 / 2)) ^ (1 + ε) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_R (by positivity)
        _ = C_rad ^ (1 + ε) * ((x.natAbs : ℝ) ^ (2 * (D : ℝ) - 1 / 2)) ^ (1 + ε) :=
              Real.mul_rpow hCrad_pos.le (Real.rpow_nonneg hx_pos_R.le _)
    have h2D_pos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
    calc (x.natAbs : ℝ) ^ ((2 * D : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ D * (u.natAbs : ℝ) := hu_low_R
      _ ≤ (2 : ℝ) ^ D * ((max u.natAbs (max v.natAbs w.natAbs) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hu_le_max h2D_pos.le
      _ < (2 : ℝ) ^ D * ((Nat.gcd u.natAbs v.natAbs : ℝ) * K *
            (radical (u.natAbs * v.natAbs * w.natAbs) : ℝ) ^ (1 + ε)) :=
            mul_lt_mul_of_pos_left habc_x h2D_pos
      _ ≤ (2 : ℝ) ^ D * ((M_c : ℝ) * K *
            (C_rad ^ (1 + ε) * ((x.natAbs : ℝ) ^ (2 * (D : ℝ) - 1 / 2)) ^ (1 + ε))) := by
            have h1 : (Nat.gcd u.natAbs v.natAbs : ℝ) * K ≤ (M_c : ℝ) * K :=
              mul_le_mul_of_nonneg_right hg_le hK_pos.le
            have h2 := mul_le_mul h1 hrad_pow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
            exact mul_le_mul_of_nonneg_left h2 h2D_pos.le
      _ = C_tot * ((x.natAbs : ℝ) ^ (2 * (D : ℝ) - 1 / 2)) ^ (1 + ε) := by
            dsimp only [C_tot]; ring
  have hx_lt := real_siegel_bound hD hCtot_pos hx_ge1 hmain_lt
  have hN_lt : (N_big : ℝ) < (x.natAbs : ℝ) := by exact_mod_cast hx_big
  linarith only [hx_lt, hN_lt, hN_big]

/-- **Siegel Finiteness for `y² = x³ + A x² + B x`** (`B ≠ 0`, `A² ≠ 4 B`),
proved unconditionally from `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`. -/
theorem siegel_cubic (A B : ℤ) (hB : B ≠ 0) (hdisc : A ^ 2 ≠ 4 * B) :
    {x : ℤ | ∃ y : ℤ, y ^ 2 = x ^ 3 + A * x ^ 2 + B * x}.Finite := by
  by_cases hA : A = 0
  · subst hA; simpa only [zero_mul, add_zero] using case_A_zero B hB
  · exact case_A_ne_zero A B hA hB hdisc

/-! ## Section 3 · Fixed-Factor and Bounded-`i` (Row-4) Finiteness for `k² + C = F_i * F_j` -/

private lemma lucas_identity_int (j : ℕ) :
    (2 * (Nat.fib (j + 1) : ℤ) - (Nat.fib j : ℤ)) ^ 2 - 5 * (Nat.fib j : ℤ) ^ 2 =
      4 * (-1 : ℤ) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    change (2 * (Nat.fib (j + 2) : ℤ) - (Nat.fib (j + 1) : ℤ)) ^ 2 -
      5 * (Nat.fib (j + 1) : ℤ) ^ 2 = 4 * (-1 : ℤ) ^ (j + 1)
    rw [Nat.fib_add_two, pow_succ (-1 : ℤ) j]
    push_cast
    linear_combination -ih

private lemma five_mul_sq_ne_four_mul_sq {a c : ℤ} (hc : 0 < c) : 5 * c ^ 2 ≠ 4 * a ^ 2 := by
  intro h
  have hq : (5 : ℚ) * (c : ℚ) ^ 2 = 4 * (a : ℚ) ^ 2 := by exact_mod_cast h
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hs : IsSquare (5 : ℚ) := by
    refine ⟨2 * (a : ℚ) / c, ?_⟩
    field_simp [hcq]
    nlinarith only [hq]
  exact (by decide : Nat.Prime 5).not_isSquare (Rat.isSquare_natCast_iff.mp hs)

private lemma cubic_nonsingular_for_product {a c e : ℤ} (ha : 0 < a) (hc : 0 < c)
    (he : e = 1 ∨ e = -1) :
    25 * c ^ 2 + 20 * e * a ^ 2 ≠ 0 ∧ (10 * c) ^ 2 ≠ 4 * (25 * c ^ 2 + 20 * e * a ^ 2) := by
  have ha2 : 0 < a ^ 2 := by positivity
  have hc2 : 0 < c ^ 2 := by positivity
  have hne := five_mul_sq_ne_four_mul_sq (a := a) hc
  rcases he with rfl | rfl <;> constructor <;> intro h <;> first
    | apply hne; nlinarith only [h]
    | nlinarith only [h, ha2, hc2]

private lemma cubic_point_of_product {k a c : ℤ} {j : ℕ}
    (heq : k ^ 2 + c = a * (Nat.fib j : ℤ)) :
    ∃ y : ℤ, y ^ 2 = (5 * k ^ 2) ^ 3 + 10 * c * (5 * k ^ 2) ^ 2 +
      (25 * c ^ 2 + 20 * (-1 : ℤ) ^ j * a ^ 2) * (5 * k ^ 2) := by
  let L : ℤ := 2 * (Nat.fib (j + 1) : ℤ) - (Nat.fib j : ℤ)
  have hL : L ^ 2 - 5 * (Nat.fib j : ℤ) ^ 2 = 4 * (-1 : ℤ) ^ j := lucas_identity_int j
  refine ⟨5 * k * a * L, ?_⟩
  calc (5 * k * a * L) ^ 2
      = 25 * k ^ 2 * (5 * (a * (Nat.fib j : ℤ)) ^ 2 + 4 * (-1 : ℤ) ^ j * a ^ 2) := by
          linear_combination 25 * k ^ 2 * a ^ 2 * hL
    _ = (5 * k ^ 2) ^ 3 + 10 * c * (5 * k ^ 2) ^ 2 +
          (25 * c ^ 2 + 20 * (-1 : ℤ) ^ j * a ^ 2) * (5 * k ^ 2) := by
          rw [← heq]; ring

/-- **Fixed-Factor Finiteness (`@mdunn416` cubic reduction + `siegel_cubic`):**
for EVERY `C ≥ 1` and ANY fixed factor index `i : ℕ`, there are only finitely many `k : ℕ`
(even allowing Fibonacci `k`) with `∃ j, k² + C = F_i * F_j`. -/
theorem fixed_factor_finite (C : ℕ) (hC : 1 ≤ C) (i : ℕ) :
    {k : ℕ | ∃ j : ℕ, k ^ 2 + C = Nat.fib i * Nat.fib j}.Finite := by
  let a : ℤ := Nat.fib i
  let c : ℤ := C
  have hc : 0 < c := by dsimp [c]; exact_mod_cast hC
  by_cases hz : Nat.fib i = 0
  · refine Set.finite_empty.subset ?_
    rintro k ⟨j, hj⟩
    simp [hz] at hj
    omega
  have ha : 0 < a := by dsimp [a]; exact_mod_cast Nat.pos_of_ne_zero hz
  let xs (e : ℤ) := {x : ℤ | ∃ y : ℤ, y ^ 2 = x ^ 3 + 10 * c * x ^ 2 + (25 * c ^ 2 + 20 * e * a ^ 2) * x}
  have hfin (e : ℤ) (he : e = 1 ∨ e = -1) : (xs e).Finite := by
    obtain ⟨hb, hd⟩ := cubic_nonsingular_for_product ha hc he
    exact siegel_cubic _ _ hb hd
  let f (k : ℕ) : ℤ := 5 * (k : ℤ) ^ 2
  have hinj : Function.Injective f := by
    intro u v huv
    change 5 * (u : ℤ) ^ 2 = 5 * (v : ℤ) ^ 2 at huv
    have he : u ^ 2 = v ^ 2 := by exact_mod_cast (by linarith : (u : ℤ) ^ 2 = (v : ℤ) ^ 2)
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) he
  refine Set.Finite.of_finite_image (f := f) ?_ hinj.injOn
  refine ((hfin 1 (Or.inl rfl)).union (hfin (-1) (Or.inr rfl))).subset ?_
  rintro _ ⟨k, ⟨j, hj⟩, rfl⟩
  have h : (k : ℤ) ^ 2 + c = a * (Nat.fib j : ℤ) := by dsimp [a, c]; exact_mod_cast hj
  have hp := cubic_point_of_product h
  rcases neg_one_pow_eq_or ℤ j with e | e
  · left; simpa only [xs, f, Set.mem_ofPred_eq, e] using hp
  · right; simpa only [xs, f, Set.mem_ofPred_eq, e] using hp

private lemma nat_le_fib_add_two_row4 : ∀ n : ℕ, n ≤ Nat.fib n + 2
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | n + 5 => by
    have ih1 := nat_le_fib_add_two_row4 (n + 4)
    have ih2 := nat_le_fib_add_two_row4 (n + 3)
    have h3 : 2 ≤ Nat.fib (n + 3) :=
      (show 2 = Nat.fib 3 by decide).le.trans (Nat.fib_mono (by omega))
    have hstep : Nat.fib (n + 5) = Nat.fib (n + 3) + Nat.fib (n + 4) := by
      rw [show n + 5 = (n + 3) + 2 from rfl, Nat.fib_add_two, show n + 3 + 1 = n + 4 from rfl]
    omega

/-- **Bounded-`i` (Row-4 Covering) Finiteness:**
for EVERY `C ≥ 1`, there are only finitely many `k : ℕ` with `k² + C = F_i * F_j`
and `4 * F_i² ≤ 5 * C²` (covering 100% of Row-4 odd-`j` exceptions for all `C ≥ 1`). -/
theorem finite_row4_small_i (C : ℕ) (hC : 1 ≤ C) :
    {k : ℕ | ∃ i j : ℕ, 1 ≤ i ∧ 4 * (Nat.fib i) ^ 2 ≤ 5 * C ^ 2 ∧
      k ^ 2 + C = Nat.fib i * Nat.fib j}.Finite := by
  have hfin : (⋃ i ∈ Set.Iic (2 * C + 2),
      {k : ℕ | ∃ j : ℕ, k ^ 2 + C = Nat.fib i * Nat.fib j}).Finite :=
    (Set.finite_Iic (2 * C + 2)).biUnion fun i _ => fixed_factor_finite C hC i
  refine hfin.subset ?_
  rintro k ⟨i, j, _hi, hbound, heq⟩
  have hfi_le : Nat.fib i ≤ 2 * C := by nlinarith
  have hi_le : i ≤ 2 * C + 2 := (nat_le_fib_add_two_row4 i).trans (by omega)
  exact Set.mem_biUnion hi_le ⟨j, heq⟩

end TwoBand.A245046
