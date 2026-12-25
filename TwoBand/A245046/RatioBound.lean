import TwoBand.Core.Main
import TwoBand.A245046.HeightsAndLocal

/-!
# A245046 · Effective Linear Ratio Bound `j ≤ R * i` via Averaged Two-Band Spectral Inequality

Packages `(C, a, j, k, sgn)` into `TwoBand.Core.TwoBandSpec` (`specA245046`), runs
`TwoBand.Core.two_band_spectral_height_ineq_lim` for `sgn = true` and `sgn = false`,
averages the two bounds using the sign-flip swap `placeMuIdx_not` and `profileD_avg_net_ge`
(margin `224/1000 * 1/2 - 13/10 * 1/12 = 11/3000 > 0`), and proves:

1. `j_mul_log_phi_le`: explicit effective logarithmic bound
   `j * log φ ≤ 6300 * log a + 4200 * log C + 75000`
   for EVERY `1 ≤ C, 1 ≤ a, 1 ≤ k`, `k² + C = a * Nat.fib j`, and
   `j % 2 = 0 ∨ ∀ m : ℕ, 5 * C ^ 2 ≠ 4 * a ^ 2 + 5 * m ^ 2`.
2. `ratio_bound_effective`: explicit linear index ratio bound
   `j ≤ (6300 + 3 * (4200 * C + 75000)) * i`
   for ALL `k : ℕ`, `1 ≤ i`, `k² + C = Nat.fib i * Nat.fib j` under the same Row-4 exclusion.
3. `ratio_bound_effective_large_i`: **100% hypothesis-free** corollary whenever
   `j % 2 = 0 ∨ 5 * C ^ 2 < 4 * (Nat.fib i) ^ 2` (covering 100% of even `j` and 100% of odd `j`
   with `F_i > (√5/2) C`).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.A245046

open scoped BigOperators Classical Real
open NumberField OAI.NumberTheory.Transcendence.Arith TwoBand.Core TwoBand.Height

/-! ## Section 1 · `TwoBandSpec` Packaging and Pointwise Sign-Averaged Net Bound -/

/-- Complete `TwoBand.Core.TwoBandSpec` instance for `k² + C = a * Nat.fib j` with sign `sgn`. -/
def specA245046 {C a j k : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (hk : 1 ≤ k) (sgn : Bool)
    (heq : k ^ 2 + C = a * Nat.fib j)
    (hnotRow4 : j % 2 = 0 ∨ ∀ m : ℕ, 5 * C ^ 2 ≠ 4 * a ^ 2 + 5 * m ^ 2)
    (hlarge : 2 * R_C C ≤ phiR ^ j)
    (hstab : (1 / 16 : ℝ) * Real.log (a : ℝ) + (1 / 16 : ℝ) * Real.log (R_C C) +
      (3 / 40 : ℝ) * Real.log (4 * R_C C) + (3 / 20 : ℝ) * BadSum C a j + 3 ≤
      (7 / 160 : ℝ) * (j : ℝ) * Real.log phiR) :
    TwoBandSpec where
  base := rationalBaseField hC ha j hnotRow4
  bands := nestedBandsD
  L_mat := hexMat
  hL_det := hexMat_det
  markP := markP C a j sgn
  hmarkP_ne := markP_ne_zero C a j sgn
  placeFlag := placeFlag hC ha sgn
  placeWeight := placeWeight hC ha sgn
  placeC := placeC C a j
  placeD := placeD C a j
  badPrimes := badPrimesA245046 C a j k
  hplaceWeight_nonneg := placeWeight_nonneg hC ha sgn
  hplaceC_nonneg := placeC_nonneg C a j
  hplaceSlope_pivot_ne := fun v => (placeSlope_integral_and_contact hC ha sgn v).1
  hplaceSlope_integral := fun v => (placeSlope_integral_and_contact hC ha sgn v).2.1
  hplaceSlope_contact := fun v => (placeSlope_integral_and_contact hC ha sgn v).2.2
  hplaceD_le_val_D := fun F v hv σ hσ => placeD_le_val_D F hC ha hk sgn heq v hv σ hσ
  hplaceWeight_outside := fun v hv => by
    have hnact := (not_active_of_not_mem_badPrimes hC ha hk heq hv).2
    unfold placeWeight; exact dite_eq_right hnact
  hplaceC_outside := fun v hv => by
    have hnact := (not_active_of_not_mem_badPrimes hC ha hk heq hv).2
    unfold placeC; exact ite_eq_right hnact
  hplaceD_outside := fun v hv => by
    obtain ⟨hnbad, hnact⟩ := not_active_of_not_mem_badPrimes hC ha hk heq hv
    unfold placeD; rw [ite_eq_right hnact, ite_eq_right hnbad]
  hplaceFlag_outside := fun v hv => by
    have hnact := (not_active_of_not_mem_badPrimes hC ha hk heq hv).2
    unfold placeFlag; rw [dite_eq_right hnact]; split_ifs <;> first | rfl | contradiction
  halfMassStable := fun z hz => half_mass_stability hC ha hk sgn heq hlarge hstab z hz

/-- Integrated Profile D local contribution `W_v` for sign `sgn`. -/
def placeWA245046 {C a j : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (sgn : Bool)
    (v : FinPlace (K0 C a j)) : ℝ :=
  TwoBand.Height.B₁ (placeC C a j v) (placeWeight hC ha sgn v) 1 1 +
  TwoBand.Height.B₂ (placeC C a j v) (placeD C a j v) (placeWeight hC ha sgn v) 1 2 +
  TwoBand.Height.B₁ (placeC C a j v) (placeWeight hC ha sgn v) 2 5

/-- Net Profile D local spectral term `W_v - w_v * hHex(α_v)` for sign `sgn`. -/
def placeNetA245046 {C a j : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (sgn : Bool)
    (v : FinPlace (K0 C a j)) : ℝ :=
  placeWA245046 hC ha sgn v -
    placeWeight hC ha sgn v * hHex ((placeFlag hC ha sgn v).alphaK (K0 C a j))

lemma hasFiniteSupport_placeNetA245046 {C a j k : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (hk : 1 ≤ k)
    (sgn : Bool) (heq : k ^ 2 + C = a * Nat.fib j) :
    Function.HasFiniteSupport (fun v : FinPlace (K0 C a j) =>
      v.place.weight * placeNetA245046 hC ha sgn v) := by
  let V : Finset (FinPlace (K0 C a j)) :=
    (badPrimesA245046 C a j k).biUnion fun q => pPlaces (K0 C a j) q.val
  refine V.finite_toSet.subset fun v hv => ?_
  simp only [Function.mem_support, ne_eq] at hv
  have hmem : v.resPrime ∈ badPrimesA245046 C a j k := by
    by_contra hnot
    obtain ⟨hnbad, hnact⟩ := not_active_of_not_mem_badPrimes hC ha hk heq hnot
    have hc0 : placeC C a j v = 0 := by unfold placeC; exact ite_eq_right hnact
    have hw0 : placeWeight hC ha sgn v = 0 := by unfold placeWeight; exact dite_eq_right hnact
    have hd0 : placeD C a j v = 0 := by unfold placeD; rw [ite_eq_right hnact, ite_eq_right hnbad]
    have hnet0 : placeNetA245046 hC ha sgn v = 0 := by
      unfold placeNetA245046 placeWA245046
      rw [hc0, hw0, hd0, placeW_D_zero_weight le_rfl le_rfl]; ring
    exact hv (by rw [hnet0, mul_zero])
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v.resPrime, hmem, mem_pPlaces.mpr rfl⟩)

/-- Pointwise sign-averaged local lower bound at EVERY finite place `v` of `K0 C a j`. -/
lemma avg_placeNet_pt_ge {C a j k : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (hk : 1 ≤ k)
    (heq : k ^ 2 + C = a * Nat.fib j) (v : FinPlace (K0 C a j)) :
    (224 / 1000 : ℝ) * placeC C a j v -
      (if isBadPrime C a j v.resPrime.val then (1 / 2 : ℝ) * LBad C a j v.resPrime.val else 0) ≤
    (1 / 2 : ℝ) * (placeNetA245046 hC ha true v + placeNetA245046 hC ha false v) := by
  by_cases hact : isActivePlace C a j v
  · have hc_nn := placeC_nonneg C a j v
    have hd_ge := placeC_half_le_placeD hC ha hk heq hact
    have hbad_nn : 0 ≤ if isBadPrime C a j v.resPrime.val then (1 / 2 : ℝ) * LBad C a j v.resPrime.val else 0 := by
      split_ifs
      · exact mul_nonneg (by norm_num) (LBad_nonneg C a j v.resPrime.property)
      · exact le_rfl
    set mT := placeMuIdx hC ha true hact
    set mF := placeMuIdx hC ha false hact
    have hmF_eq : mF = swapIdx mT := by
      simpa [mF, mT] using placeMuIdx_not hC ha true hact
    have hflT : placeFlag hC ha true v = flagSix mT := by unfold placeFlag; rw [dite_eq_left hact]
    have hflF : placeFlag hC ha false v = flagSix mF := by unfold placeFlag; rw [dite_eq_left hact]
    have havg := profileD_avg_net_ge hc_nn hd_ge
    by_cases hshort : mT.val < 3
    · have hlong : 3 ≤ mF.val := by
        have hnot : ¬ (mF.val < 3) := by rw [hmF_eq, swapIdx_lt_three_iff]; exact not_not.mpr hshort
        omega
      have hwT : placeWeight hC ha true v = lamShort * placeC C a j v := by
        unfold placeWeight; rw [dite_eq_left hact, ite_eq_left hshort]
      have hwF : placeWeight hC ha false v = lamLong * placeC C a j v := by
        unfold placeWeight; rw [dite_eq_left hact, ite_eq_right (by omega : ¬ mF.val < 3)]
      have hhT : hHex ((placeFlag hC ha true v).alphaK (K0 C a j)) = (1 / 2 : ℝ) * TwoBand.Height.h0_const := by
        rw [hflT]; exact hHex_flagSix_short (K0 C a j) hshort
      have hhF : hHex ((placeFlag hC ha false v).alphaK (K0 C a j)) = (1 / 2 : ℝ) * TwoBand.Height.h1_const := by
        rw [hflF]; exact hHex_flagSix_long (K0 C a j) hlong
      unfold placeNetA245046 placeWA245046
      rw [hwT, hwF, hhT, hhF]
      linarith
    · have hlongT : 3 ≤ mT.val := by omega
      have hshortF : mF.val < 3 := by rw [hmF_eq, swapIdx_lt_three_iff]; exact hshort
      have hwT : placeWeight hC ha true v = lamLong * placeC C a j v := by
        unfold placeWeight; rw [dite_eq_left hact, ite_eq_right hshort]
      have hwF : placeWeight hC ha false v = lamShort * placeC C a j v := by
        unfold placeWeight; rw [dite_eq_left hact, ite_eq_left hshortF]
      have hhT : hHex ((placeFlag hC ha true v).alphaK (K0 C a j)) = (1 / 2 : ℝ) * TwoBand.Height.h1_const := by
        rw [hflT]; exact hHex_flagSix_long (K0 C a j) hlongT
      have hhF : hHex ((placeFlag hC ha false v).alphaK (K0 C a j)) = (1 / 2 : ℝ) * TwoBand.Height.h0_const := by
        rw [hflF]; exact hHex_flagSix_short (K0 C a j) hshortF
      unfold placeNetA245046 placeWA245046
      rw [hwT, hwF, hhT, hhF]
      linarith
  · have hc0 : placeC C a j v = 0 := by unfold placeC; exact ite_eq_right hact
    have hwT : placeWeight hC ha true v = 0 := by unfold placeWeight; exact dite_eq_right hact
    have hwF : placeWeight hC ha false v = 0 := by unfold placeWeight; exact dite_eq_right hact
    by_cases hbad : isBadPrime C a j v.resPrime.val
    · have hd : placeD C a j v = -LBad C a j v.resPrime.val := by
        unfold placeD; rw [ite_eq_right hact, ite_eq_left hbad]
      have hd_le : placeD C a j v ≤ 0 := by
        rw [hd]; linarith [LBad_nonneg C a j v.resPrime.property]
      unfold placeNetA245046 placeWA245046
      rw [hc0, hwT, hwF, placeW_D_zero_weight le_rfl (hc0 ▸ hd_le), hd, ite_eq_left hbad]
      ring_nf; exact le_rfl
    · have hd0 : placeD C a j v = 0 := by unfold placeD; rw [ite_eq_right hact, ite_eq_right hbad]
      unfold placeNetA245046 placeWA245046
      rw [hc0, hwT, hwF, hd0, placeW_D_zero_weight le_rfl le_rfl, ite_eq_right hbad]
      ring_nf; exact le_rfl

/-- Global sign-averaged LHS lower bound:
`(224 / 1000) * Z_act - (1 / 2) * LBadSum ≤ (1/2) * (∑ net_true + ∑ net_false)`. -/
lemma avg_sum_placeNet_ge {C a j k : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (hk : 1 ≤ k)
    (heq : k ^ 2 + C = a * Nat.fib j) :
    (224 / 1000 : ℝ) * Z_act C a j - (1 / 2 : ℝ) * LBadSum C a j ≤
      (1 / 2 : ℝ) *
        ((∑ᶠ v : FinPlace (K0 C a j), v.place.weight * placeNetA245046 hC ha true v) +
         (∑ᶠ v : FinPlace (K0 C a j), v.place.weight * placeNetA245046 hC ha false v)) := by
  have hM_ne : 30 * a * (deltaZ C a j).natAbs ≠ 0 := by
    have hD_ne : (deltaZ C a j).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (deltaZ_ne_zero hC ha j)
    positivity
  let P_bad : Finset ℕ := (30 * a * (deltaZ C a j).natAbs).primeFactors
  let V_bad : Finset (FinPlace (K0 C a j)) := P_bad.biUnion fun q => pPlaces (K0 C a j) q
  have hsupp_bad : Function.HasFiniteSupport (fun v : FinPlace (K0 C a j) =>
      if isBadPrime C a j v.resPrime.val then
        v.place.weight * ((1 / 2 : ℝ) * LBad C a j v.resPrime.val)
      else 0) := by
    refine V_bad.finite_toSet.subset fun v hv => ?_
    simp only [Function.mem_support, ne_eq] at hv
    have hbad : isBadPrime C a j v.resPrime.val := by by_contra hn; exact hv (ite_eq_right hn)
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨v.resPrime.val, Nat.mem_primeFactors.mpr ⟨v.resPrime.property, hbad, hM_ne⟩, mem_pPlaces.mpr rfl⟩)
  have hbad_eq :
      (∑ᶠ v : FinPlace (K0 C a j),
        if isBadPrime C a j v.resPrime.val then
          v.place.weight * ((1 / 2 : ℝ) * LBad C a j v.resPrime.val)
        else 0) =
      (1 / 2 : ℝ) * LBadSum C a j := by
    rw [finsum_eq_sum_of_support_subset _ (s := V_bad)]
    · rw [Finset.sum_biUnion]
      · unfold LBadSum; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        have : Fact q.Prime := ⟨hqp⟩
        have hqbad : isBadPrime C a j q := Nat.dvd_of_mem_primeFactors hq
        have hinner : ∑ v ∈ pPlaces (K0 C a j) q,
            (if isBadPrime C a j v.resPrime.val then
              v.place.weight * ((1 / 2 : ℝ) * LBad C a j v.resPrime.val)
            else 0) =
            (∑ v ∈ pPlaces (K0 C a j) q, v.place.weight) * ((1 / 2 : ℝ) * LBad C a j q) := by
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
  have hsuppC := hasFiniteSupport_placeC hC ha hk heq
  have hsuppT := hasFiniteSupport_placeNetA245046 hC ha hk true heq
  have hsuppF := hasFiniteSupport_placeNetA245046 hC ha hk false heq
  have hsuppC_smul : Function.HasFiniteSupport (fun v : FinPlace (K0 C a j) =>
      (224 / 1000 : ℝ) * (v.place.weight * placeC C a j v)) :=
    hsuppC.subset fun v hv => by
      simp only [Function.mem_support, ne_eq] at hv ⊢; intro h0; exact hv (by rw [h0, mul_zero])
  have hsuppTF_smul : Function.HasFiniteSupport (fun v : FinPlace (K0 C a j) =>
      (1 / 2 : ℝ) * (v.place.weight * placeNetA245046 hC ha true v +
        v.place.weight * placeNetA245046 hC ha false v)) :=
    (hsuppT.add hsuppF).subset fun v hv => by
      simp only [Function.mem_support, ne_eq] at hv ⊢
      intro h0
      dsimp only [Pi.add_apply] at h0
      exact hv (by rw [h0, mul_zero])
  have hlhs_eq : (224 / 1000 : ℝ) * Z_act C a j - (1 / 2 : ℝ) * LBadSum C a j =
      ∑ᶠ v : FinPlace (K0 C a j),
        ((224 / 1000 : ℝ) * (v.place.weight * placeC C a j v) -
          if isBadPrime C a j v.resPrime.val then
            v.place.weight * ((1 / 2 : ℝ) * LBad C a j v.resPrime.val)
          else 0) := by
    unfold Z_act
    rw [← hbad_eq, mul_finsum, ← finsum_sub_distrib hsuppC_smul hsupp_bad]
  have hrhs_eq : (1 / 2 : ℝ) *
        ((∑ᶠ v : FinPlace (K0 C a j), v.place.weight * placeNetA245046 hC ha true v) +
         (∑ᶠ v : FinPlace (K0 C a j), v.place.weight * placeNetA245046 hC ha false v)) =
      ∑ᶠ v : FinPlace (K0 C a j),
        (1 / 2 : ℝ) * (v.place.weight * placeNetA245046 hC ha true v +
          v.place.weight * placeNetA245046 hC ha false v) := by
    rw [← finsum_add_distrib hsuppT hsuppF, mul_finsum]
  rw [hlhs_eq, hrhs_eq]
  refine finsum_le_finsum (hsuppC_smul.sub hsupp_bad) hsuppTF_smul fun v => ?_
  have hpt := mul_le_mul_of_nonneg_left (avg_placeNet_pt_ge hC ha hk heq v) v.place.weight_pos.le
  split_ifs at hpt ⊢ <;> linarith

/-! ## Section 2 · Effective Logarithmic Bound `j * log φ` and Linear Ratio Bound `j ≤ R * i` -/

/-- **Main Effective Logarithmic Bound:** for ALL `1 ≤ C, 1 ≤ a, 1 ≤ k`, `k² + C = a * Nat.fib j`,
and `j % 2 = 0 ∨ ∀ m : ℕ, 5 * C ^ 2 ≠ 4 * a ^ 2 + 5 * m ^ 2`,
`j * log φ ≤ 6300 * log a + 4200 * log C + 75000`. -/
theorem j_mul_log_phi_le {C a j k : ℕ} (hC : 1 ≤ C) (ha : 1 ≤ a) (hk : 1 ≤ k)
    (heq : k ^ 2 + C = a * Nat.fib j)
    (hnotRow4 : j % 2 = 0 ∨ ∀ m : ℕ, 5 * C ^ 2 ≠ 4 * a ^ 2 + 5 * m ^ 2) :
    (j : ℝ) * Real.log phiR ≤
      6300 * Real.log (a : ℝ) + 4200 * Real.log (C : ℝ) + 75000 := by
  have hC_pos : (0 : ℝ) < C := by exact_mod_cast hC
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hlogC_nn : 0 ≤ Real.log (C : ℝ) := Real.log_nonneg (by exact_mod_cast hC)
  have hloga_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha)
  -- Elementary upper bounds on `log (R_C C)`, `log (4 * R_C C)`, `log |Δ|`, `BadSum`, `LBadSum`:
  have hlog_RC : Real.log (R_C C) ≤ 3 + Real.log (C : ℝ) := by
    have h1 : Real.log (R_C C) ≤ Real.log (4 * (C : ℝ)) :=
      Real.log_le_log (R_C_pos hC) (R_C_le_four_mul hC)
    rw [Real.log_mul (by norm_num) hC_pos.ne'] at h1
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hlog_4RC : Real.log (4 * R_C C) ≤ 15 + Real.log (C : ℝ) := by
    have h1 : Real.log (4 * R_C C) ≤ Real.log (16 * (C : ℝ)) :=
      Real.log_le_log (by positivity [R_C_pos hC]) (by linarith [R_C_le_four_mul hC])
    rw [Real.log_mul (by norm_num) hC_pos.ne'] at h1
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)]
  have hlog_D : Real.log ((deltaZ C a j).natAbs : ℝ) ≤ 8 + 2 * Real.log (C : ℝ) + 2 * Real.log (a : ℝ) := by
    have hD_pos : (0 : ℝ) < ((deltaZ C a j).natAbs : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (deltaZ_ne_zero hC ha j))
    have hD_le : ((deltaZ C a j).natAbs : ℝ) ≤ 9 * (C : ℝ) ^ 2 * (a : ℝ) ^ 2 := by
      exact_mod_cast deltaZ_natAbs_le hC ha (j := j)
    have h1 := Real.log_le_log hD_pos hD_le
    rw [Real.log_mul (by positivity) (pow_pos ha_pos 2).ne',
      Real.log_mul (by norm_num) (pow_pos hC_pos 2).ne', Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)]
  obtain ⟨hBad_le, hLBad_le⟩ := BadSum_and_LBadSum_le hC ha (j := j)
  have hlog30 : Real.log (30 : ℝ) ≤ 29 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 30)]
  have hBad_lin : BadSum C a j ≤ 54 * Real.log (a : ℝ) + 36 * Real.log (C : ℝ) + 608 := by
    linarith
  have hLBad_lin : LBadSum C a j ≤ 16 * Real.log (a : ℝ) + 10 * Real.log (C : ℝ) + 156 := by
    linarith
  -- Branch 1: `¬ (2 * R_C C ≤ phiR ^ j)` (small `j`).
  by_cases hlarge : 2 * R_C C ≤ phiR ^ j
  · -- Branch 2: `¬ hstab` (stability threshold fails).
    by_cases hstab : (1 / 16 : ℝ) * Real.log (a : ℝ) + (1 / 16 : ℝ) * Real.log (R_C C) +
        (3 / 40 : ℝ) * Real.log (4 * R_C C) + (3 / 20 : ℝ) * BadSum C a j + 3 ≤
        (7 / 160 : ℝ) * (j : ℝ) * Real.log phiR
    · -- Branch 3: MAIN AVERAGED SPECTRAL BOUND!
      have hspecT := two_band_spectral_height_ineq_lim (specA245046 hC ha hk true heq hnotRow4 hlarge hstab)
      have hspecF := two_band_spectral_height_ineq_lim (specA245046 hC ha hk false heq hnotRow4 hlarge hstab)
      have hconst := profileD_const_lt_three
      have hmarkT := hHex_markP_le hC ha j true
      have hmarkF := hHex_markP_le hC ha j false
      have hR := markMass_nestedBandsD
      have hspecT' : (∑ᶠ v : FinPlace (K0 C a j), v.place.weight * placeNetA245046 hC ha true v) ≤
          (13 / 10 : ℝ) * (((j : ℝ) / 12) * Real.log phiR + (1 / 6 : ℝ) * Real.log (a : ℝ) +
            (1 / 6 : ℝ) * Real.log (R_C C) + 1) + 3 := by
        change (∑ᶠ v : FinPlace (K0 C a j), v.place.weight * placeNetA245046 hC ha true v) ≤
          nestedBandsD.markMass * hHex (markP C a j true) +
            (1 / 2 : ℝ) * (nestedBandsD.C_P_diag + nestedBandsD.D_P_max) +
            (1 / 2 : ℝ) * ∑' p : ℕ, if Nat.Prime p then C_p0 p nestedBandsD.aProfile else 0 at hspecT
        rw [hR] at hspecT
        linarith
      have hspecF' : (∑ᶠ v : FinPlace (K0 C a j), v.place.weight * placeNetA245046 hC ha false v) ≤
          (13 / 10 : ℝ) * (((j : ℝ) / 12) * Real.log phiR + (1 / 6 : ℝ) * Real.log (a : ℝ) +
            (1 / 6 : ℝ) * Real.log (R_C C) + 1) + 3 := by
        change (∑ᶠ v : FinPlace (K0 C a j), v.place.weight * placeNetA245046 hC ha false v) ≤
          nestedBandsD.markMass * hHex (markP C a j false) +
            (1 / 2 : ℝ) * (nestedBandsD.C_P_diag + nestedBandsD.D_P_max) +
            (1 / 2 : ℝ) * ∑' p : ℕ, if Nat.Prime p then C_p0 p nestedBandsD.aProfile else 0 at hspecF
        rw [hR] at hspecF
        linarith
      have hlhs := avg_sum_placeNet_ge hC ha hk heq
      have hZ_ge := Z_one_sub_x0_ge hC ha j (one_sub_x0_ne_zero ha hk heq) hlarge
      have hZ_diff := Z_one_sub_x0_sub_Z_act_le hC ha hk heq
      -- Combine: `(11/3000) j log φ ≤ 21 log a + 14 log C + 250` ⇒ `j log φ ≤ 6300 log a + 4200 log C + 75000`!
      linarith
    · push Not at hstab
      linarith
  · push Not at hlarge
    have hlt : phiR ^ j < 8 * (C : ℝ) := by linarith [R_C_le_four_mul hC]
    have hlog := Real.log_lt_log (pow_pos phiR_pos j) hlt
    rw [Real.log_pow, Real.log_mul (by norm_num) hC_pos.ne'] at hlog
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]

private lemma fib_le_phiR_pow (n : ℕ) : (Nat.fib n : ℝ) ≤ phiR ^ n := by
  have hphi_sq : phiR ^ 2 = phiR + 1 := by
    have h := congrArg Complex.re phiC_sq
    simpa [phiC, sq, Complex.mul_re] using h
  suffices ∀ m : ℕ, (Nat.fib m : ℝ) ≤ phiR ^ m ∧ (Nat.fib (m + 1) : ℝ) ≤ phiR ^ (m + 1) from (this n).1
  intro m
  induction m with
  | zero =>
    constructor
    · simp
    · simp only [zero_add, Nat.fib_one, Nat.cast_one, pow_one]; exact one_lt_phiR.le
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [Nat.fib_add_two, Nat.cast_add]
    have hpow : phiR ^ (m + 2) = phiR ^ (m + 1) + phiR ^ m := by
      calc phiR ^ (m + 2) = phiR ^ m * phiR ^ 2 := by ring
        _ = phiR ^ m * (phiR + 1) := by rw [hphi_sq]
        _ = phiR ^ (m + 1) + phiR ^ m := by ring
    linarith [ih.1, ih.2]

private lemma log_phiR_ge_one_third : (1 / 3 : ℝ) ≤ Real.log phiR := by
  have h32 : (3 / 2 : ℝ) ≤ phiR := by
    unfold phiR
    have h5 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have h1 : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  exact h1.trans (Real.log_le_log (by norm_num) h32)

private lemma nat_le_fib_add_two : ∀ n : ℕ, n ≤ Nat.fib n + 2
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | n + 5 => by
    have ih1 := nat_le_fib_add_two (n + 4)
    have ih2 := nat_le_fib_add_two (n + 3)
    have h3 : 2 ≤ Nat.fib (n + 3) :=
      (show 2 = Nat.fib 3 by decide).le.trans (Nat.fib_mono (by omega))
    have hstep : Nat.fib (n + 5) = Nat.fib (n + 3) + Nat.fib (n + 4) := by
      rw [show n + 5 = (n + 3) + 2 from rfl, Nat.fib_add_two, show n + 3 + 1 = n + 4 from rfl]
    omega

/-- **Effective Linear Ratio Bound for `k² + C = F_i * F_j`:**
for every `C ≥ 1`, setting `R = 6300 + 3 * (4200 * C + 75000)`, EVERY solution `(k, i, j)`
with `1 ≤ i` and `j % 2 = 0 ∨ ∀ m : ℕ, 5 * C ^ 2 ≠ 4 * (Nat.fib i) ^ 2 + 5 * m ^ 2`
satisfies `j ≤ R * i`. -/
theorem ratio_bound_effective (C : ℕ) (hC : 1 ≤ C) :
    ∃ R : ℕ, 1 ≤ R ∧
      ∀ k i j : ℕ, 1 ≤ i →
        (j % 2 = 0 ∨ ∀ m : ℕ, 5 * C ^ 2 ≠ 4 * (Nat.fib i) ^ 2 + 5 * m ^ 2) →
        k ^ 2 + C = Nat.fib i * Nat.fib j →
        j ≤ R * i := by
  refine ⟨6300 + 3 * (4200 * C + 75000), by omega, fun k i j hi hnotRow4 heq => ?_⟩
  have hfi_pos : 1 ≤ Nat.fib i := Nat.fib_pos.mpr hi
  by_cases hk0 : k = 0
  · -- Elementary `k = 0`: `C = F_i * F_j ⇒ F_j ≤ C ⇒ j ≤ C + 2 ≤ R * i`.
    subst hk0
    have hfj_le : Nat.fib j ≤ C := by
      have h1 : Nat.fib j ≤ Nat.fib i * Nat.fib j := Nat.le_mul_of_pos_left _ hfi_pos
      omega
    have hj_le : j ≤ C + 2 := (nat_le_fib_add_two j).trans (by omega)
    nlinarith
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hmain := j_mul_log_phi_le hC hfi_pos hk heq hnotRow4
    have hlog_fi : Real.log (Nat.fib i : ℝ) ≤ (i : ℝ) * Real.log phiR := by
      have h1 := Real.log_le_log (by exact_mod_cast hfi_pos) (fib_le_phiR_pow i)
      rwa [Real.log_pow] at h1
    have hlog_C : Real.log (C : ℝ) ≤ (C : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by exact_mod_cast hC : (0 : ℝ) < C)]
    have hlog_phi := log_phiR_ge_one_third
    have hphi_pos : 0 < Real.log phiR := by linarith
    have hj_real : (j : ℝ) ≤ (6300 : ℝ) * (i : ℝ) + 3 * (4200 * (C : ℝ) + 75000) := by
      have h1 : (j : ℝ) * Real.log phiR ≤
          6300 * ((i : ℝ) * Real.log phiR) + (4200 * (C : ℝ) + 75000) := by linarith
      have h2 : (4200 * (C : ℝ) + 75000) ≤ (3 * (4200 * (C : ℝ) + 75000)) * Real.log phiR := by
        have hpos : 0 ≤ 4200 * (C : ℝ) + 75000 := by positivity
        nlinarith
      nlinarith
    have hi1R : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hj_lin : (j : ℝ) ≤ ((6300 + 3 * (4200 * C + 75000) : ℕ) : ℝ) * (i : ℝ) := by
      push_cast
      nlinarith [show (0 : ℝ) ≤ 3 * (4200 * (C : ℝ) + 75000) by positivity]
    exact_mod_cast hj_lin

/-- **100% Hypothesis-Free Large-`i` / Even-`j` Ratio Bound:**
whenever `j % 2 = 0 ∨ 5 * C ^ 2 < 4 * (Nat.fib i) ^ 2`, Row 4 is automatically excluded,
yielding an effective linear ratio bound `j ≤ R * i`. -/
theorem ratio_bound_effective_large_i (C : ℕ) (hC : 1 ≤ C) :
    ∃ R : ℕ, 1 ≤ R ∧
      ∀ k i j : ℕ, 1 ≤ i →
        (j % 2 = 0 ∨ 5 * C ^ 2 < 4 * (Nat.fib i) ^ 2) →
        k ^ 2 + C = Nat.fib i * Nat.fib j →
        j ≤ R * i := by
  obtain ⟨R, hR, hbound⟩ := ratio_bound_effective C hC
  refine ⟨R, hR, fun k i j hi hcond heq => hbound k i j hi ?_ heq⟩
  rcases hcond with heven | hlt
  · exact Or.inl heven
  · exact Or.inr fun m hm => by omega

end TwoBand.A245046
