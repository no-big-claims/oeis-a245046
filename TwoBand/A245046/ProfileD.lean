import TwoBand.Core.NestedBands
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A245046 · Profile D (`I = [1, 5)`, `J = [1, 2)`) Error Constants and Local Layer Bounds

Standalone profile module for the nested two-band configuration
`I = [1, 5)`, `J = [1, 2)` (`nestedBandsD`) used in the spectral height analysis
for A245046:

1. **Profile D constants (`nestedBandsD`):**
   - `markMass_nestedBandsD` : `nestedBandsD.markMass = 13 / 10`
   - `C_P_diag_D_lt` : `nestedBandsD.C_P_diag < 3`
   - `D_P_max_D_lt` : `nestedBandsD.D_P_max < 1`
   - `tsum_Cp0_D_lt` : `∑' p, (if p.Prime then C_p0 p aProfile else 0) < 2`
   - `profileD_const_lt_three` : combined spectral error constant `< 3`
2. **Exact closed-form order-2 layer lower bound (`d ≥ c / 2`, `1/4 ≤ λ ≤ 1/2`):**
   - `B₂_mono_d` : monotonicity of `B₂` in `d`
   - `B₂_half_eq` : exact closed form of `B₂ c (c / 2) (λ c) 1 2`
   - `placeW_D_ge_of_half` : combined Profile D place-weight lower bound
3. **Explicit numerical gain constants at `lamShort = 3/8` and `lamLong = 3/10`:**
   - `profileD_short_net_ge`, `profileD_long_net_ge`, `profileD_avg_net_ge`
   - `placeW_D_zero_weight` : inactive / zero-weight place identity
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.A245046

open scoped BigOperators Classical Real
open TwoBand.Core

/-! ## Section 1 · Profile D (`I = [1, 5)`, `J = [1, 2)`) and Error Constants -/

/-- Nested two-band configuration Profile D: `I = [1, 5)`, `J = [1, 2)`. -/
def nestedBandsD : TwoBand.Core.NestedTwoBand where
  a₁ := 1
  a₂ := 1
  b₂ := 2
  b₁ := 5
  ha₁ := by norm_num
  h12 := by norm_num
  h22 := by norm_num
  h21 := by norm_num

/-- Total reciprocal frequency mass `R([1, 5)) + R([1, 2)) = 4/5 + 1/2 = 13/10`. -/
theorem markMass_nestedBandsD : nestedBandsD.markMass = 13 / 10 := by
  unfold NestedTwoBand.markMass
  dsimp [nestedBandsD]
  rw [TwoBand.Height.R_int_eq (by norm_num) (by norm_num),
    TwoBand.Height.R_int_eq (by norm_num) (by norm_num)]
  norm_num

private lemma log_two_lt : Real.log 2 < 3 / 4 := by
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : (2.718 : ℝ) ^ 3 < Real.exp 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he (by norm_num) (by decide)
  have h16 : (2 : ℝ) ^ 4 < Real.exp 3 := by
    linarith [show (2 : ℝ) ^ 4 < (2.718 : ℝ) ^ 3 by norm_num]
  have hlog := Real.log_lt_log (by positivity) h16
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog; linarith

private lemma log_three_lt : Real.log 3 < 6 / 5 := by
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he6 : (2.718 : ℝ) ^ 6 < Real.exp 6 := by
    rw [show (6 : ℝ) = (6 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he (by norm_num) (by decide)
  have h243 : (3 : ℝ) ^ 5 < Real.exp 6 := by
    linarith [show (3 : ℝ) ^ 5 < (2.718 : ℝ) ^ 6 by norm_num]
  have hlog := Real.log_lt_log (by positivity) h243
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog; linarith

private lemma log_ten_lt : Real.log 10 < 5 / 2 := by
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he5 : (2.718 : ℝ) ^ 5 < Real.exp 5 := by
    rw [show (5 : ℝ) = (5 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he (by norm_num) (by decide)
  have h100 : (10 : ℝ) ^ 2 < Real.exp 5 := by
    linarith [show (10 : ℝ) ^ 2 < (2.718 : ℝ) ^ 5 by norm_num]
  have hlog := Real.log_lt_log (by positivity) h100
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog; linarith

private lemma H_arch_lt_two {u : ℝ} (hu : (2 : ℝ) ≤ u) : H_arch u < 2 := by
  unfold H_arch
  have hu_pos : 0 < u := by linarith
  have hu1_pos : 0 < u - 1 := by linarith
  have hfrac : u / (u - 1) ≤ 2 := (div_le_iff₀ hu1_pos).mpr (by linarith)
  have hlog1 : Real.log (u / (u - 1)) < 3 / 4 :=
    (Real.log_le_log (div_pos hu_pos hu1_pos) hfrac).trans_lt log_two_lt
  have hlog2 : Real.log u / (u - 1) ≤ 1 :=
    (div_le_iff₀ hu1_pos).mpr (by linarith [Real.log_le_sub_one_of_pos hu_pos])
  linarith

/-- Diagonal archimedean constant bound `C_P_diag < 3` for Profile D. -/
theorem C_P_diag_D_lt : nestedBandsD.C_P_diag < 3 := by
  unfold NestedTwoBand.C_P_diag
  dsimp [nestedBandsD]
  have hR1 : TwoBand.Height.intervalMass 1 1 = 0 := by
    rw [TwoBand.Height.R_int_eq (by norm_num) (by norm_num)]; norm_num
  have hR2 : TwoBand.Height.intervalMass 1 2 = 1 / 2 := by
    rw [TwoBand.Height.R_int_eq (by norm_num) (by norm_num)]; norm_num
  have hR3 : TwoBand.Height.intervalMass 2 5 = 3 / 10 := by
    rw [TwoBand.Height.R_int_eq (by norm_num) (by norm_num)]; norm_num
  have hH2 : H_arch ((2 : ℝ) / 1) < 2 := H_arch_lt_two (by norm_num)
  have hH3 : H_arch ((5 : ℝ) / 2) < 2 := H_arch_lt_two (by norm_num)
  rw [hR1, hR2, hR3]
  linarith

private lemma intervalIntegrable_indicator_div_sq {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) z / z ^ 2)
      MeasureTheory.volume a b := by
  have hcont : ContinuousOn (fun z : ℝ => (1 : ℝ) / z ^ 2) (Set.uIcc a b) := by
    refine continuousOn_const.div (continuousOn_pow 2) fun z hz => ?_
    rw [Set.uIcc_of_le hab] at hz
    exact pow_ne_zero 2 (lt_of_lt_of_le ha hz.1).ne'
  have hint : IntervalIntegrable (fun z : ℝ => (1 : ℝ) / z ^ 2) MeasureTheory.volume a b :=
    hcont.intervalIntegrable
  have heq : (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) z / z ^ 2) =
      Set.indicator (Set.Ico c d) (fun z : ℝ => (1 : ℝ) / z ^ 2) := by
    funext z; by_cases h : z ∈ Set.Ico c d <;> simp [h]
  rw [heq]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hint ⊢
  exact hint.indicator measurableSet_Ico

private lemma intervalIntegrable_indicator4_div_sq {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (4 : ℝ)) z / z ^ 2)
      MeasureTheory.volume a b := by
  have heq : (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (4 : ℝ)) z / z ^ 2) =
      fun z : ℝ => (4 : ℝ) * (Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) z / z ^ 2) := by
    funext z; by_cases h : z ∈ Set.Ico c d <;> simp [h]; ring
  rw [heq]
  exact (intervalIntegrable_indicator_div_sq ha hab).const_mul 4

private lemma intervalIntegrable_aProfile_mul_shift {a b q : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hq : 0 < q) :
    IntervalIntegrable (fun z : ℝ => nestedBandsD.aProfile z * nestedBandsD.aProfile (z / q) / z ^ 2)
      MeasureTheory.volume a b := by
  have hind : ∀ c₁ d₁ c₂ d₂ : ℝ,
      IntervalIntegrable (fun z : ℝ =>
        Set.indicator (Set.Ico c₁ d₁) (fun _ => (1 : ℝ)) z *
        Set.indicator (Set.Ico c₂ d₂) (fun _ => (1 : ℝ)) (z / q) / z ^ 2)
        MeasureTheory.volume a b := fun c₁ d₁ c₂ d₂ => by
    have heq : (fun z : ℝ =>
        Set.indicator (Set.Ico c₁ d₁) (fun _ => (1 : ℝ)) z *
        Set.indicator (Set.Ico c₂ d₂) (fun _ => (1 : ℝ)) (z / q) / z ^ 2) =
      fun z : ℝ => Set.indicator (Set.Ico (max c₁ (c₂ * q)) (min d₁ (d₂ * q)))
        (fun _ => (1 : ℝ)) z / z ^ 2 := by
      funext z
      have hiff : z / q ∈ Set.Ico c₂ d₂ ↔ z ∈ Set.Ico (c₂ * q) (d₂ * q) := by
        simp only [Set.mem_Ico, le_div_iff₀ hq, div_lt_iff₀ hq]
      by_cases h1 : z ∈ Set.Ico c₁ d₁ <;> by_cases h2 : z / q ∈ Set.Ico c₂ d₂
      · have h2' := hiff.mp h2
        have h3 : z ∈ Set.Ico (max c₁ (c₂ * q)) (min d₁ (d₂ * q)) :=
          ⟨max_le h1.1 h2'.1, lt_min h1.2 h2'.2⟩
        simp [h1, h2, h3]
      · have h3 : z ∉ Set.Ico (max c₁ (c₂ * q)) (min d₁ (d₂ * q)) := fun h =>
          h2 (hiff.mpr ⟨(le_max_right _ _).trans h.1, h.2.trans_le (min_le_right _ _)⟩)
        simp [h1, h2, h3]
      · have h3 : z ∉ Set.Ico (max c₁ (c₂ * q)) (min d₁ (d₂ * q)) := fun h =>
          h1 ⟨(le_max_left _ _).trans h.1, h.2.trans_le (min_le_left _ _)⟩
        simp [h1, h2, h3]
      · have h3 : z ∉ Set.Ico (max c₁ (c₂ * q)) (min d₁ (d₂ * q)) := fun h =>
          h1 ⟨(le_max_left _ _).trans h.1, h.2.trans_le (min_le_left _ _)⟩
        simp [h1, h2, h3]
    rw [heq]
    exact intervalIntegrable_indicator_div_sq ha hab
  have hsum : (fun z : ℝ => nestedBandsD.aProfile z * nestedBandsD.aProfile (z / q) / z ^ 2) =
      fun z : ℝ =>
        (Set.indicator (Set.Ico (1 : ℝ) 5) (fun _ => (1 : ℝ)) z *
         Set.indicator (Set.Ico (1 : ℝ) 5) (fun _ => (1 : ℝ)) (z / q) / z ^ 2 +
         Set.indicator (Set.Ico (1 : ℝ) 5) (fun _ => (1 : ℝ)) z *
         Set.indicator (Set.Ico (1 : ℝ) 2) (fun _ => (1 : ℝ)) (z / q) / z ^ 2) +
        (Set.indicator (Set.Ico (1 : ℝ) 2) (fun _ => (1 : ℝ)) z *
         Set.indicator (Set.Ico (1 : ℝ) 5) (fun _ => (1 : ℝ)) (z / q) / z ^ 2 +
         Set.indicator (Set.Ico (1 : ℝ) 2) (fun _ => (1 : ℝ)) z *
         Set.indicator (Set.Ico (1 : ℝ) 2) (fun _ => (1 : ℝ)) (z / q) / z ^ 2) := by
    funext z; unfold NestedTwoBand.aProfile; dsimp [nestedBandsD]; ring
  rw [hsum]
  exact ((hind _ _ _ _).add (hind _ _ _ _)).add ((hind _ _ _ _).add (hind _ _ _ _))

private lemma integral_indicator_Ico_div_sq {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    (∫ z in a..b, Set.indicator (Set.Ico c d) (fun _ => (4 : ℝ)) z / z ^ 2) =
      4 * TwoBand.Height.intervalMass c d := by
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  have heq : (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (4 : ℝ)) z / z ^ 2) =
      Set.indicator (Set.Ico c d) (fun z : ℝ => (4 : ℝ) / z ^ 2) := by
    funext z; by_cases h : z ∈ Set.Ico c d <;> simp [h]
  rw [heq, intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.setIntegral_indicator measurableSet_Ico]
  have hIoo : (∫ z in Set.Ioo a b ∩ Set.Ico c d, (4 : ℝ) / z ^ 2) =
      ∫ z in Set.Ioo c d, (4 : ℝ) / z ^ 2 := by
    rcases eq_or_lt_of_le hac with rfl | hac'
    · have hinter : Set.Ioo a b ∩ Set.Ico a d = Set.Ioo a d := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ico]
        exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.trans_le hdb⟩, ⟨h.1.le, h.2⟩⟩⟩
      rw [hinter]
    · have hinter : Set.Ioo a b ∩ Set.Ico c d = Set.Ico c d := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ico]
        exact ⟨fun h => h.2, fun h => ⟨⟨hac'.trans_le h.1, h.2.trans_le hdb⟩, h⟩⟩
      rw [hinter, MeasureTheory.integral_Ico_eq_integral_Ioo]
  rw [hIoo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcd]
  have hrew : (fun z : ℝ => (4 : ℝ) / z ^ 2) = fun z : ℝ => (4 : ℝ) * (1 / z ^ 2) := by
    funext z; ring
  rw [hrew, intervalIntegral.integral_const_mul]
  rfl

private lemma intervalIntegrable_aProfile_div_id {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun z : ℝ => nestedBandsD.aProfile z / z) MeasureTheory.volume a b := by
  have hind : ∀ c d : ℝ,
      IntervalIntegrable (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) z / z)
        MeasureTheory.volume a b := fun c d => by
    have hcont : ContinuousOn (fun z : ℝ => (1 : ℝ) / z) (Set.uIcc a b) := by
      refine continuousOn_const.div continuousOn_id fun z hz => ?_
      rw [Set.uIcc_of_le hab] at hz
      exact (lt_of_lt_of_le ha hz.1).ne'
    have hint : IntervalIntegrable (fun z : ℝ => (1 : ℝ) / z) MeasureTheory.volume a b :=
      hcont.intervalIntegrable
    have heq : (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) z / z) =
        Set.indicator (Set.Ico c d) (fun z : ℝ => (1 : ℝ) / z) := by
      funext z; by_cases h : z ∈ Set.Ico c d <;> simp [h]
    rw [heq]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hint ⊢
    exact hint.indicator measurableSet_Ico
  have hrew : (fun z : ℝ => nestedBandsD.aProfile z / z) = fun z : ℝ =>
      Set.indicator (Set.Ico (1 : ℝ) 5) (fun _ => (1 : ℝ)) z / z +
      Set.indicator (Set.Ico (1 : ℝ) 2) (fun _ => (1 : ℝ)) z / z := by
    funext z; unfold NestedTwoBand.aProfile; dsimp [nestedBandsD]; ring
  rw [hrew]
  exact (hind _ _).add (hind _ _)

private lemma integral_aProfile_D_dB :
    (∫ z in (1 : ℝ)..5, nestedBandsD.aProfile z / z) = Real.log 10 := by
  have hrew : (fun z : ℝ => nestedBandsD.aProfile z / z) = fun z : ℝ =>
      Set.indicator (Set.Ico (1 : ℝ) 5) (fun _ => (1 : ℝ)) z / z +
      Set.indicator (Set.Ico (1 : ℝ) 2) (fun _ => (1 : ℝ)) z / z := by
    funext z; unfold NestedTwoBand.aProfile; dsimp [nestedBandsD]; ring
  have hind : ∀ c d : ℝ,
      IntervalIntegrable (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) z / z)
        MeasureTheory.volume 1 5 := fun c d => by
    have hcont : ContinuousOn (fun z : ℝ => (1 : ℝ) / z) (Set.uIcc (1 : ℝ) 5) := by
      refine continuousOn_const.div continuousOn_id fun z hz => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hz; linarith [hz.1]
    have hint : IntervalIntegrable (fun z : ℝ => (1 : ℝ) / z) MeasureTheory.volume 1 5 :=
      hcont.intervalIntegrable
    have heq : (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) z / z) =
        Set.indicator (Set.Ico c d) (fun z : ℝ => (1 : ℝ) / z) := by
      funext z; by_cases h : z ∈ Set.Ico c d <;> simp [h]
    rw [heq, intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hint
    exact hint.indicator measurableSet_Ico
  rw [hrew, intervalIntegral.integral_add (hind _ _) (hind _ _)]
  have hI : (∫ z in (1 : ℝ)..5,
      Set.indicator (Set.Ico (1 : ℝ) 5) (fun _ => (1 : ℝ)) z / z) =
      Real.log ((5 : ℝ) / 1) := by
    rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr : Set.EqOn
        (fun z : ℝ => Set.indicator (Set.Ico (1 : ℝ) 5) (fun _ => (1 : ℝ)) z / z)
        (fun z : ℝ => (1 : ℝ) / z) (Set.Ioo (1 : ℝ) 5) := fun z hz => by
      have hm : z ∈ Set.Ico (1 : ℝ) 5 := ⟨hz.1.le, hz.2⟩
      simp [hm]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    exact integral_one_div_of_pos (by norm_num) (by norm_num)
  have hJ : (∫ z in (1 : ℝ)..5,
      Set.indicator (Set.Ico (1 : ℝ) 2) (fun _ => (1 : ℝ)) z / z) =
      Real.log ((2 : ℝ) / 1) := by
    have heq : (fun z : ℝ => Set.indicator (Set.Ico (1 : ℝ) 2) (fun _ => (1 : ℝ)) z / z) =
        Set.indicator (Set.Ico (1 : ℝ) 2) (fun z : ℝ => (1 : ℝ) / z) := by
      funext z; by_cases h : z ∈ Set.Ico (1 : ℝ) 2 <;> simp [h]
    rw [heq, intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.setIntegral_indicator measurableSet_Ico]
    have hinter : Set.Ioc (1 : ℝ) 5 ∩ Set.Ico (1 : ℝ) 2 = Set.Ioo (1 : ℝ) 2 := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ico, Set.mem_Ioo]
      exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, by linarith [h.2]⟩, ⟨h.1.le, h.2⟩⟩⟩
    rw [hinter, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num)]
    exact integral_one_div_of_pos (by norm_num) (by norm_num)
  rw [hI, hJ, ← Real.log_mul (by norm_num) (by norm_num)]
  congr 1; norm_num

/-- Reflected archimedean double integral bound `D_P_max ≤ (1/8) * (log 10)² < 1` for Profile D. -/
theorem D_P_max_D_lt : nestedBandsD.D_P_max < 1 := by
  unfold NestedTwoBand.D_P_max
  change (1 / 4 : ℝ) *
    ∫ z in (1 : ℝ)..5,
      ∫ z' in (1 : ℝ)..5,
        nestedBandsD.aProfile z * nestedBandsD.aProfile z' / ((z + z') * z * z') < 1
  have hint_a : IntervalIntegrable (fun z : ℝ => nestedBandsD.aProfile z / z)
      MeasureTheory.volume 1 5 :=
    intervalIntegrable_aProfile_div_id (by norm_num) (by norm_num)
  have ha_Ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hint_a
  have hint_phi : ∀ z ∈ Set.Icc (1 : ℝ) 5,
      IntervalIntegrable (fun z' : ℝ => nestedBandsD.aProfile z' / ((z + z') * z'))
        MeasureTheory.volume 1 5 := fun z hz => by
    have hrew' : (fun z' : ℝ => nestedBandsD.aProfile z' / ((z + z') * z')) =
        fun z' : ℝ => (1 / (z + z')) * (nestedBandsD.aProfile z' / z') := by
      funext z'; simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hrew', intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun z' : ℝ => (1 : ℝ) / (z + z'))
        (MeasureTheory.volume.restrict (Set.Ioc (1 : ℝ) 5)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine continuousOn_const.div (continuousOn_const.add continuousOn_id) fun z' hz' => ?_
      linarith [hz.1, hz'.1]
    have hbd : ∀ z' ∈ Set.Ioc (1 : ℝ) 5, ‖(1 : ℝ) / (z + z')‖ ≤ 1 / 2 := fun z' hz' => by
      rw [Real.norm_of_nonneg (one_div_nonneg.mpr (by linarith [hz.1, hz'.1]))]
      exact (div_le_iff₀ (by linarith [hz.1, hz'.1])).mpr (by linarith [hz.1, hz'.1])
    exact ha_Ioc.bdd_mul (c := 1 / 2) hmeas
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hbd))
  have hinner_int : ∀ z ∈ Set.Icc (1 : ℝ) 5,
      IntervalIntegrable
        (fun z' : ℝ => nestedBandsD.aProfile z * nestedBandsD.aProfile z' / ((z + z') * z * z'))
        MeasureTheory.volume 1 5 := fun z hz => by
    have hrew : (fun z' : ℝ =>
        nestedBandsD.aProfile z * nestedBandsD.aProfile z' / ((z + z') * z * z')) =
        fun z' : ℝ => (nestedBandsD.aProfile z / z) * (nestedBandsD.aProfile z' / ((z + z') * z')) := by
      funext z'; simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hrew]
    exact (hint_phi z hz).const_mul (nestedBandsD.aProfile z / z)
  have hinner_le : ∀ z ∈ Set.Icc (1 : ℝ) 5,
      (∫ z' in (1 : ℝ)..5,
        nestedBandsD.aProfile z * nestedBandsD.aProfile z' / ((z + z') * z * z')) ≤
        (1 / 2 : ℝ) * (nestedBandsD.aProfile z / z) * Real.log 10 := fun z hz => by
    rw [← integral_aProfile_D_dB, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num) (hinner_int z hz)
      (hint_a.const_mul _) fun z' hz' => ?_
    have hz_pos : 0 < z := by linarith [hz.1]
    have hz'_pos : 0 < z' := by linarith [hz'.1]
    have hinv : (1 : ℝ) / (z + z') ≤ 1 / 2 :=
      (div_le_iff₀ (by linarith [hz.1, hz'.1])).mpr (by linarith [hz.1, hz'.1])
    have hfac_nn : 0 ≤ (nestedBandsD.aProfile z / z) * (nestedBandsD.aProfile z' / z') :=
      mul_nonneg (div_nonneg (nestedBandsD.aProfile_nonneg z) hz_pos.le)
        (div_nonneg (nestedBandsD.aProfile_nonneg z') hz'_pos.le)
    calc nestedBandsD.aProfile z * nestedBandsD.aProfile z' / ((z + z') * z * z')
        = (1 / (z + z')) * ((nestedBandsD.aProfile z / z) * (nestedBandsD.aProfile z' / z')) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ (1 / 2) * ((nestedBandsD.aProfile z / z) * (nestedBandsD.aProfile z' / z')) :=
          mul_le_mul_of_nonneg_right hinv hfac_nn
      _ = (1 / 2) * (nestedBandsD.aProfile z / z) * (nestedBandsD.aProfile z' / z') := by ring
  have houter_int : IntervalIntegrable
      (fun z : ℝ => ∫ z' in (1 : ℝ)..5,
        nestedBandsD.aProfile z * nestedBandsD.aProfile z' / ((z + z') * z * z'))
      MeasureTheory.volume 1 5 := by
    have hrew : ∀ z : ℝ,
        (∫ z' in (1 : ℝ)..5,
          nestedBandsD.aProfile z * nestedBandsD.aProfile z' / ((z + z') * z * z')) =
        (nestedBandsD.aProfile z / z) *
          (∫ z' in (1 : ℝ)..5, nestedBandsD.aProfile z' / ((z + z') * z')) := fun z => by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z' _ => ?_
      simp only [div_eq_mul_inv, mul_inv]; ring
    simp_rw [hrew]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have hcont_phi : ContinuousOn
        (fun z : ℝ => ∫ z' in (1 : ℝ)..5, nestedBandsD.aProfile z' / ((z + z') * z'))
        (Set.Icc (1 : ℝ) 5) := by
      refine Metric.continuousOn_iff.mpr fun z hz ε hε => ?_
      set L : ℝ := (1 / 4 : ℝ) * Real.log 10
      have hL_pos : 0 < L := by
        have : 0 < Real.log (10 : ℝ) := Real.log_pos (by norm_num)
        positivity
      refine ⟨ε / L, div_pos hε hL_pos, fun w hw hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hint_z := hint_phi z hz
      have hint_w := hint_phi w hw
      rw [← intervalIntegral.integral_sub hint_w hint_z]
      calc |∫ z' in (1 : ℝ)..5,
            (nestedBandsD.aProfile z' / ((w + z') * z') - nestedBandsD.aProfile z' / ((z + z') * z'))|
          ≤ ∫ z' in (1 : ℝ)..5,
            |nestedBandsD.aProfile z' / ((w + z') * z') - nestedBandsD.aProfile z' / ((z + z') * z')| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ z' in (1 : ℝ)..5,
            ((1 / 4 : ℝ) * |w - z|) * (nestedBandsD.aProfile z' / z') := by
            refine intervalIntegral.integral_mono_on (by norm_num) (hint_w.sub hint_z).abs
              (hint_a.const_mul _) fun z' hz' => ?_
            have h1 : 0 < w + z' := by linarith [hw.1, hz'.1]
            have h2 : 0 < z + z' := by linarith [hz.1, hz'.1]
            have h3 : 0 < z' := by linarith [hz'.1]
            have hdiff : nestedBandsD.aProfile z' / ((w + z') * z') -
                nestedBandsD.aProfile z' / ((z + z') * z') =
                (-(w - z) / ((w + z') * (z + z'))) * (nestedBandsD.aProfile z' / z') := by
              field_simp [h1.ne', h2.ne', h3.ne']; ring
            rw [hdiff, abs_mul, abs_div, abs_neg,
              abs_of_nonneg (mul_nonneg h1.le h2.le),
              abs_of_nonneg (div_nonneg (nestedBandsD.aProfile_nonneg z') h3.le)]
            have hden : (4 : ℝ) ≤ (w + z') * (z + z') := by nlinarith [hw.1, hz.1, hz'.1]
            have hdiv : |w - z| / ((w + z') * (z + z')) ≤ (1 / 4 : ℝ) * |w - z| := by
              rw [div_le_iff₀ (mul_pos h1 h2)]
              nlinarith [abs_nonneg (w - z)]
            exact mul_le_mul_of_nonneg_right hdiv (div_nonneg (nestedBandsD.aProfile_nonneg z') h3.le)
        _ = ((1 / 4 : ℝ) * |w - z|) * Real.log 10 := by
            rw [intervalIntegral.integral_const_mul, integral_aProfile_D_dB]
        _ = |w - z| * L := by dsimp [L]; ring
        _ < (ε / L) * L := mul_lt_mul_of_pos_right hdist hL_pos
        _ = ε := div_mul_cancel₀ ε hL_pos.ne'
    have hbd_phi : ∀ z ∈ Set.Ioc (1 : ℝ) 5,
        ‖∫ z' in (1 : ℝ)..5, nestedBandsD.aProfile z' / ((z + z') * z')‖ ≤
          (1 / 2 : ℝ) * Real.log 10 := fun z hz => by
      have hz_Icc : z ∈ Set.Icc (1 : ℝ) 5 := Set.Ioc_subset_Icc_self hz
      have hnn : 0 ≤ ∫ z' in (1 : ℝ)..5, nestedBandsD.aProfile z' / ((z + z') * z') := by
        refine intervalIntegral.integral_nonneg (by norm_num) fun z' hz' => ?_
        have : 0 < (z + z') * z' := by nlinarith [hz_Icc.1, hz'.1]
        exact div_nonneg (nestedBandsD.aProfile_nonneg z') this.le
      rw [Real.norm_of_nonneg hnn, ← integral_aProfile_D_dB, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num) (hint_phi z hz_Icc)
        (hint_a.const_mul _) fun z' hz' => ?_
      have hsum : 0 < z + z' := by linarith [hz_Icc.1, hz'.1]
      have hinv : (1 : ℝ) / (z + z') ≤ 1 / 2 := (div_le_iff₀ hsum).mpr (by linarith [hz_Icc.1, hz'.1])
      calc nestedBandsD.aProfile z' / ((z + z') * z')
          = (1 / (z + z')) * (nestedBandsD.aProfile z' / z') := by
              simp only [div_eq_mul_inv, mul_inv]; ring
        _ ≤ (1 / 2) * (nestedBandsD.aProfile z' / z') :=
            mul_le_mul_of_nonneg_right hinv (div_nonneg (nestedBandsD.aProfile_nonneg z') (by linarith [hz'.1]))
    have hcomm : (fun z : ℝ => (nestedBandsD.aProfile z / z) *
        (∫ z' in (1 : ℝ)..5, nestedBandsD.aProfile z' / ((z + z') * z'))) =
        fun z : ℝ => (∫ z' in (1 : ℝ)..5, nestedBandsD.aProfile z' / ((z + z') * z')) *
          (nestedBandsD.aProfile z / z) := by
      funext z; ring
    rw [hcomm]
    exact ha_Ioc.bdd_mul
      ((hcont_phi.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hbd_phi))
  have houter_le :
      (∫ z in (1 : ℝ)..5,
        ∫ z' in (1 : ℝ)..5,
          nestedBandsD.aProfile z * nestedBandsD.aProfile z' / ((z + z') * z * z')) ≤
      (1 / 2 : ℝ) * (Real.log 10) ^ 2 := by
    have hconst_int : IntervalIntegrable
        (fun z : ℝ => (1 / 2 : ℝ) * (nestedBandsD.aProfile z / z) * Real.log 10)
        MeasureTheory.volume 1 5 :=
      (hint_a.const_mul (1 / 2 : ℝ)).mul_const _
    have hmono := intervalIntegral.integral_mono_on (by norm_num) houter_int hconst_int hinner_le
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_aProfile_D_dB] at hmono
    linarith [show (1 / 2 : ℝ) * Real.log 10 * Real.log 10 =
      (1 / 2 : ℝ) * (Real.log 10) ^ 2 by ring]
  have hlog_pos : 0 < Real.log (10 : ℝ) := Real.log_pos (by norm_num)
  have hsq_lt : (Real.log (10 : ℝ)) ^ 2 < 25 / 4 := by nlinarith [log_ten_lt]
  nlinarith

private lemma Cp0_D_two_le :
    nestedBandsD.Cp0_a ⟨2, Nat.prime_two⟩ 2 ≤ (7 / 5 : ℝ) * Real.log 2 := by
  unfold NestedTwoBand.Cp0_a
  set a : ℝ := (2 : ℝ) ^ (-(2 : ℤ))
  set b : ℝ := (2 : ℝ) ^ ((2 : ℤ) + 1)
  have ha_pos : 0 < a := zpow_pos (by norm_num) _
  have ha_le : a ≤ 2 := by dsimp [a]; norm_num
  have hb_ge : (5 : ℝ) ≤ b := by dsimp [b]; norm_num
  have hab : a ≤ b := ha_le.trans (by linarith)
  have hterm : ∀ k ∈ Finset.Icc 1 (2 * 2),
      (∫ z in a..b, nestedBandsD.aProfile z * nestedBandsD.aProfile (z / (2 : ℝ) ^ k) / z ^ 2) ≤
        (if k = 1 then (6 / 5 : ℝ) else 0) +
        (if k = 2 then (1 / 5 : ℝ) else 0) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      simp only [ite_true, show (1 : ℕ) ≠ 2 by decide, ite_false, add_zero, pow_one]
      have hmono := intervalIntegral.integral_mono_on hab
        (intervalIntegrable_aProfile_mul_shift (q := 2) ha_pos hab (by norm_num))
        (intervalIntegrable_indicator4_div_sq ha_pos hab)
        (fun z _ => div_le_div_of_nonneg_right
          (by simpa [nestedBandsD, show (1 : ℝ) * 2 = 2 by norm_num] using
            nestedBandsD.aProfile_mul_shift_le (by norm_num : (1 : ℝ) ≤ 2) z) (sq_nonneg z))
      have hint := integral_indicator_Ico_div_sq ha_le (by norm_num : (2 : ℝ) ≤ 5) hb_ge
      have hR : TwoBand.Height.intervalMass 2 5 = 3 / 10 := by
        rw [TwoBand.Height.R_int_eq (by norm_num) (by norm_num)]; norm_num
      linarith
    · by_cases hk_eq2 : k = 2
      · subst hk_eq2
        simp only [show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true, zero_add]
        have h22 : (2 : ℝ) ^ (2 : ℕ) = 4 := by norm_num
        rw [h22]
        have hmono := intervalIntegral.integral_mono_on hab
          (intervalIntegrable_aProfile_mul_shift (q := 4) ha_pos hab (by norm_num))
          (intervalIntegrable_indicator4_div_sq ha_pos hab)
          (fun z _ => div_le_div_of_nonneg_right
            (by simpa [nestedBandsD, show (1 : ℝ) * 4 = 4 by norm_num] using
              nestedBandsD.aProfile_mul_shift_le (by norm_num : (1 : ℝ) ≤ 4) z) (sq_nonneg z))
        have hint := integral_indicator_Ico_div_sq (ha_le.trans (by norm_num))
          (by norm_num : (4 : ℝ) ≤ 5) hb_ge
        have hR : TwoBand.Height.intervalMass 4 5 = 1 / 20 := by
          rw [TwoBand.Height.R_int_eq (by norm_num) (by norm_num)]; norm_num
        linarith
      · simp only [hk_eq1, hk_eq2, ite_false, add_zero]
        have hk3 : 3 ≤ k := by omega
        have hq : nestedBandsD.b₁ / nestedBandsD.a₁ ≤ (2 : ℝ) ^ k := by
          have h1 : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk3
          dsimp [nestedBandsD]; linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
        have hzero : ∀ z : ℝ,
            nestedBandsD.aProfile z * nestedBandsD.aProfile (z / (2 : ℝ) ^ k) / z ^ 2 = 0 :=
          fun z => by rw [nestedBandsD.aProfile_mul_shift_eq_zero hq z, zero_div]
        simp_rw [hzero]
        rw [intervalIntegral.integral_zero]
  have hsum_le : (∑ k ∈ Finset.Icc 1 (2 * 2),
      ∫ z in a..b, nestedBandsD.aProfile z * nestedBandsD.aProfile (z / (2 : ℝ) ^ k) / z ^ 2) ≤
      7 / 5 := by
    calc (∑ k ∈ Finset.Icc 1 (2 * 2),
            ∫ z in a..b, nestedBandsD.aProfile z * nestedBandsD.aProfile (z / (2 : ℝ) ^ k) / z ^ 2)
        ≤ ∑ k ∈ Finset.Icc 1 (2 * 2),
            ((if k = 1 then (6 / 5 : ℝ) else 0) +
             (if k = 2 then (1 / 5 : ℝ) else 0)) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.Icc 1 (2 * 2), if k = 1 then (6 / 5 : ℝ) else 0) +
          (∑ k ∈ Finset.Icc 1 (2 * 2), if k = 2 then (1 / 5 : ℝ) else 0) :=
          Finset.sum_add_distrib
      _ = 6 / 5 + 1 / 5 := by
          rw [Finset.sum_ite_eq', Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
            ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      _ = 7 / 5 := by ring
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hsum_le hlog2_nn
  simpa [a, b, mul_comm] using hmul

private lemma Cp0_D_three_le :
    nestedBandsD.Cp0_a ⟨3, Nat.prime_three⟩ 1 ≤ (8 / 15 : ℝ) * Real.log 3 := by
  unfold NestedTwoBand.Cp0_a
  set a : ℝ := (3 : ℝ) ^ (-(1 : ℤ))
  set b : ℝ := (3 : ℝ) ^ ((1 : ℤ) + 1)
  have ha_pos : 0 < a := zpow_pos (by norm_num) _
  have ha_le : a ≤ 3 := by dsimp [a]; norm_num
  have hb_ge : (5 : ℝ) ≤ b := by dsimp [b]; norm_num
  have hab : a ≤ b := ha_le.trans (by linarith)
  have hterm : ∀ k ∈ Finset.Icc 1 (2 * 1),
      (∫ z in a..b, nestedBandsD.aProfile z * nestedBandsD.aProfile (z / (3 : ℝ) ^ k) / z ^ 2) ≤
        if k = 1 then (8 / 15 : ℝ) else 0 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      simp only [ite_true, pow_one]
      have hmono := intervalIntegral.integral_mono_on hab
        (intervalIntegrable_aProfile_mul_shift (q := 3) ha_pos hab (by norm_num))
        (intervalIntegrable_indicator4_div_sq ha_pos hab)
        (fun z _ => div_le_div_of_nonneg_right
          (by simpa [nestedBandsD, show (1 : ℝ) * 3 = 3 by norm_num] using
            nestedBandsD.aProfile_mul_shift_le (by norm_num : (1 : ℝ) ≤ 3) z) (sq_nonneg z))
      have hint := integral_indicator_Ico_div_sq ha_le (by norm_num : (3 : ℝ) ≤ 5) hb_ge
      have hR : TwoBand.Height.intervalMass 3 5 = 2 / 15 := by
        rw [TwoBand.Height.R_int_eq (by norm_num) (by norm_num)]; norm_num
      linarith
    · simp only [hk_eq1, ite_false]
      have hk2 : 2 ≤ k := by omega
      have hq : nestedBandsD.b₁ / nestedBandsD.a₁ ≤ (3 : ℝ) ^ k := by
        have h1 : (3 : ℝ) ^ 2 ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk2
        dsimp [nestedBandsD]; linarith [show (3 : ℝ) ^ 2 = 9 by norm_num]
      have hzero : ∀ z : ℝ,
          nestedBandsD.aProfile z * nestedBandsD.aProfile (z / (3 : ℝ) ^ k) / z ^ 2 = 0 :=
        fun z => by rw [nestedBandsD.aProfile_mul_shift_eq_zero hq z, zero_div]
      simp_rw [hzero]
      rw [intervalIntegral.integral_zero]
  have hsum_le : (∑ k ∈ Finset.Icc 1 (2 * 1),
      ∫ z in a..b, nestedBandsD.aProfile z * nestedBandsD.aProfile (z / (3 : ℝ) ^ k) / z ^ 2) ≤
      8 / 15 := by
    calc (∑ k ∈ Finset.Icc 1 (2 * 1),
            ∫ z in a..b, nestedBandsD.aProfile z * nestedBandsD.aProfile (z / (3 : ℝ) ^ k) / z ^ 2)
        ≤ ∑ k ∈ Finset.Icc 1 (2 * 1), if k = 1 then (8 / 15 : ℝ) else 0 :=
          Finset.sum_le_sum hterm
      _ = 8 / 15 := by
          rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hsum_le hlog3_nn
  simpa [a, b, mul_comm] using hmul

/-- Total finite-prime contact sum bound `∑_p C_p⁰(a) ≤ (7/5) log 2 + (8/15) log 3 < 2`. -/
theorem tsum_Cp0_D_lt :
    (∑' p : ℕ, if p.Prime then TwoBand.Height.C_p0 p nestedBandsD.aProfile else 0) < 2 := by
  have htsum : (∑' p : ℕ, if p.Prime then TwoBand.Height.C_p0 p nestedBandsD.aProfile else 0) =
      nestedBandsD.Cp0_a ⟨2, Nat.prime_two⟩ 2 + nestedBandsD.Cp0_a ⟨3, Nat.prime_three⟩ 1 := by
    have hfin : (∑' p : ℕ, if p.Prime then TwoBand.Height.C_p0 p nestedBandsD.aProfile else 0) =
        ∑ p ∈ ({2, 3} : Finset ℕ),
          if p.Prime then TwoBand.Height.C_p0 p nestedBandsD.aProfile else 0 := by
      refine tsum_eq_sum fun p hp => ?_
      split_ifs with hpp
      · have hne2 : p ≠ 2 := fun h => hp (by simp [h])
        have hne3 : p ≠ 3 := fun h => hp (by simp [h])
        have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hpp (by decide)
        have hp2 := hpp.two_le
        have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 5 ≤ p by omega)
        exact nestedBandsD.C_p0_aProfile_eq_zero_of_ratio_le (p := ⟨p, hpp⟩)
          (by dsimp [nestedBandsD]; linarith)
      · rfl
    rw [hfin, Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 3)]
    simp only [Nat.prime_two, Nat.prime_three, ↓reduceIte]
    have h2 : TwoBand.Height.C_p0 2 nestedBandsD.aProfile =
        nestedBandsD.Cp0_a ⟨2, Nat.prime_two⟩ 2 :=
      nestedBandsD.C_p0_aProfile_eq_Cp0_a ⟨2, Nat.prime_two⟩ (by dsimp [nestedBandsD]; norm_num)
        (by dsimp [nestedBandsD]; norm_num)
    have h3 : TwoBand.Height.C_p0 3 nestedBandsD.aProfile =
        nestedBandsD.Cp0_a ⟨3, Nat.prime_three⟩ 1 :=
      nestedBandsD.C_p0_aProfile_eq_Cp0_a ⟨3, Nat.prime_three⟩ (by dsimp [nestedBandsD]; norm_num)
        (by dsimp [nestedBandsD]; norm_num)
    rw [h2, h3]
  rw [htsum]
  linarith [Cp0_D_two_le, Cp0_D_three_le, log_two_lt, log_three_lt]

/-- Combined Profile D spectral error constant bound `< 3`. -/
theorem profileD_const_lt_three :
    (1 / 2 : ℝ) * (nestedBandsD.C_P_diag + nestedBandsD.D_P_max) +
    (1 / 2 : ℝ) * (∑' p : ℕ, if p.Prime then TwoBand.Height.C_p0 p nestedBandsD.aProfile else 0) < 3 := by
  linarith [C_P_diag_D_lt, D_P_max_D_lt, tsum_Cp0_D_lt]

/-! ## Section 2 · Exact Closed-Form `B₂` Lower Bound for `d ≥ c / 2` and `1/4 ≤ λ ≤ 1/2` -/

private lemma continuousOn_I₂_div_sq {c d w a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun z : ℝ => TwoBand.Height.I₂ c d (w * z) / z ^ 2) (Set.uIcc a b) := by
  have hI2 : Continuous (fun z : ℝ => TwoBand.Height.I₂ c d (w * z)) :=
    (continuous_const.mul continuous_id).min
      (continuous_const.min (continuous_const.sub (continuous_const.mul continuous_id)))
  refine hI2.continuousOn.div (continuousOn_pow 2) fun z hz => ?_
  exact pow_ne_zero 2 (lt_of_lt_of_le (lt_min ha hb) hz.1).ne'

/-- Monotonicity of `B₂` in the second-order valuation floor `d`. -/
theorem B₂_mono_d {c d₁ d₂ w a b : ℝ} (hab : a ≤ b) (ha : 0 < a) (hd : d₁ ≤ d₂) :
    TwoBand.Height.B₂ c d₁ w a b ≤ TwoBand.Height.B₂ c d₂ w a b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  unfold TwoBand.Height.B₂
  refine intervalIntegral.integral_mono_on hab
    (continuousOn_I₂_div_sq ha hb).intervalIntegrable
    (continuousOn_I₂_div_sq ha hb).intervalIntegrable fun z _ => ?_
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg z)
  unfold TwoBand.Height.I₂
  exact min_le_min_left (w * z) (min_le_min_right (2 * c - w * z) hd)

/-- Exact closed form of `B₂ c (c / 2) (λ c) 1 2` for `c ≥ 0` and `1/4 ≤ λ ≤ 1/2`. -/
theorem B₂_half_eq {c lam : ℝ} (hc : 0 ≤ c) (hlo : 1 / 4 ≤ lam) (hhi : lam ≤ 1 / 2) :
    TwoBand.Height.B₂ c (c / 2) (lam * c) 1 2 = c * (lam * (1 - Real.log (2 * lam)) - 1 / 4) := by
  have hlam_pos : 0 < lam := by linarith
  set z₀ : ℝ := 1 / (2 * lam)
  have hz₀_lo : (1 : ℝ) ≤ z₀ := by
    dsimp [z₀]; rw [le_div_iff₀ (by positivity)]; linarith
  have hz₀_hi : z₀ ≤ 2 := by
    dsimp [z₀]; rw [div_le_iff₀ (by positivity)]; linarith
  have hz₀_pos : 0 < z₀ := by linarith
  unfold TwoBand.Height.B₂
  have hint1 : IntervalIntegrable
      (fun z : ℝ => TwoBand.Height.I₂ c (c / 2) (lam * c * z) / z ^ 2) MeasureTheory.volume 1 z₀ :=
    (continuousOn_I₂_div_sq (by norm_num) hz₀_pos).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun z : ℝ => TwoBand.Height.I₂ c (c / 2) (lam * c * z) / z ^ 2) MeasureTheory.volume z₀ 2 :=
    (continuousOn_I₂_div_sq hz₀_pos (by norm_num)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hpart1 : (∫ z in (1 : ℝ)..z₀, TwoBand.Height.I₂ c (c / 2) (lam * c * z) / z ^ 2) =
      -(c * lam * Real.log (2 * lam)) := by
    have hcongr : Set.EqOn
        (fun z : ℝ => TwoBand.Height.I₂ c (c / 2) (lam * c * z) / z ^ 2)
        (fun z : ℝ => (c * lam) * (1 / z)) (Set.uIcc 1 z₀) := by
      intro z hz
      rw [Set.uIcc_of_le hz₀_lo] at hz
      have hz_pos : 0 < z := by linarith [hz.1]
      have hlamz : 2 * lam * z ≤ 1 := by
        have := (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * lam)).mp hz.2
        linarith
      have h1 : lam * c * z ≤ c / 2 := by nlinarith
      have h2 : c / 2 ≤ 2 * c - lam * c * z := by linarith
      have hI2 : TwoBand.Height.I₂ c (c / 2) (lam * c * z) = lam * c * z := by
        unfold TwoBand.Height.I₂
        rw [min_eq_left h2, min_eq_left h1]
      dsimp only
      rw [hI2]
      field_simp [hz_pos.ne']
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      integral_one_div_of_pos (by norm_num) hz₀_pos]
    have hlog : Real.log (z₀ / 1) = -Real.log (2 * lam) := by
      dsimp [z₀]
      rw [div_one, one_div, Real.log_inv]
    rw [hlog]; ring
  have hpart2 : (∫ z in z₀..2, TwoBand.Height.I₂ c (c / 2) (lam * c * z) / z ^ 2) =
      (c / 2) * (2 * lam - 1 / 2) := by
    have hcongr : Set.EqOn
        (fun z : ℝ => TwoBand.Height.I₂ c (c / 2) (lam * c * z) / z ^ 2)
        (fun z : ℝ => (c / 2) * (1 / z ^ 2)) (Set.uIcc z₀ 2) := by
      intro z hz
      rw [Set.uIcc_of_le hz₀_hi] at hz
      have hlamz_lo : 1 ≤ 2 * lam * z := by
        have := (div_le_iff₀' (by positivity : (0 : ℝ) < 2 * lam)).mp hz.1
        linarith
      have hlamz_hi : lam * z ≤ 1 := by nlinarith [hz.2]
      have h1 : c / 2 ≤ lam * c * z := by nlinarith
      have h2 : c / 2 ≤ 2 * c - lam * c * z := by nlinarith
      have hI2 : TwoBand.Height.I₂ c (c / 2) (lam * c * z) = c / 2 := by
        unfold TwoBand.Height.I₂
        rw [min_eq_left h2, min_eq_right h1]
      dsimp only
      rw [hI2]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    change (c / 2) * TwoBand.Height.intervalMass z₀ 2 = _
    rw [TwoBand.Height.R_int_eq hz₀_pos (by norm_num)]
    dsimp [z₀]
    rw [one_div_one_div]
  rw [hpart1, hpart2]; ring

/-- Combined Profile D place-weight lower bound for `c ≥ 0`, `d ≥ c / 2`, and `1/4 ≤ λ ≤ 1/2`. -/
theorem placeW_D_ge_of_half {c d lam : ℝ} (hc : 0 ≤ c) (hd : c / 2 ≤ d)
    (hlo : 1 / 4 ≤ lam) (hhi : lam ≤ 1 / 2) :
    c * (lam * (2 - Real.log (2 * lam) - (1 / 2) * Real.log (10 * lam ^ 2)) - 9 / 20) ≤
      TwoBand.Height.B₁ c (lam * c) 1 1 +
      TwoBand.Height.B₂ c d (lam * c) 1 2 +
      TwoBand.Height.B₁ c (lam * c) 2 5 := by
  have hB1_11 : TwoBand.Height.B₁ c (lam * c) 1 1 = 0 := by
    unfold TwoBand.Height.B₁
    exact intervalIntegral.integral_same
  have hB2 : c * (lam * (1 - Real.log (2 * lam)) - 1 / 4) ≤ TwoBand.Height.B₂ c d (lam * c) 1 2 := by
    rw [← B₂_half_eq hc hlo hhi]
    exact B₂_mono_d (by norm_num) (by norm_num) hd
  have hB1_25 : TwoBand.Height.B₁ c (lam * c) 2 5 =
      c * (lam * (1 - (1 / 2) * Real.log (10 * lam ^ 2)) - 1 / 5) := by
    rw [TwoBand.Height.B₁_eq_half_mul_D_int hc,
      TwoBand.Height.D_int_eq_of_straddle (by norm_num) (by norm_num) (by linarith) (by linarith)]
    have h10 : lam ^ 2 * 2 * 5 = 10 * lam ^ 2 := by ring
    rw [h10]; ring
  rw [hB1_11, hB1_25]
  linarith

/-! ## Section 3 · Explicit Numerical Gain Constants at `lamShort = 3/8` and `lamLong = 3/10` -/

/-- Short-flag weight parameter `λ = 3/8` for Profile D. -/
def lamShort : ℝ := 3 / 8

/-- Long-flag weight parameter `λ = 3/10` for Profile D. -/
def lamLong : ℝ := 3 / 10

private lemma h0_const_eq : TwoBand.Height.h0_const = Real.log 2 - (1 / 2) * Real.log 3 := by
  unfold TwoBand.Height.h0_const
  rw [Real.log_div (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne',
    Real.log_sqrt (by norm_num)]
  ring

private lemma h1_const_eq : TwoBand.Height.h1_const = Real.log 2 + (1 / 2) * Real.log 3 := by
  unfold TwoBand.Height.h1_const
  rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne',
    Real.log_sqrt (by norm_num)]
  ring

private lemma gShort_unit_eq :
    lamShort * (2 - Real.log (2 * lamShort) - (1 / 2) * Real.log (10 * lamShort ^ 2)) - 9 / 20 -
      lamShort * ((1 / 2 : ℝ) * TwoBand.Height.h0_const) =
    3 / 10 + (3 / 32) * Real.log (65536 / 54675) := by
  unfold lamShort
  rw [h0_const_eq]
  have h1 : Real.log (2 * (3 / 8 : ℝ)) = Real.log 3 - 2 * Real.log 2 := by
    rw [show (2 * (3 / 8 : ℝ)) = (3 : ℝ) / (2 : ℝ) ^ 2 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have h2 : Real.log (10 * (3 / 8 : ℝ) ^ 2) = 2 * Real.log 3 + Real.log 5 - 5 * Real.log 2 := by
    rw [show (10 * (3 / 8 : ℝ) ^ 2) = ((3 : ℝ) ^ 2 * 5) / (2 : ℝ) ^ 5 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have h3 : Real.log (65536 / 54675 : ℝ) = 16 * Real.log 2 - 7 * Real.log 3 - 2 * Real.log 5 := by
    rw [show (65536 / 54675 : ℝ) = (2 : ℝ) ^ 16 / ((3 : ℝ) ^ 7 * (5 : ℝ) ^ 2) by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [h1, h2, h3]; ring

private lemma gLong_unit_eq :
    lamLong * (2 - Real.log (2 * lamLong) - (1 / 2) * Real.log (10 * lamLong ^ 2)) - 9 / 20 -
      lamLong * ((1 / 2 : ℝ) * TwoBand.Height.h1_const) =
    3 / 20 + (9 / 40) * Real.log (25 / 27) := by
  unfold lamLong
  rw [h1_const_eq]
  have h1 : Real.log (2 * (3 / 10 : ℝ)) = Real.log 3 - Real.log 5 := by
    rw [show (2 * (3 / 10 : ℝ)) = (3 : ℝ) / 5 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
  have h2 : Real.log (10 * (3 / 10 : ℝ) ^ 2) = 2 * Real.log 3 - Real.log 2 - Real.log 5 := by
    rw [show (10 * (3 / 10 : ℝ) ^ 2) = (3 : ℝ) ^ 2 / (2 * 5 : ℝ) by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast; ring
  have h3 : Real.log (25 / 27 : ℝ) = 2 * Real.log 5 - 3 * Real.log 3 := by
    rw [show (25 / 27 : ℝ) = (5 : ℝ) ^ 2 / (3 : ℝ) ^ 3 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [h1, h2, h3]; ring

private lemma gShort_unit_ge :
    (316 / 1000 : ℝ) ≤
      lamShort * (2 - Real.log (2 * lamShort) - (1 / 2) * Real.log (10 * lamShort ^ 2)) - 9 / 20 -
        lamShort * ((1 / 2 : ℝ) * TwoBand.Height.h0_const) := by
  rw [gShort_unit_eq]
  have hlog := TwoBand.Height.log_ge_two_mul_sub_div_add (r := (65536 / 54675 : ℝ)) (by norm_num)
  linarith [show (316 / 1000 : ℝ) ≤
    3 / 10 + (3 / 32) * (2 * ((65536 / 54675 : ℝ) - 1) / ((65536 / 54675 : ℝ) + 1)) by norm_num]

private lemma gLong_unit_ge :
    (132 / 1000 : ℝ) ≤
      lamLong * (2 - Real.log (2 * lamLong) - (1 / 2) * Real.log (10 * lamLong ^ 2)) - 9 / 20 -
        lamLong * ((1 / 2 : ℝ) * TwoBand.Height.h1_const) := by
  rw [gLong_unit_eq]
  have hlog := Real.one_sub_inv_le_log_of_pos (x := (25 / 27 : ℝ)) (by norm_num)
  linarith [show (132 / 1000 : ℝ) ≤ 3 / 20 + (9 / 40) * (1 - (25 / 27 : ℝ)⁻¹) by norm_num]

/-- Short-flag Profile D net gain lower bound `(316 / 1000) * c`. -/
theorem profileD_short_net_ge {c d : ℝ} (hc : 0 ≤ c) (hd : c / 2 ≤ d) :
    (316 / 1000 : ℝ) * c ≤
      TwoBand.Height.B₁ c (lamShort * c) 1 1 +
      TwoBand.Height.B₂ c d (lamShort * c) 1 2 +
      TwoBand.Height.B₁ c (lamShort * c) 2 5 -
      lamShort * c * ((1 / 2 : ℝ) * TwoBand.Height.h0_const) := by
  have hW := placeW_D_ge_of_half hc hd (lam := lamShort)
    (by unfold lamShort; norm_num) (by unfold lamShort; norm_num)
  have hmul : (316 / 1000 : ℝ) * c ≤
      c * (lamShort * (2 - Real.log (2 * lamShort) - (1 / 2) * Real.log (10 * lamShort ^ 2)) -
        9 / 20 - lamShort * ((1 / 2 : ℝ) * TwoBand.Height.h0_const)) := by
    have := mul_le_mul_of_nonneg_right gShort_unit_ge hc
    linarith
  linarith

/-- Long-flag Profile D net gain lower bound `(132 / 1000) * c`. -/
theorem profileD_long_net_ge {c d : ℝ} (hc : 0 ≤ c) (hd : c / 2 ≤ d) :
    (132 / 1000 : ℝ) * c ≤
      TwoBand.Height.B₁ c (lamLong * c) 1 1 +
      TwoBand.Height.B₂ c d (lamLong * c) 1 2 +
      TwoBand.Height.B₁ c (lamLong * c) 2 5 -
      lamLong * c * ((1 / 2 : ℝ) * TwoBand.Height.h1_const) := by
  have hW := placeW_D_ge_of_half hc hd (lam := lamLong)
    (by unfold lamLong; norm_num) (by unfold lamLong; norm_num)
  have hmul : (132 / 1000 : ℝ) * c ≤
      c * (lamLong * (2 - Real.log (2 * lamLong) - (1 / 2) * Real.log (10 * lamLong ^ 2)) -
        9 / 20 - lamLong * ((1 / 2 : ℝ) * TwoBand.Height.h1_const)) := by
    have := mul_le_mul_of_nonneg_right gLong_unit_ge hc
    linarith
  linarith

/-- For ANY `c ≥ 0` and `d ≥ c / 2`, averaging the Profile D net gains at a short flag (`λ = 3/8`)
and a long flag (`λ = 3/10`) beats `(13 / 10) * (1 / 6) * c = (13 / 60) * c` by a strict margin:
`(224 / 1000) * c ≤ (1 / 2) * (netShort c d + netLong c d)` (note `224/1000 - 13/60 = 11/1500 > 0`)! -/
theorem profileD_avg_net_ge {c d : ℝ} (hc : 0 ≤ c) (hd : c / 2 ≤ d) :
    (224 / 1000 : ℝ) * c ≤
      (1 / 2 : ℝ) *
        ((TwoBand.Height.B₁ c (lamShort * c) 1 1 +
          TwoBand.Height.B₂ c d (lamShort * c) 1 2 +
          TwoBand.Height.B₁ c (lamShort * c) 2 5 -
          lamShort * c * ((1 / 2 : ℝ) * TwoBand.Height.h0_const)) +
         (TwoBand.Height.B₁ c (lamLong * c) 1 1 +
          TwoBand.Height.B₂ c d (lamLong * c) 1 2 +
          TwoBand.Height.B₁ c (lamLong * c) 2 5 -
          lamLong * c * ((1 / 2 : ℝ) * TwoBand.Height.h1_const))) := by
  linarith [profileD_short_net_ge hc hd, profileD_long_net_ge hc hd]

/-- Zero-weight / inactive-place Profile D layer identity:
for `c ≥ 0` and `d ≤ 0`, `B₁(c, 0; [1, 1)) + B₂(c, d, 0; [1, 2)) + B₁(c, 0; [2, 5)) = (1/2) d`. -/
theorem placeW_D_zero_weight {c d : ℝ} (hc : 0 ≤ c) (hd : d ≤ 0) :
    TwoBand.Height.B₁ c 0 1 1 +
    TwoBand.Height.B₂ c d 0 1 2 +
    TwoBand.Height.B₁ c 0 2 5 = (1 / 2 : ℝ) * d := by
  rw [TwoBand.Height.B₁_zero_weight hc, TwoBand.Height.B₂_zero_weight hc hd,
    TwoBand.Height.B₁_zero_weight hc, TwoBand.Height.R_int_eq (by norm_num) (by norm_num)]
  ring

end TwoBand.A245046
