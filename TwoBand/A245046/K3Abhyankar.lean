import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.AtPrime.Extension
import Mathlib.RingTheory.RamificationInertia.Ramification
import TwoBand.A245046.K3Covers

/-!
# A245046 · Abhyankar's Lemma for Unramified `𝔾_m`-Covers

Builds on `TwoBand.A245046.K3Covers` (`hermite_minkowski_P1` and `ramificationIdx_eq_one_of_pow_eq_unit`)
to prove `abhyankar_gm_cover`: over an algebraically closed field `k` of characteristic 0, every finite
extension `F / RatFunc k` unramified away from `{0, ∞}` embeds into `RatFunc k` over `k` sending
`RatFunc.X ↦ RatFunc.X ^ m` for some `m ≥ 1`.
-/

noncomputable section

namespace TwoBand.A245046.K3Abhyankar

open Polynomial TwoBand.A245046.K3Covers
open scoped Classical

/-! ### Section 1: Ramification Index Bounds and DVR Uniformizer Criterion -/

section RamificationHelpers

private lemma not_isMaximal_bot_of_irreducible {R : Type*} [CommRing R] {p : R}
    (hp : Irreducible p) : ¬ (⊥ : Ideal R).IsMaximal := by
  intro hmax
  have htop : Ideal.span {p} = ⊤ := by
    by_contra hne
    have hbot : ⊥ = Ideal.span {p} := hmax.eq_of_le hne bot_le
    exact hp.ne_zero (Ideal.span_singleton_eq_bot.mp hbot.symm)
  exact hp.not_isUnit (Ideal.span_singleton_eq_top.mp htop)

/-- For a Dedekind domain `A` with fraction field `K` and finite separable extension `L / K`,
every maximal ideal `Q` of `B := integralClosure A L` has
`1 ≤ Q.ramificationIdx A ≤ Module.finrank K L`. -/
theorem ramificationIdx_le_finrank {A K L : Type*}
    [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (Q : Ideal (integralClosure A L)) [Q.IsMaximal] :
    1 ≤ Q.ramificationIdx A ∧ Q.ramificationIdx A ≤ Module.finrank K L := by
  have : Module.IsTorsionFree A L := Module.IsTorsionFree.of_smul_eq_zero (fun r x h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h1 | h2
    · left
      rw [IsScalarTower.algebraMap_apply A K L] at h1
      exact FaithfulSMul.algebraMap_injective A K
        ((algebraMap K L).injective (by rw [h1, map_zero, map_zero]))
    · exact Or.inr h2)
  have : Module.IsTorsionFree A (integralClosure A L) := IsIntegralClosure.isTorsionFree A L
  have : IsDedekindDomain (integralClosure A L) := integralClosure.isDedekindDomain A K L
  have : Module.Finite A (integralClosure A L) :=
    IsIntegralClosure.finite A K L (integralClosure A L)
  have : Module.Flat A (integralClosure A L) := inferInstance
  have hpos : 1 ≤ Q.ramificationIdx A := Ideal.ramificationIdx_pos Q A
  refine ⟨hpos, ?_⟩
  let p : Ideal A := Q.under A
  have : Q.LiesOver p := ⟨rfl⟩
  have hQ_prime : Q.IsPrime := ‹Q.IsMaximal›.isPrime
  have hp_prime : p.IsPrime := Ideal.isPrime_of_liesOver Q p
  have hQ_mem : Q ∈ p.primesOver (integralClosure A L) := ⟨hQ_prime, inferInstance⟩
  have : IsFractionRing (integralClosure A L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K L (integralClosure A L)
  have : Finite (p.primesOver (integralClosure A L)) :=
    Finite.of_equiv _ (PrimeSpectrum.primesOverOrderIsoFiber A (integralClosure A L) p).symm.toEquiv
  let : Fintype (p.primesOver (integralClosure A L)) := Fintype.ofFinite _
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (R := A) (S := integralClosure A L) (p := p)
  have hrank : Module.finrank A (integralClosure A L) = Module.finrank K L :=
    (IsFractionRing.finrank_eq A K (integralClosure A L) L).symm
  rw [hrank] at hsum
  have hle : Q.ramificationIdx A * Q.inertiaDeg A ≤
      ∑ q : p.primesOver (integralClosure A L), q.1.ramificationIdx A * q.1.inertiaDeg A :=
    Finset.single_le_sum (f := fun q : p.primesOver (integralClosure A L) =>
      q.1.ramificationIdx A * q.1.inertiaDeg A)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨Q, hQ_mem⟩)
  have hiner : 1 ≤ Q.inertiaDeg A := Ideal.inertiaDeg_pos Q A
  calc Q.ramificationIdx A
      = Q.ramificationIdx A * 1 := (mul_one _).symm
    _ ≤ Q.ramificationIdx A * Q.inertiaDeg A := Nat.mul_le_mul_left _ hiner
    _ ≤ Module.finrank K L := hle.trans_eq hsum

/-- An `A`-algebra isomorphism between Dedekind domains preserves ramification indices. -/
private lemma ramificationIdx_eq_of_algEquiv {A B₁ B₂ : Type*}
    [CommRing A] [IsDedekindDomain A]
    [CommRing B₁] [IsDedekindDomain B₁] [Algebra A B₁]
    [CommRing B₂] [IsDedekindDomain B₂] [Algebra A B₂]
    (e : B₁ ≃ₐ[A] B₂) (P : Ideal B₁) [P.IsMaximal]
    (hQ_ne : P.under A ≠ ⊥) (hinj : Function.Injective (algebraMap A B₁)) :
    P.ramificationIdx A = (P.map e.toRingHom).ramificationIdx A := by
  let Q := P.under A
  have : P.LiesOver Q := ⟨rfl⟩
  let P₂ := P.map e.toRingHom
  have hP₂_max : P₂.IsMaximal := Ideal.map_isMaximal_of_equiv e.toRingEquiv
  have hP₂_over : P₂.LiesOver Q := ⟨by
    ext a
    change a ∈ Q ↔ algebraMap A B₂ a ∈ P₂
    rw [← e.commutes a]
    constructor
    · intro ha; exact Ideal.mem_map_of_mem e.toRingHom ha
    · intro ha
      rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at ha
      obtain ⟨b, hb, hbeq⟩ := ha
      show algebraMap A B₁ a ∈ P
      rw [← e.injective hbeq]
      exact hb⟩
  have hmap1_ne : Q.map (algebraMap A B₁) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr hQ_ne
  have hmap_eq : (Q.map (algebraMap A B₁)).map e.toRingHom = Q.map (algebraMap A B₂) := by
    rw [Ideal.map_map]
    congr 1; apply RingHom.ext; intro a; exact e.commutes a
  have hmap2_ne : Q.map (algebraMap A B₂) ≠ ⊥ := by
    rw [← hmap_eq]
    exact (Ideal.map_eq_bot_iff_of_injective e.injective).not.mpr hmap1_ne
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity Q P hmap1_ne,
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity Q P₂ hmap2_ne, ← hmap_eq]
  apply multiplicity_eq_of_emultiplicity_eq
  rw [emultiplicity_eq_emultiplicity_iff]
  intro d
  constructor
  · rintro ⟨J, hJ⟩
    refine ⟨J.map e.toRingHom, ?_⟩
    rw [hJ, Ideal.map_mul, Ideal.map_pow]
  · rintro ⟨K, hK⟩
    refine ⟨K.comap e.toRingHom, ?_⟩
    have hK' : K = (K.comap e.toRingHom).map e.toRingHom :=
      (Ideal.map_comap_of_surjective e.toRingHom e.surjective K).symm
    rw [hK', ← Ideal.map_pow, ← Ideal.map_mul] at hK
    have hcom := congrArg (Ideal.comap e.toRingHom) hK
    rwa [Ideal.comap_map_of_bijective e.toRingHom e.bijective,
      Ideal.comap_map_of_bijective e.toRingHom e.bijective] at hcom

/-- Ramification index bound transferred across an `A`-algebra equivalence `B ≃ₐ[A] integralClosure A L`. -/
private lemma ramificationIdx_le_finrank_of_equiv {A K L B : Type*}
    [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra A L] [IsScalarTower A K L]
    [CommRing B] [IsDedekindDomain B] [Algebra A B]
    (e : B ≃ₐ[A] integralClosure A L) (P : Ideal B) [P.IsMaximal]
    (hQ_ne : P.under A ≠ ⊥) (hinj : Function.Injective (algebraMap A B)) :
    P.ramificationIdx A ≤ Module.finrank K L := by
  have htfL : Module.IsTorsionFree A L :=
    ⟨fun a ha m₁ m₂ hm => mul_left_cancel₀
      (fun (h0 : algebraMap A L a = 0) => ha.ne_zero (FaithfulSMul.algebraMap_injective A K ((algebraMap K L).injective
        (by rw [← IsScalarTower.algebraMap_apply A K L, h0, map_zero, map_zero]))))
      (by simpa only [Algebra.smul_def] using hm)⟩
  have : Module.IsTorsionFree A (integralClosure A L) := IsIntegralClosure.isTorsionFree A L
  have : IsDedekindDomain (integralClosure A L) := integralClosure.isDedekindDomain A K L
  have hmax : (P.map e.toRingHom).IsMaximal := Ideal.map_isMaximal_of_equiv e.toRingEquiv
  rw [ramificationIdx_eq_of_algEquiv e P hQ_ne hinj]
  exact (ramificationIdx_le_finrank (A := A) (K := K) (L := L) (P.map e.toRingHom)).2

/-- In an extension of DVRs `A → B` with uniformizers `π_A, π_B`, if `algebraMap A B π_A = u * π_B ^ e`
for `u : Bˣ` and `1 ≤ e`, then `(maximalIdeal B).ramificationIdx A = e`. -/
theorem dvr_ramificationIdx_of_uniformizer_eq {A B : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra A B]
    {π_A : A} (hπA : Irreducible π_A)
    {π_B : B} (hπB : Irreducible π_B)
    {e : ℕ} (he : 1 ≤ e) (u : Bˣ)
    (hrel : algebraMap A B π_A = (u : B) * π_B ^ e) :
    (IsLocalRing.maximalIdeal B).ramificationIdx A = e := by
  let mA := IsLocalRing.maximalIdeal A
  let mB := IsLocalRing.maximalIdeal B
  have hmA : mA = Ideal.span {π_A} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π_A).mp hπA
  have hmB : mB = Ideal.span {π_B} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π_B).mp hπB
  have hmap : mA.map (algebraMap A B) = mB ^ e := by
    rw [hmA, Ideal.map_span, Set.image_singleton, hrel,
      Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow, ← hmB]
  have hmB_ne_bot : mB ≠ ⊥ := by
    rw [hmB, Ne, Ideal.span_singleton_eq_bot]; exact hπB.ne_zero
  have hmB_ne_top : mB ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal B).ne_top
  have hmap_ne_bot : mA.map (algebraMap A B) ≠ ⊥ := by
    rw [hmap]; exact pow_ne_zero e hmB_ne_bot
  have hle_under : mA ≤ mB.under A := by
    rw [Ideal.under_def, ← Ideal.map_le_iff_le_comap, hmap]
    exact Ideal.pow_le_self (by omega)
  have hunder_eq : mA = mB.under A := by
    have hne : mB.under A ≠ ⊤ := by
      intro htop
      rw [Ideal.under_def, Ideal.eq_top_iff_one, Ideal.mem_comap, map_one] at htop
      exact hmB_ne_top ((Ideal.eq_top_iff_one mB).mpr htop)
    exact (IsLocalRing.maximalIdeal.isMaximal A).eq_of_le hne hle_under
  have : mB.LiesOver mA := ⟨hunder_eq⟩
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity mA mB hmap_ne_bot, hmap]
  have hmB_not_unit : ¬ IsUnit mB := by
    rw [Ideal.isUnit_iff]; exact hmB_ne_top
  exact multiplicity_pow_self hmB_ne_bot hmB_not_unit e

/-- Converse: in an injective extension of DVRs `A → B` with uniformizers `π_A, π_B` where
`maximalIdeal B` lies over `maximalIdeal A`, `algebraMap A B π_A = u * π_B ^ e` where
`e = (maximalIdeal B).ramificationIdx A`. -/
theorem dvr_exists_unit_mul_uniformizer_pow {A B : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra A B] (hinj : Function.Injective (algebraMap A B))
    [(IsLocalRing.maximalIdeal B).LiesOver (IsLocalRing.maximalIdeal A)]
    {π_A : A} (hπA : Irreducible π_A)
    {π_B : B} (hπB : Irreducible π_B) :
    ∃ u : Bˣ, algebraMap A B π_A = (u : B) * π_B ^ ((IsLocalRing.maximalIdeal B).ramificationIdx A) := by
  have hne : algebraMap A B π_A ≠ 0 := by
    intro h0; exact hπA.ne_zero (hinj (h0.trans (map_zero _).symm))
  obtain ⟨d, hassoc⟩ := IsDiscreteValuationRing.associated_pow_irreducible hne hπB
  obtain ⟨u, hu⟩ := hassoc.symm
  have hu' : algebraMap A B π_A = (u : B) * π_B ^ d := by rw [← hu, mul_comm]
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd : d = 0 := by omega
    rw [hd, pow_zero, mul_one] at hu'
    have hmem : π_A ∈ IsLocalRing.maximalIdeal A := by
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π_A).mp hπA]
      exact Ideal.mem_span_singleton_self π_A
    have hmemB : algebraMap A B π_A ∈ IsLocalRing.maximalIdeal B := by
      have hunder := (IsLocalRing.maximalIdeal B).over_def (IsLocalRing.maximalIdeal A)
      rw [hunder, Ideal.mem_comap] at hmem
      exact hmem
    rw [hu'] at hmemB
    exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top (Ideal.eq_top_of_isUnit_mem _ hmemB u.isUnit)
  have he_eq : (IsLocalRing.maximalIdeal B).ramificationIdx A = d :=
    dvr_ramificationIdx_of_uniformizer_eq hπA hπB hd_pos u hu'
  exact ⟨u, by rw [he_eq]; exact hu'⟩

end RamificationHelpers

/-! ### Section 2: Integrality of `AtZero` under `X ↦ X ^ m` -/

section PowerIntegrality

/-- Over an algebraically closed field `k`, for every polynomial `q ∈ k[X]` with `q(0) ≠ 0`
and every `m ≥ 1`, there exists `h ∈ k[X]` with `h(0) ≠ 0` and `q ∣ h.comp (X ^ m)`. -/
lemma exists_comp_X_pow_dvd {k : Type*} [Field k] [IsAlgClosed k]
    {m : ℕ} :
    ∀ q : k[X], q.coeff 0 ≠ 0 →
      ∃ h : k[X], h.coeff 0 ≠ 0 ∧ q ∣ h.comp (X ^ m) := by
  intro q
  induction hdeg : q.natDegree using Nat.strong_induction_on generalizing q with
  | h d ih =>
    intro hq0
    by_cases hd0 : d = 0
    · refine ⟨q, hq0, ?_⟩
      rw [eq_C_of_natDegree_eq_zero (hdeg.trans hd0), C_comp]
    · have hpos : 0 < q.degree := by
        rw [degree_eq_natDegree (fun h => hq0 (by rw [h, coeff_zero])), hdeg]
        exact_mod_cast Nat.pos_of_ne_zero hd0
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root q (ne_of_gt hpos)
      obtain ⟨q₁, hq₁⟩ := dvd_iff_isRoot.mpr hα
      have hq₁_ne : q₁ ≠ 0 := by
        rintro rfl; simp at hq₁; exact hq0 (by rw [hq₁, coeff_zero])
      have hcoeff0 : q.coeff 0 = -α * q₁.coeff 0 := by
        rw [hq₁, mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub]
      have hα_ne : α ≠ 0 := fun h => hq0 (by rw [hcoeff0, h, neg_zero, zero_mul])
      have hq₁0 : q₁.coeff 0 ≠ 0 := fun h => hq0 (by rw [hcoeff0, h, mul_zero])
      have hdeg_q₁ : q₁.natDegree < d := by
        have h1 := congrArg natDegree hq₁
        rw [natDegree_mul (X_sub_C_ne_zero α) hq₁_ne, natDegree_X_sub_C, hdeg] at h1
        omega
      obtain ⟨h₁, hh₁0, hdvd₁⟩ := ih q₁.natDegree hdeg_q₁ q₁ rfl hq₁0
      refine ⟨(X - C (α ^ m)) * h₁, ?_, ?_⟩
      · rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub]
        exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero m hα_ne)) hh₁0
      · rw [mul_comp, sub_comp, X_comp, C_comp, hq₁]
        have hdvd_lin : (X - C α) ∣ (X ^ m - C (α ^ m)) := by
          rw [map_pow]
          exact sub_dvd_pow_sub_pow X (C α) m
        exact mul_dvd_mul hdvd_lin hdvd₁

/-- The `k`-algebra endomorphism `RatFunc k →ₐ[k] RatFunc k` sending `X ↦ X ^ m`. -/
def ratFuncPow (k : Type*) [Field k] {m : ℕ} (hm : 1 ≤ m) : RatFunc k →ₐ[k] RatFunc k := by
  have hinj : Function.Injective (aeval ((RatFunc.X (K := k)) ^ m) : k[X] →ₐ[k] RatFunc k) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hcomp : aeval ((RatFunc.X (K := k)) ^ m) p =
        algebraMap k[X] (RatFunc k) (p.comp (X ^ m)) := by
      rw [← RatFunc.algebraMap_X, ← map_pow, aeval_algebraMap_apply, comp_eq_aeval]
    rw [hcomp] at hp
    have h0 : p.comp (X ^ m) = 0 :=
      (FaithfulSMul.algebraMap_injective k[X] (RatFunc k)) (hp.trans (map_zero _).symm)
    by_contra hp_ne
    have hdeg_pos : 0 < (X ^ m : k[X]).natDegree := by rw [natDegree_X_pow]; omega
    have hcomp_ne : p.comp (X ^ m) ≠ 0 := by
      intro hzc
      have hlc : (p.comp (X ^ m)).leadingCoeff = p.leadingCoeff * ((X ^ m : k[X]).leadingCoeff) ^ p.natDegree :=
        leadingCoeff_comp hdeg_pos.ne'
      rw [hzc, leadingCoeff_zero, (monic_X_pow m).leadingCoeff, one_pow, mul_one] at hlc
      exact leadingCoeff_ne_zero.mpr hp_ne hlc.symm
    exact hcomp_ne h0
  exact IsFractionRing.liftAlgHom (K := RatFunc k) (g := aeval ((RatFunc.X (K := k)) ^ m)) hinj

@[simp]
lemma ratFuncPow_algebraMap {k : Type*} [Field k] {m : ℕ} (hm : 1 ≤ m) (p : k[X]) :
    ratFuncPow k hm (algebraMap k[X] (RatFunc k) p) = algebraMap k[X] (RatFunc k) (p.comp (X ^ m)) := by
  have h1 : ratFuncPow k hm (algebraMap k[X] (RatFunc k) p) = aeval ((RatFunc.X (K := k)) ^ m) p := by
    dsimp only [ratFuncPow]
    exact IsLocalization.lift_eq (M := nonZeroDivisors k[X]) _ p
  rw [h1, ← RatFunc.algebraMap_X, ← map_pow, aeval_algebraMap_apply, comp_eq_aeval]

@[simp]
lemma ratFuncPow_X {k : Type*} [Field k] {m : ℕ} (hm : 1 ≤ m) :
    ratFuncPow k hm RatFunc.X = (RatFunc.X (K := k)) ^ m := by
  conv_lhs => rw [← RatFunc.algebraMap_X]
  rw [ratFuncPow_algebraMap, X_comp, map_pow, RatFunc.algebraMap_X]

lemma ratFuncPow_comm_inv {k : Type*} [Field k] {m : ℕ} (hm : 1 ≤ m) (r : RatFunc k) :
    ratFuncInv k (ratFuncPow k hm r) = ratFuncPow k hm (ratFuncInv k r) := by
  have heq : (ratFuncInv k).toAlgHom.comp (ratFuncPow k hm) =
      (ratFuncPow k hm).comp (ratFuncInv k).toAlgHom := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (nonZeroDivisors k[X])
    apply Polynomial.ringHom_ext
    · intro c
      change ratFuncInv k (ratFuncPow k hm (algebraMap k (RatFunc k) c)) =
        ratFuncPow k hm (ratFuncInv k (algebraMap k (RatFunc k) c))
      rw [AlgHom.commutes, AlgEquiv.commutes, AlgHom.commutes]
    · change ratFuncInv k (ratFuncPow k hm (algebraMap k[X] (RatFunc k) X)) =
        ratFuncPow k hm (ratFuncInv k (algebraMap k[X] (RatFunc k) X))
      rw [RatFunc.algebraMap_X, ratFuncPow_X, map_pow, ratFuncInv_X, map_inv₀, ratFuncPow_X, inv_pow]
  exact AlgHom.congr_fun heq r

/-- `ratFuncPow k hm` maps `AtZero k` into `AtZero k`, sending `sZero k ↦ sZero k ^ m`. -/
def atZeroPow (k : Type*) [Field k] {m : ℕ} (hm : 1 ≤ m) : AtZero k →+* AtZero k := by
  have hmap : ∀ a : AtZero k, ratFuncPow k hm (a : RatFunc k) ∈ AtZero k := by
    intro a
    obtain ⟨⟨p, ⟨q, hq⟩⟩, ha_eq⟩ :=
      IsLocalization.mk'_surjective (Ideal.span ({X} : Set k[X])).primeCompl a
    have ha_eq' : IsLocalization.mk' (AtZero k) p ⟨q, hq⟩ = a := ha_eq
    have hq0 : q.coeff 0 ≠ 0 := fun h0 =>
      hq (Ideal.mem_span_singleton.mpr (X_dvd_iff.mpr h0))
    have hqcomp0 : (q.comp (X ^ m)).coeff 0 ≠ 0 := by
      have hev : (q.comp (X ^ m)).eval 0 = q.coeff 0 := by
        rw [eval_comp, eval_pow, eval_X, zero_pow (by omega), coeff_zero_eq_eval_zero]
      rwa [coeff_zero_eq_eval_zero, hev]
    have hqcomp_mem : q.comp (X ^ m) ∈ (Ideal.span ({X} : Set k[X])).primeCompl := by
      intro hmem
      exact hqcomp0 (X_dvd_iff.mp (Ideal.mem_span_singleton.mp hmem))
    have ha_val : (a : RatFunc k) = algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q := by
      have hspec := IsLocalization.mk'_spec' (AtZero k) p ⟨q, hq⟩
      rw [ha_eq'] at hspec
      have hval := congrArg (algebraMap (AtZero k) (RatFunc k)) hspec
      rw [map_mul, ← IsScalarTower.algebraMap_apply k[X] (AtZero k) (RatFunc k),
        ← IsScalarTower.algebraMap_apply k[X] (AtZero k) (RatFunc k)] at hval
      have hq_ne : algebraMap k[X] (RatFunc k) q ≠ 0 := by
        intro h0
        have : q = 0 := (FaithfulSMul.algebraMap_injective k[X] (RatFunc k)) (h0.trans (map_zero _).symm)
        exact hq0 (by rw [this, coeff_zero])
      exact eq_div_of_mul_eq hq_ne (by rw [mul_comm]; exact hval)
    let res : AtZero k := IsLocalization.mk' (AtZero k) (p.comp (X ^ m)) ⟨q.comp (X ^ m), hqcomp_mem⟩
    have hres_val : (res : RatFunc k) = ratFuncPow k hm (a : RatFunc k) := by
      rw [ha_val, map_div₀, ratFuncPow_algebraMap, ratFuncPow_algebraMap]
      have hspec := IsLocalization.mk'_spec' (AtZero k) (p.comp (X ^ m)) ⟨q.comp (X ^ m), hqcomp_mem⟩
      have hval := congrArg (algebraMap (AtZero k) (RatFunc k)) hspec
      rw [map_mul, ← IsScalarTower.algebraMap_apply k[X] (AtZero k) (RatFunc k),
        ← IsScalarTower.algebraMap_apply k[X] (AtZero k) (RatFunc k)] at hval
      have hqc_ne : algebraMap k[X] (RatFunc k) (q.comp (X ^ m)) ≠ 0 := by
        intro h0
        have : q.comp (X ^ m) = 0 :=
          (FaithfulSMul.algebraMap_injective k[X] (RatFunc k)) (h0.trans (map_zero _).symm)
        exact hqcomp0 (by rw [this, coeff_zero])
      exact eq_div_of_mul_eq hqc_ne (by rw [mul_comm]; exact hval)
    rw [← hres_val]
    exact res.2
  exact {
    toFun := fun a => ⟨ratFuncPow k hm (a : RatFunc k), hmap a⟩
    map_one' := Subtype.ext (map_one _)
    map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
    map_zero' := Subtype.ext (map_zero _)
    map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
  }

lemma atZeroPow_sZero {k : Type*} [Field k] {m : ℕ} (hm : 1 ≤ m) :
    atZeroPow k hm (sZero k) = (sZero k) ^ m := by
  apply Subtype.ext
  change ratFuncPow k hm (algebraMap (AtZero k) (RatFunc k) (sZero k)) =
    (algebraMap (AtZero k) (RatFunc k) (sZero k)) ^ m
  have hs : algebraMap (AtZero k) (RatFunc k) (sZero k) = RatFunc.X := by
    simp only [sZero, ← IsScalarTower.algebraMap_apply k[X] (AtZero k) (RatFunc k), RatFunc.algebraMap_X]
  rw [hs, ratFuncPow_X]

/-- Over an algebraically closed field `k`, `atZeroPow k hm : AtZero k →+* AtZero k` is integral! -/
lemma atZeroPow_isIntegral {k : Type*} [Field k] [IsAlgClosed k] {m : ℕ} (hm : 1 ≤ m) :
    (atZeroPow k hm).IsIntegral := by
  let : Algebra (AtZero k) (AtZero k) := (atZeroPow k hm).toAlgebra
  have hs_int : IsIntegral (AtZero k) (sZero k) := by
    refine ⟨X ^ m - C (sZero k), monic_X_pow_sub_C _ (by omega), ?_⟩
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
    change (sZero k) ^ m - atZeroPow k hm (sZero k) = 0
    rw [atZeroPow_sZero, sub_self]
  have hpoly_int : ∀ p : k[X], IsIntegral (AtZero k) (algebraMap k[X] (AtZero k) p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add]; exact hp₁.add hp₂
    | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
        have hc : IsIntegral (AtZero k) (algebraMap k[X] (AtZero k) (C c)) := by
          have : algebraMap k[X] (AtZero k) (C c) = atZeroPow k hm (algebraMap k[X] (AtZero k) (C c)) := by
            apply Subtype.ext
            change algebraMap k[X] (RatFunc k) (C c) = ratFuncPow k hm (algebraMap k[X] (RatFunc k) (C c))
            rw [ratFuncPow_algebraMap, C_comp]
          rw [this]; exact isIntegral_algebraMap
        exact hc.mul (hs_int.pow n)
  intro a
  obtain ⟨⟨p, ⟨q, hq⟩⟩, ha_eq⟩ :=
    IsLocalization.mk'_surjective (Ideal.span ({X} : Set k[X])).primeCompl a
  have ha_eq' : IsLocalization.mk' (AtZero k) p ⟨q, hq⟩ = a := ha_eq
  have hq0 : q.coeff 0 ≠ 0 := fun h0 =>
    hq (Ideal.mem_span_singleton.mpr (X_dvd_iff.mpr h0))
  obtain ⟨h, hh0, g, hg⟩ := exists_comp_X_pow_dvd (m := m) q hq0
  have hh_mem : h ∈ (Ideal.span ({X} : Set k[X])).primeCompl := fun hmem =>
    hh0 (X_dvd_iff.mp (Ideal.mem_span_singleton.mp hmem))
  have hh_unit : IsUnit (algebraMap k[X] (AtZero k) h) :=
    IsLocalization.map_units (AtZero k) ⟨h, hh_mem⟩
  let inv_h : AtZero k := (↑(hh_unit.unit⁻¹) : AtZero k)
  have ha_expr : a = atZeroPow k hm inv_h * algebraMap k[X] (AtZero k) (p * g) := by
    have hq_unit : IsUnit (algebraMap k[X] (AtZero k) q) :=
      IsLocalization.map_units (AtZero k) ⟨q, hq⟩
    apply hq_unit.mul_left_cancel
    have h1 : algebraMap k[X] (AtZero k) q * a = algebraMap k[X] (AtZero k) p := by
      rw [← ha_eq']; exact IsLocalization.mk'_spec' (AtZero k) p ⟨q, hq⟩
    have h2 : atZeroPow k hm (algebraMap k[X] (AtZero k) h) =
        algebraMap k[X] (AtZero k) (h.comp (X ^ m)) := by
      apply Subtype.ext
      change ratFuncPow k hm (algebraMap k[X] (RatFunc k) h) =
        algebraMap k[X] (RatFunc k) (h.comp (X ^ m))
      exact ratFuncPow_algebraMap hm h
    have h3 : atZeroPow k hm inv_h * algebraMap k[X] (AtZero k) (h.comp (X ^ m)) = 1 := by
      rw [← h2, ← map_mul]
      change atZeroPow k hm ((↑(hh_unit.unit⁻¹) : AtZero k) * (hh_unit.unit : AtZero k)) = 1
      rw [Units.inv_mul, map_one]
    rw [h1]
    calc algebraMap k[X] (AtZero k) p
        = 1 * algebraMap k[X] (AtZero k) p := (one_mul _).symm
      _ = (atZeroPow k hm inv_h * algebraMap k[X] (AtZero k) (h.comp (X ^ m))) *
            algebraMap k[X] (AtZero k) p := by rw [h3]
      _ = (atZeroPow k hm inv_h * (algebraMap k[X] (AtZero k) q * algebraMap k[X] (AtZero k) g)) *
            algebraMap k[X] (AtZero k) p := by rw [hg, map_mul]
      _ = algebraMap k[X] (AtZero k) q *
            (atZeroPow k hm inv_h * algebraMap k[X] (AtZero k) (p * g)) := by
              rw [map_mul]; ring
  rw [ha_expr]
  exact isIntegral_algebraMap.mul (hpoly_int (p * g))

end PowerIntegrality

/-! ### Section 3: Local Abhyankar Lemma over a Characteristic-Zero DVR -/

section LocalAbhyankar

set_option maxHeartbeats 1600000 in
/-- **Local Abhyankar Lemma over a characteristic-zero DVR:**
Let `A_u ⊆ A_t` be DVRs containing a characteristic-zero field `k`, with fraction fields `K_u ⊆ K_t`,
uniformizers `π_u, π_t` satisfying `algebraMap A_u A_t π_u = π_t ^ m` (`1 ≤ m`) and `A_t` integral
over `A_u`. Let `K_u → F → E` and `K_t → E` be a compatible diamond of finite extensions such that
`E = F(t)` (where `t = algebraMap A_t E π_t`) and every `1 ≤ e ≤ [F : K_u]` divides `m`.
Then every maximal ideal `P` of `integralClosure A_t E` has `P.ramificationIdx A_t = 1`. -/
theorem abhyankar_local {k A_u K_u A_t K_t F E : Type*}
    [Field k] [CharZero k]
    [CommRing A_u] [IsDomain A_u] [IsDiscreteValuationRing A_u] [Algebra k A_u]
    [Field K_u] [Algebra A_u K_u] [IsFractionRing A_u K_u]
    [CommRing A_t] [IsDomain A_t] [IsDiscreteValuationRing A_t] [Algebra A_u A_t] [Algebra.IsIntegral A_u A_t]
    [Field K_t] [Algebra A_t K_t] [IsFractionRing A_t K_t] [Algebra K_u K_t]
    [Algebra A_u K_t] [IsScalarTower A_u K_u K_t] [IsScalarTower A_u A_t K_t]
    [Field F] [Algebra K_u F] [FiniteDimensional K_u F]
    [Algebra A_u F] [IsScalarTower A_u K_u F]
    [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra K_u E] [IsScalarTower K_u F E]
    [Algebra A_u E] [IsScalarTower A_u K_u E] [IsScalarTower A_u F E]
    [Algebra K_t E] [FiniteDimensional K_t E] [IsScalarTower K_u K_t E]
    [Algebra A_t E] [IsScalarTower A_t K_t E] [IsScalarTower A_u A_t E]
    {π_u : A_u} (hπu : Irreducible π_u)
    {π_t : A_t} (hπt : Irreducible π_t)
    {m : ℕ} (hm : 1 ≤ m)
    (hpow : algebraMap A_u A_t π_u = π_t ^ m)
    (hgen : Algebra.adjoin F {algebraMap A_t E π_t} = ⊤)
    (hdvd_m : ∀ e : ℕ, 1 ≤ e → e ≤ Module.finrank K_u F → e ∣ m)
    (P : Ideal (integralClosure A_t E)) [P.IsMaximal] :
    P.ramificationIdx A_t = 1 := by
  let : Algebra k K_u := ((algebraMap A_u K_u).comp (algebraMap k A_u)).toAlgebra
  have : CharZero K_u := charZero_of_injective_algebraMap (algebraMap k K_u).injective
  have : CharZero K_t := charZero_of_injective_algebraMap (algebraMap K_u K_t).injective
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K_u F).injective
  have : FiniteDimensional K_u E := Module.Finite.trans F E
  have : Algebra.IsSeparable K_u F := inferInstance
  have : Algebra.IsSeparable K_u E := inferInstance
  have : Algebra.IsSeparable K_t E := inferInstance
  have : Algebra.IsSeparable F E := inferInstance
  -- Torsion-freeness and Dedekind/finiteness instances
  have htf_Au_F : Module.IsTorsionFree A_u F := Module.IsTorsionFree.of_smul_eq_zero (fun r x h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h1 | h2
    · left
      rw [IsScalarTower.algebraMap_apply A_u K_u F] at h1
      exact FaithfulSMul.algebraMap_injective A_u K_u
        ((algebraMap K_u F).injective (by rw [h1, map_zero, map_zero]))
    · exact Or.inr h2)
  have htf_Au_E : Module.IsTorsionFree A_u E := Module.IsTorsionFree.of_smul_eq_zero (fun r x h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h1 | h2
    · left
      rw [IsScalarTower.algebraMap_apply A_u K_u E] at h1
      exact FaithfulSMul.algebraMap_injective A_u K_u
        ((algebraMap K_u E).injective (by rw [h1, map_zero, map_zero]))
    · exact Or.inr h2)
  have htf_At_E : Module.IsTorsionFree A_t E := Module.IsTorsionFree.of_smul_eq_zero (fun r x h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h1 | h2
    · left
      rw [IsScalarTower.algebraMap_apply A_t K_t E] at h1
      exact FaithfulSMul.algebraMap_injective A_t K_t
        ((algebraMap K_t E).injective (by rw [h1, map_zero, map_zero]))
    · exact Or.inr h2)
  -- `O_F := integralClosure A_u F` and `O_E := integralClosure A_t E` (= `integralClosure A_u E`)
  let O_F := integralClosure A_u F
  let O_E := integralClosure A_t E
  have : Module.IsTorsionFree A_u O_F := IsIntegralClosure.isTorsionFree A_u F
  have : Module.IsTorsionFree A_t O_E := IsIntegralClosure.isTorsionFree A_t E
  have : IsDedekindDomain O_F := integralClosure.isDedekindDomain A_u K_u F
  have : Module.Finite A_u O_F := IsIntegralClosure.finite A_u K_u F O_F
  have : IsFractionRing O_F F := IsIntegralClosure.isFractionRing_of_finite_extension A_u K_u F O_F
  have : IsDedekindDomain O_E := integralClosure.isDedekindDomain A_t K_t E
  have : Module.Finite A_t O_E := IsIntegralClosure.finite A_t K_t E O_E
  have : IsFractionRing O_E E := IsIntegralClosure.isFractionRing_of_finite_extension A_t K_t E O_E
  -- Show `O_E` is ALSO `integralClosure A_u E` (so `O_F` embeds into `O_E` and `A_u ⊆ O_F ⊆ O_E`)
  have hOE_eq_Au : ∀ x : E, x ∈ O_E ↔ IsIntegral A_u x := fun x => by
    constructor
    · intro hx; exact isIntegral_trans (R := A_u) (A := A_t) x hx
    · intro hx; exact IsIntegral.tower_top (R := A_u) (A := A_t) hx
  -- Equip `O_E` with `Algebra A_u O_E` and `Algebra O_F O_E`
  let : Algebra A_u O_E := ((algebraMap A_t O_E).comp (algebraMap A_u A_t)).toAlgebra
  have : IsScalarTower A_u A_t O_E := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A_u O_E E := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap A_u E r = algebraMap O_E E (algebraMap A_t O_E (algebraMap A_u A_t r))
    rw [← IsScalarTower.algebraMap_apply A_t O_E E, ← IsScalarTower.algebraMap_apply A_u A_t E]
  let mapOF_OE : O_F →+* O_E := {
    toFun := fun x => ⟨algebraMap F E (algebraMap O_F F x),
      (hOE_eq_Au _).mpr (x.2.map (IsScalarTower.toAlgHom A_u F E))⟩
    map_one' := Subtype.ext (by simp)
    map_mul' := fun _ _ => Subtype.ext (by simp)
    map_zero' := Subtype.ext (by simp)
    map_add' := fun _ _ => Subtype.ext (by simp)
  }
  let : Algebra O_F O_E := mapOF_OE.toAlgebra
  have : IsScalarTower A_u O_F O_E := IsScalarTower.of_algebraMap_eq fun r => by
    apply Subtype.ext
    change algebraMap A_t E (algebraMap A_u A_t r) = algebraMap F E (algebraMap O_F F (algebraMap A_u O_F r))
    rw [← IsScalarTower.algebraMap_apply A_u A_t E, ← IsScalarTower.algebraMap_apply A_u O_F F,
      ← IsScalarTower.algebraMap_apply A_u F E]
  have : IsScalarTower O_F O_E E := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : IsScalarTower O_F F E := IsScalarTower.of_algebraMap_eq fun x => rfl
  have hOF_OE_inj : Function.Injective (algebraMap O_F O_E) := fun x y h => by
    have hE := congrArg Subtype.val h
    exact FaithfulSMul.algebraMap_injective O_F F ((algebraMap F E).injective hE)
  have htf_OF_OE : Module.IsTorsionFree O_F O_E := Module.IsTorsionFree.of_smul_eq_zero (fun r x h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h1 | h2
    · exact Or.inl (hOF_OE_inj (h1.trans (map_zero _).symm))
    · exact Or.inr h2)
  have : Module.Flat O_F O_E := inferInstance
  have : Module.Flat A_t O_E := inferInstance
  -- Step 1: Lower bound `P.ramificationIdx A_u = m * P.ramificationIdx A_t`
  have hm_At_ram : (IsLocalRing.maximalIdeal A_t).ramificationIdx A_u = m := by
    have hrel : algebraMap A_u A_t π_u = ((1 : A_tˣ) : A_t) * π_t ^ m := by
      simp [hpow]
    exact dvr_ramificationIdx_of_uniformizer_eq hπu hπt hm 1 hrel
  have hP_under_At : P.under A_t = IsLocalRing.maximalIdeal A_t := by
    have hmax : (P.under A_t).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
        (algebraMap A_t O_E) (Algebra.IsIntegral.isIntegral (R := A_t)) P
    exact IsLocalRing.eq_maximalIdeal hmax
  have : P.LiesOver (IsLocalRing.maximalIdeal A_t) := ⟨hP_under_At.symm⟩
  have hP_ram_lower : P.ramificationIdx A_u = m * P.ramificationIdx A_t := by
    rw [Ideal.ramificationIdx_tower (R := A_u) (S := A_t) (T := O_E)
      (q := IsLocalRing.maximalIdeal A_t) (r := P), hm_At_ram]
  -- Step 2: Analyze `Q := P.under O_F`, localize at `Q`, and prove `P.ramificationIdx O_F ≤ r`
  let Q : Ideal O_F := P.under O_F
  have : P.LiesOver Q := ⟨rfl⟩
  have hOE_int_OF : Algebra.IsIntegral O_F O_E := ⟨fun x => by
    obtain ⟨p, hp1, hp2⟩ := (hOE_eq_Au x.1).mp x.2
    have hx_Au : IsIntegral A_u x := ⟨p, hp1, FaithfulSMul.algebraMap_injective O_E E (by
      rw [map_zero, hom_eval₂, ← IsScalarTower.algebraMap_eq A_u O_E E]
      exact hp2)⟩
    exact IsIntegral.tower_top (R := A_u) (A := O_F) hx_Au⟩
  have hQ_max : Q.IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap O_F O_E)
      hOE_int_OF.isIntegral P
  have hQ_prime : Q.IsPrime := hQ_max.isPrime
  have hQ_ne_bot : Q ≠ ⊥ := by
    intro hbot
    have hAu_bot : Q.under A_u = ⊥ := by
      rw [Ideal.under_def, hbot]
      ext r
      simp only [Ideal.mem_comap, Ideal.mem_bot]
      exact ⟨fun h => FaithfulSMul.algebraMap_injective A_u O_F (h.trans (map_zero _).symm),
        fun h => by rw [h, map_zero]⟩
    have hQ_under_max : (Q.under A_u).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap A_u O_F)
        (Algebra.IsIntegral.isIntegral (R := A_u)) Q
    rw [hAu_bot] at hQ_under_max
    exact not_isMaximal_bot_of_irreducible hπu hQ_under_max
  set e := Q.ramificationIdx A_u
  have ⟨he_ge1, he_le_deg⟩ := ramificationIdx_le_finrank (A := A_u) (K := K_u) (L := F) Q
  obtain ⟨r, hr_eq⟩ := hdvd_m e he_ge1 he_le_deg
  have hr_ge1 : 1 ≤ r := by
    by_contra hr0; have : r = 0 := by omega
    rw [this, mul_zero] at hr_eq; omega
  -- Localize `O_F` at `Q` as a subalgebra `R_Q ⊆ F`
  have hQ_le_nzd : Q.primeCompl ≤ nonZeroDivisors O_F := fun _ hx =>
    mem_nonZeroDivisors_of_ne_zero fun h0 => hx (h0 ▸ Ideal.zero_mem Q)
  let R_Q := Localization.subalgebra F Q.primeCompl hQ_le_nzd
  have : IsLocalization.AtPrime R_Q Q := Localization.subalgebra.isLocalization_subalgebra F _ _
  have : IsDiscreteValuationRing R_Q :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O_F (P := Q) hQ_ne_bot R_Q
  have : IsFractionRing R_Q F := Localization.subalgebra.isFractionRing F _ _
  let : Algebra k R_Q := ((algebraMap O_F R_Q).comp ((algebraMap A_u O_F).comp (algebraMap k A_u))).toAlgebra
  let : Algebra A_u R_Q := ((algebraMap O_F R_Q).comp (algebraMap A_u O_F)).toAlgebra
  have : IsScalarTower A_u O_F R_Q := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra R_Q E := {
    algebraMap := (algebraMap F E).comp (algebraMap R_Q F)
    commutes' := fun _ _ => mul_comm _ _
    smul_def' := fun r x => Algebra.smul_def (r : F) x
  }
  have : IsScalarTower R_Q F E := ⟨fun a b x => mul_smul (a : F) b x⟩
  have : IsScalarTower O_F R_Q F := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : IsScalarTower O_F R_Q E := ⟨fun a b x => mul_smul (a : F) (b : F) x⟩
  -- Check `(maximalIdeal R_Q).ramificationIdx A_u = e` and write `π_u = w_Q * π_Q ^ e` in `R_Q`
  have hQ_under_Au : Q.under A_u = IsLocalRing.maximalIdeal A_u := by
    have hmax := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap A_u O_F)
      (Algebra.IsIntegral.isIntegral (R := A_u)) Q
    exact IsLocalRing.eq_maximalIdeal hmax
  have : Q.LiesOver (IsLocalRing.maximalIdeal A_u) := ⟨hQ_under_Au.symm⟩
  have hmRQ_eq : IsLocalRing.maximalIdeal R_Q = Q.map (algebraMap O_F R_Q) :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal Q R_Q).symm
  have hmRQ_liesOver_Q : (IsLocalRing.maximalIdeal R_Q).LiesOver Q := by
    rw [hmRQ_eq]
    exact IsLocalization.liesOver_map_of_isPrime_disjoint Q.primeCompl R_Q
      (Set.disjoint_compl_left_iff_subset.mpr le_rfl)
  have hmRQ_liesOver_Au : (IsLocalRing.maximalIdeal R_Q).LiesOver (IsLocalRing.maximalIdeal A_u) :=
    Ideal.LiesOver.trans (IsLocalRing.maximalIdeal R_Q) Q (IsLocalRing.maximalIdeal A_u)
  obtain ⟨π_Q, hπQ⟩ := IsDiscreteValuationRing.exists_irreducible R_Q
  have hmRQ_ram_Au : (IsLocalRing.maximalIdeal R_Q).ramificationIdx A_u = e := by
    have hflat_OF_RQ : Module.Flat O_F R_Q := IsLocalization.flat R_Q Q.primeCompl
    rw [Ideal.ramificationIdx_tower (R := A_u) (S := O_F) (T := R_Q)
      (q := Q) (r := IsLocalRing.maximalIdeal R_Q)]
    have hmap_ne : Q.map (algebraMap O_F R_Q) ≠ ⊥ := by
      rw [← hmRQ_eq]
      intro hbot
      exact not_isMaximal_bot_of_irreducible hπQ (hbot ▸ IsLocalRing.maximalIdeal.isMaximal R_Q)
    have h1 : (IsLocalRing.maximalIdeal R_Q).ramificationIdx O_F = 1 := by
      rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity Q (IsLocalRing.maximalIdeal R_Q) hmap_ne,
        ← hmRQ_eq]
      have hnot_unit : ¬ IsUnit (IsLocalRing.maximalIdeal R_Q) := by
        rw [Ideal.isUnit_iff]; exact (IsLocalRing.maximalIdeal.isMaximal R_Q).ne_top
      simpa using multiplicity_pow_self (hmRQ_eq ▸ hmap_ne) hnot_unit 1
    rw [h1, mul_one]
  have hAu_RQ_inj : Function.Injective (algebraMap A_u R_Q) := fun x y h => by
    have hF := congrArg (algebraMap R_Q F) h
    have hx : algebraMap R_Q F (algebraMap A_u R_Q x) = algebraMap A_u F x := by
      rw [IsScalarTower.algebraMap_apply A_u O_F R_Q, ← IsScalarTower.algebraMap_apply O_F R_Q F,
        ← IsScalarTower.algebraMap_apply A_u O_F F]
    have hy : algebraMap R_Q F (algebraMap A_u R_Q y) = algebraMap A_u F y := by
      rw [IsScalarTower.algebraMap_apply A_u O_F R_Q, ← IsScalarTower.algebraMap_apply O_F R_Q F,
        ← IsScalarTower.algebraMap_apply A_u O_F F]
    rw [hx, hy] at hF
    exact FaithfulSMul.algebraMap_injective A_u K_u
      ((algebraMap K_u F).injective (by
        rw [← IsScalarTower.algebraMap_apply A_u K_u F, ← IsScalarTower.algebraMap_apply A_u K_u F]
        exact hF))
  obtain ⟨w_Q, hwQ⟩ := dvr_exists_unit_mul_uniformizer_pow hAu_RQ_inj hπu hπQ
  rw [hmRQ_ram_Au] at hwQ
  -- Define `z := t ^ r / π_Q ∈ E`, satisfying `z ^ e = w_Q ∈ R_Qˣ`
  let tE : E := algebraMap A_t E π_t
  let πQE : E := algebraMap R_Q E π_Q
  have hπQE_ne : πQE ≠ 0 := by
    intro h0
    have h0' : algebraMap F E (algebraMap R_Q F π_Q) = 0 := h0
    have h1 : algebraMap R_Q F π_Q = 0 := (algebraMap F E).injective (h0'.trans (map_zero _).symm)
    exact hπQ.ne_zero (FaithfulSMul.algebraMap_injective R_Q F (h1.trans (map_zero _).symm))
  let z : E := tE ^ r / πQE
  have hz_pow : z ^ e = algebraMap R_Q E (w_Q : R_Q) := by
    rw [div_pow, ← pow_mul, mul_comm r e, ← hr_eq]
    have htEm : tE ^ m = algebraMap A_u E π_u := by
      change (algebraMap A_t E π_t) ^ m = algebraMap A_u E π_u
      rw [← map_pow, ← hpow, ← IsScalarTower.algebraMap_apply A_u A_t E]
    have hπu_RQ : algebraMap A_u E π_u = algebraMap R_Q E (algebraMap A_u R_Q π_u) := by
      rw [IsScalarTower.algebraMap_apply A_u O_F R_Q, ← IsScalarTower.algebraMap_apply O_F R_Q E,
        IsScalarTower.algebraMap_apply O_F F E, ← IsScalarTower.algebraMap_apply A_u O_F F,
        ← IsScalarTower.algebraMap_apply A_u F E]
    rw [htEm, hπu_RQ, hwQ, map_mul, map_pow, mul_div_cancel_right₀ _ (pow_ne_zero e hπQE_ne)]
  -- Intermediate field `F₁ := F(z) ⊆ E`
  let F₁ : IntermediateField F E := IntermediateField.adjoin F {z}
  have hz_F₁ : z ∈ F₁ := IntermediateField.mem_adjoin_simple_self F z
  let z₁ : F₁ := ⟨z, hz_F₁⟩
  let : Algebra R_Q F₁ := {
    algebraMap := (algebraMap F F₁).comp (algebraMap R_Q F)
    commutes' := fun _ _ => mul_comm _ _
    smul_def' := fun r x => Algebra.smul_def (r : F) x
  }
  have : IsScalarTower R_Q F F₁ := ⟨fun a b x => mul_smul (a : F) b x⟩
  have : IsScalarTower R_Q F₁ E := ⟨fun a b x => smul_mul_assoc (a : F) (b : E) x⟩
  have : FiniteDimensional F F₁ := inferInstance
  have : FiniteDimensional F₁ E := inferInstance
  have : Algebra.IsSeparable F₁ E := inferInstance
  have htf_RQ_F₁ : Module.IsTorsionFree R_Q F₁ := Module.IsTorsionFree.of_smul_eq_zero (fun a x h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h1 | h2
    · left
      rw [IsScalarTower.algebraMap_apply R_Q F F₁] at h1
      exact FaithfulSMul.algebraMap_injective R_Q F
        ((algebraMap F F₁).injective (by rw [h1, map_zero, map_zero]))
    · exact Or.inr h2)
  have htf_RQ_E : Module.IsTorsionFree R_Q E := Module.IsTorsionFree.of_smul_eq_zero (fun a x h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h1 | h2
    · left
      rw [IsScalarTower.algebraMap_apply R_Q F E] at h1
      exact FaithfulSMul.algebraMap_injective R_Q F
        ((algebraMap F E).injective (by rw [h1, map_zero, map_zero]))
    · exact Or.inr h2)
  let O₁ := integralClosure R_Q F₁
  let O_EQ := integralClosure R_Q E
  have : Module.IsTorsionFree R_Q O₁ :=
    ⟨fun a ha m₁ m₂ hm => Subtype.ext (mul_left_cancel₀
      (fun h0 => ha.ne_zero (FaithfulSMul.algebraMap_injective R_Q F ((algebraMap F F₁).injective
        (by rw [← IsScalarTower.algebraMap_apply R_Q F F₁, h0, map_zero, map_zero]))))
      (show algebraMap R_Q F₁ a * (m₁ : F₁) = algebraMap R_Q F₁ a * (m₂ : F₁) by
        simpa only [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap] using
          congrArg Subtype.val hm))⟩
  have : Module.IsTorsionFree R_Q O_EQ :=
    ⟨fun a ha m₁ m₂ hm => Subtype.ext (mul_left_cancel₀
      (fun h0 => ha.ne_zero (FaithfulSMul.algebraMap_injective R_Q F ((algebraMap F E).injective
        (by rw [← IsScalarTower.algebraMap_apply R_Q F E, h0, map_zero, map_zero]))))
      (show algebraMap R_Q E a * (m₁ : E) = algebraMap R_Q E a * (m₂ : E) by
        simpa only [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap] using
          congrArg Subtype.val hm))⟩
  have : IsDedekindDomain O₁ := integralClosure.isDedekindDomain R_Q F F₁
  have : Module.Finite R_Q O₁ := IsIntegralClosure.finite R_Q F F₁ O₁
  have : IsFractionRing O₁ F₁ := IsIntegralClosure.isFractionRing_of_finite_extension R_Q F F₁ O₁
  have : IsDedekindDomain O_EQ := integralClosure.isDedekindDomain R_Q F E
  have : Module.Finite R_Q O_EQ := IsIntegralClosure.finite R_Q F E O_EQ
  have : IsFractionRing O_EQ E := IsIntegralClosure.isFractionRing_of_finite_extension R_Q F E O_EQ
  -- `z₁` is integral over `R_Q` with `z₁^e = w_Q`, generating `F₁/F`, so `O₁/R_Q` is unramified!
  have hz₁_pow : z₁ ^ e = algebraMap R_Q F₁ (w_Q : R_Q) := by
    apply Subtype.ext
    change z ^ e = algebraMap R_Q E (w_Q : R_Q)
    exact hz_pow
  have hz₁_int : IsIntegral R_Q z₁ := by
    refine ⟨X ^ e - C (w_Q : R_Q), monic_X_pow_sub_C _ (by omega), ?_⟩
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, hz₁_pow, sub_self]
  let zO₁ : O₁ := ⟨z₁, hz₁_int⟩
  have hzO₁_gen : Algebra.adjoin F {algebraMap O₁ F₁ zO₁} = ⊤ := by
    have hsub : F₁.toSubalgebra = Algebra.adjoin F {z} :=
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsIntegral.isIntegral (R := F) z).isAlgebraic
    rw [eq_top_iff]
    intro x _
    have hx_alg : x.1 ∈ Algebra.adjoin F {z} := hsub ▸ x.2
    -- Map `Algebra.adjoin F {z}` back into `F₁` via `adjoin_induction`
    have hmem : ∀ y : E, y ∈ Algebra.adjoin F {z} → ∀ hy : y ∈ F₁,
        (⟨y, hy⟩ : F₁) ∈ Algebra.adjoin F {z₁} := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem u hu =>
          intro hy'
          rw [Set.mem_singleton_iff] at hu; subst hu
          exact Algebra.subset_adjoin (Set.mem_singleton z₁)
      | algebraMap c =>
          intro hy'
          exact Subalgebra.algebraMap_mem _ c
      | add u v hu_alg hv_alg ihu ihv =>
          intro hy'
          have hu' : u ∈ F₁ := show u ∈ F₁.toSubalgebra by rw [hsub]; exact hu_alg
          have hv' : v ∈ F₁ := show v ∈ F₁.toSubalgebra by rw [hsub]; exact hv_alg
          exact Subalgebra.add_mem _ (ihu hu') (ihv hv')
      | mul u v hu_alg hv_alg ihu ihv =>
          intro hy'
          have hu' : u ∈ F₁ := show u ∈ F₁.toSubalgebra by rw [hsub]; exact hu_alg
          have hv' : v ∈ F₁ := show v ∈ F₁.toSubalgebra by rw [hsub]; exact hv_alg
          exact Subalgebra.mul_mem _ (ihu hu') (ihv hv')
    exact hmem x.1 hx_alg x.2
  have hzO₁_pow : zO₁ ^ e = algebraMap R_Q O₁ (w_Q : R_Q) := Subtype.ext hz₁_pow
  have hO₁_unr : ∀ (Q₁ : Ideal O₁) [Q₁.IsMaximal], Q₁.ramificationIdx R_Q = 1 :=
    fun Q₁ _ => ramificationIdx_eq_one_of_pow_eq_unit k F zO₁ hzO₁_gen he_ge1 w_Q hzO₁_pow Q₁
  -- Bound `[E : F₁] ≤ r` since `E = F₁(tE)` and `tE ^ r = π_Q * z ∈ F₁`
  have hfinrank_le_r : Module.finrank F₁ E ≤ r := by
    have ht_pow_F₁ : tE ^ r = algebraMap F₁ E (algebraMap R_Q F₁ π_Q * z₁) := by
      change tE ^ r = πQE * z
      rw [mul_div_cancel₀ _ hπQE_ne]
    have ht_root : aeval tE (X ^ r - C (algebraMap R_Q F₁ π_Q * z₁)) = 0 := by
      simp only [map_sub, map_pow, aeval_X, aeval_C, ht_pow_F₁, sub_self]
    have hpoly_ne : (X ^ r - C (algebraMap R_Q F₁ π_Q * z₁) : F₁[X]) ≠ 0 :=
      (monic_X_pow_sub_C _ (by omega)).ne_zero
    have hmin_le : (minpoly F₁ tE).natDegree ≤ r := by
      have hdvd := minpoly.dvd F₁ tE ht_root
      have h1 := natDegree_le_of_dvd hdvd hpoly_ne
      rwa [natDegree_X_pow_sub_C] at h1
    have hF₁_t_top : IntermediateField.adjoin F₁ {tE} = ⊤ := by
      rw [eq_top_iff]
      intro y hy_top
      clear hy_top
      have hy : y ∈ Algebra.adjoin F {tE} := by rw [hgen]; trivial
      induction hy using Algebra.adjoin_induction with
      | mem u hu =>
          rw [Set.mem_singleton_iff] at hu; subst hu
          exact IntermediateField.mem_adjoin_simple_self F₁ tE
      | algebraMap c =>
          exact IntermediateField.algebraMap_mem _ (algebraMap F F₁ c)
      | add _ _ _ _ ih1 ih2 => exact add_mem ih1 ih2
      | mul _ _ _ _ ih1 ih2 => exact mul_mem ih1 ih2
    have hdeg_eq : Module.finrank F₁ E = (minpoly F₁ tE).natDegree := by
      have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := F₁) tE)
      rw [hF₁_t_top] at h1
      simpa using h1
    omega
  -- Compare `O_EQ` with `integralClosure O₁ E` and localize `O_E → O_EQ` at `Q.primeCompl`
  have hO_EQ_eq_O₁ : ∀ x : E, x ∈ O_EQ ↔ IsIntegral O₁ x := fun x => by
    constructor
    · intro hx; exact IsIntegral.tower_top (R := R_Q) (A := O₁) hx
    · intro hx; exact isIntegral_trans (R := R_Q) (A := O₁) x hx
  let e_O₁_OEQ : O₁ →+* O_EQ := {
    toFun := fun x => ⟨algebraMap F₁ E (algebraMap O₁ F₁ x),
      x.2.map (IsScalarTower.toAlgHom R_Q F₁ E)⟩
    map_one' := Subtype.ext (by simp)
    map_mul' := fun _ _ => Subtype.ext (by simp)
    map_zero' := Subtype.ext (by simp)
    map_add' := fun _ _ => Subtype.ext (by simp)
  }
  let : Algebra O₁ O_EQ := e_O₁_OEQ.toAlgebra
  have : IsScalarTower R_Q O₁ O_EQ := IsScalarTower.of_algebraMap_eq fun a => Subtype.ext rfl
  have : IsScalarTower O₁ O_EQ E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hO₁_OEQ_inj : Function.Injective (algebraMap O₁ O_EQ) := fun x y h => by
    have hval : (algebraMap O₁ O_EQ x).1 = (algebraMap O₁ O_EQ y).1 := congrArg Subtype.val h
    exact FaithfulSMul.algebraMap_injective O₁ F₁ ((algebraMap F₁ E).injective hval)
  have htf_O₁_OEQ : Module.IsTorsionFree O₁ O_EQ :=
    ⟨fun a ha m₁ m₂ hm => by
      have hmul : algebraMap O₁ O_EQ a * m₁ = algebraMap O₁ O_EQ a * m₂ := by
        simpa only [Algebra.smul_def] using hm
      have hne : algebraMap O₁ O_EQ a ≠ 0 := fun h0 =>
        ha.ne_zero (hO₁_OEQ_inj (h0.trans (map_zero _).symm))
      exact mul_left_cancel₀ hne hmul⟩
  have : Module.Flat O₁ O_EQ :=
    (IsDedekindDomain.flat_iff_torsion_eq_bot (R := O₁) (M := O_EQ)).mpr
      ((Submodule.isTorsionFree_iff_torsion_eq_bot (R := O₁) (M := O_EQ)).mp htf_O₁_OEQ)
  -- Ring equiv `O_EQ ≃ₐ[O₁] integralClosure O₁ E`
  let eqOEQ_ic : O_EQ ≃ₐ[O₁] integralClosure O₁ E := {
    toFun := fun x => ⟨x.1, (hO_EQ_eq_O₁ x.1).mp x.2⟩
    invFun := fun x => ⟨x.1, (hO_EQ_eq_O₁ x.1).mpr x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl
  }
  have : IsScalarTower A_u R_Q E := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A_u O_F R_Q, IsScalarTower.algebraMap_apply R_Q F E,
      ← IsScalarTower.algebraMap_apply O_F R_Q F, ← IsScalarTower.algebraMap_apply A_u O_F F,
      ← IsScalarTower.algebraMap_apply A_u F E]
  -- Embed `O_E → O_EQ` and show `O_EQ` is the localization of `O_E` at `Q.primeCompl`
  let mapOE_OEQ : O_E →+* O_EQ := {
    toFun := fun x => ⟨x.1, IsIntegral.tower_top (R := A_u) (A := R_Q) ((hOE_eq_Au x.1).mp x.2)⟩
    map_one' := Subtype.ext rfl
    map_mul' := fun _ _ => Subtype.ext rfl
    map_zero' := Subtype.ext rfl
    map_add' := fun _ _ => Subtype.ext rfl
  }
  let : Algebra O_E O_EQ := mapOE_OEQ.toAlgebra
  have : IsScalarTower O_F O_E O_EQ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower O_F R_Q O_EQ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower O_E O_EQ E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  -- Identify `O_E` with `integralClosure O_F E` to invoke `IsLocalization.integralClosure`
  have hOE_eq_icOF : ∀ x : E, x ∈ O_E ↔ IsIntegral O_F x := fun x => by
    constructor
    · intro hx; exact IsIntegral.tower_top (R := A_u) (A := O_F) ((hOE_eq_Au x).mp hx)
    · intro hx; exact (hOE_eq_Au x).mpr (isIntegral_trans (R := A_u) (A := O_F) x hx)
  let eqOE_icOF : O_E ≃+* integralClosure O_F E := {
    toFun := fun x => ⟨x.1, (hOE_eq_icOF x.1).mp x.2⟩
    invFun := fun x => ⟨x.1, (hOE_eq_icOF x.1).mpr x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
  }
  have hloc_E : IsLocalization (Algebra.algebraMapSubmonoid E Q.primeCompl) E := by
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · rintro ⟨_, a, ha, rfl⟩
      have ha_ne : a ≠ 0 := fun h0 => ha (h0 ▸ Ideal.zero_mem Q)
      exact isUnit_iff_ne_zero.mpr (fun h0 =>
        ha_ne (FaithfulSMul.algebraMap_injective O_F F ((algebraMap F E).injective (h0.trans (map_zero _).symm))))
    · intro x; exact ⟨⟨x, 1⟩, by simp⟩
    · intro a b h; exact ⟨1, by simpa using h⟩
  have hloc_OEQ : IsLocalization (Algebra.algebraMapSubmonoid O_E Q.primeCompl) O_EQ := by
    let : Algebra (integralClosure O_F E) O_EQ :=
      ((algebraMap O_E O_EQ).comp eqOE_icOF.symm.toRingHom).toAlgebra
    have : IsScalarTower (integralClosure O_F E) O_EQ E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower O_F (integralClosure O_F E) O_EQ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hloc' : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure O_F E) Q.primeCompl) O_EQ :=
      IsLocalization.integralClosure (R := O_F) (S := E) (Rf := R_Q) (Sf := E) Q.primeCompl
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · rintro ⟨_, a, ha, rfl⟩
      exact IsLocalization.map_units O_EQ
        (⟨algebraMap O_F (integralClosure O_F E) a, a, ha, rfl⟩ :
          Algebra.algebraMapSubmonoid (integralClosure O_F E) Q.primeCompl)
    · intro y
      obtain ⟨⟨x, ⟨_, a, ha, rfl⟩⟩, hx⟩ :=
        IsLocalization.surj (Algebra.algebraMapSubmonoid (integralClosure O_F E) Q.primeCompl) y
      exact ⟨⟨eqOE_icOF.symm x, ⟨algebraMap O_F O_E a, a, ha, rfl⟩⟩, hx⟩
    · intro a b hab
      have hab' : algebraMap (integralClosure O_F E) O_EQ (eqOE_icOF a) =
          algebraMap (integralClosure O_F E) O_EQ (eqOE_icOF b) := hab
      obtain ⟨⟨_, c, hc, rfl⟩, h⟩ :=
        (IsLocalization.eq_iff_exists (Algebra.algebraMapSubmonoid (integralClosure O_F E) Q.primeCompl) O_EQ).mp hab'
      refine ⟨⟨algebraMap O_F O_E c, c, hc, rfl⟩, ?_⟩
      exact eqOE_icOF.injective h
  -- Transfer `P` to `P_Q := P.map (algebraMap O_E O_EQ)`
  let P_Q := P.map (algebraMap O_E O_EQ)
  have hPQ_max : P_Q.IsMaximal :=
    IsLocalization.isMaximal_of_isMaximal_disjoint
      (Algebra.algebraMapSubmonoid O_E Q.primeCompl) O_EQ P
      (Ideal.disjoint_primeCompl_of_liesOver P Q)
  have hPQ_prime : P_Q.IsPrime := hPQ_max.isPrime
  have hPQ_ram_eq :=
    IsLocalization.AtPrime.ramificationIdx_map_eq_ramificationIdx (R := O_F) (S := O_E) Q R_Q O_EQ P
  -- Compute `P_Q.ramificationIdx R_Q` via `R_Q ⊆ O₁ ⊆ O_EQ`
  let Q₁ : Ideal O₁ := P_Q.under O₁
  have : P_Q.LiesOver Q₁ := ⟨rfl⟩
  have hOEQ_int_O₁ : Algebra.IsIntegral O₁ O_EQ := ⟨fun x => by
    obtain ⟨p, hp1, hp2⟩ := (hO_EQ_eq_O₁ x.1).mp x.2
    exact ⟨p, hp1, FaithfulSMul.algebraMap_injective O_EQ E (by
      rw [map_zero, hom_eval₂, ← IsScalarTower.algebraMap_eq O₁ O_EQ E]
      exact hp2)⟩⟩
  have hQ₁_max : Q₁.IsMaximal :=
    Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := O₁) (S := O_EQ) P_Q
  have hPQ_ram_O₁ : Ideal.ramificationIdx (S := O_EQ) P_Q O₁ ≤ r := by
    have hQ₁_ne_bot : P_Q.under O₁ ≠ ⊥ := by
      intro hbot
      have hRQ_bot : Q₁.under R_Q = ⊥ := by
        rw [Ideal.under_def, show Q₁ = ⊥ from hbot]
        ext a
        simp only [Ideal.mem_comap, Ideal.mem_bot]
        exact ⟨fun h => FaithfulSMul.algebraMap_injective R_Q F ((algebraMap F F₁).injective (by
            have h' : algebraMap R_Q F₁ a = 0 := congrArg Subtype.val h
            rw [IsScalarTower.algebraMap_apply R_Q F F₁] at h'
            exact h'.trans (map_zero _).symm)),
          fun h => by rw [h, map_zero]⟩
      have hRQ_max : (Q₁.under R_Q).IsMaximal :=
        Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R_Q) (S := O₁) Q₁
      rw [hRQ_bot] at hRQ_max
      exact not_isMaximal_bot_of_irreducible hπQ hRQ_max
    exact (ramificationIdx_le_finrank_of_equiv (A := O₁) (K := F₁) (L := E) (B := O_EQ)
      eqOEQ_ic P_Q hQ₁_ne_bot hO₁_OEQ_inj).trans hfinrank_le_r
  have hPQ_ram_le_r : Ideal.ramificationIdx (S := O_EQ) P_Q R_Q ≤ r := by
    rw [Ideal.ramificationIdx_tower (R := R_Q) (S := O₁) (T := O_EQ) (q := Q₁) (r := P_Q),
      hO₁_unr Q₁, one_mul]
    exact hPQ_ram_O₁
  -- Step 3: Combine `m * P.ramificationIdx A_t = P.ramificationIdx A_u = e * P.ramificationIdx O_F ≤ e * r = m`
  have hP_ram_upper : P.ramificationIdx A_u ≤ m := by
    rw [Ideal.ramificationIdx_tower (R := A_u) (S := O_F) (T := O_E) (q := Q) (r := P),
      ← hPQ_ram_eq, hr_eq]
    exact Nat.mul_le_mul_left e hPQ_ram_le_r
  have hP_pos : 1 ≤ P.ramificationIdx A_t := Ideal.ramificationIdx_pos P A_t
  rw [hP_ram_lower] at hP_ram_upper
  nlinarith

end LocalAbhyankar

/-! ### Section 4: Global `𝔾_m`-Cover Theorem (`abhyankar_gm_cover`) -/

section GlobalGmCover

/-- Type synonym viewing a field `E` as a `RatFunc k`-algebra via an explicit `k`-algebra hom
`φ : RatFunc k →ₐ[k] E` (with `k[X]` and `AtZero k` acting compatibly). -/
def ViaRatFunc {k E : Type*} [Field k] [Field E] [Algebra k E] (_φ : RatFunc k →ₐ[k] E) := E

namespace ViaRatFunc

variable {k E : Type*} [Field k] [Field E] [Algebra k E] {φ : RatFunc k →ₐ[k] E}

instance instField : Field (ViaRatFunc φ) := ‹Field E›

def equiv (φ : RatFunc k →ₐ[k] E) : E ≃+* ViaRatFunc φ := RingEquiv.refl E

instance instAlgebraRatFunc : Algebra (RatFunc k) (ViaRatFunc φ) :=
  ((equiv φ).toRingHom.comp φ.toRingHom).toAlgebra

instance instAlgebraPoly : Algebra k[X] (ViaRatFunc φ) :=
  (((equiv φ).toRingHom.comp φ.toRingHom).comp (algebraMap k[X] (RatFunc k))).toAlgebra

instance instIsScalarTowerPoly : IsScalarTower k[X] (RatFunc k) (ViaRatFunc φ) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance instAlgebraAtZero : Algebra (AtZero k) (ViaRatFunc φ) where
  algebraMap := (algebraMap (RatFunc k) (ViaRatFunc φ)).comp (algebraMap (AtZero k) (RatFunc k))
  commutes' _ _ := mul_comm _ _
  smul_def' r x := Algebra.smul_def (r : RatFunc k) x

instance instIsScalarTowerAtZero : IsScalarTower (AtZero k) (RatFunc k) (ViaRatFunc φ) :=
  ⟨fun a b x => mul_smul (a : RatFunc k) b x⟩

end ViaRatFunc

/-- Type synonym for `AtZero k` acting as the base ring of the `m`-th power cover `X ↦ X ^ m`,
avoiding any `Algebra (AtZero k) (AtZero k)` or `Subalgebra.instSMul` instance diamond. -/
def BaseAtZero (k : Type*) [Field k] (_m : ℕ) : Type _ := ↥(AtZero k)

/-- Type synonym for `RatFunc k` acting as the base field of the `m`-th power cover `X ↦ X ^ m`. -/
def BaseRatFunc (k : Type*) [Field k] (_m : ℕ) := RatFunc k

/-- Type synonym for `k[X]` acting as the base ring of the `m`-th power cover `X ↦ X ^ m`. -/
def BasePoly (k : Type*) [Field k] (_m : ℕ) := k[X]

namespace PowBase

variable {k : Type*} [Field k] {m : ℕ}

instance instCommRingAtZero : CommRing (BaseAtZero k m) := inferInstanceAs (CommRing (AtZero k))
instance instIsDomainAtZero : IsDomain (BaseAtZero k m) := inferInstanceAs (IsDomain (AtZero k))
instance instDVRAtZero : IsDiscreteValuationRing (BaseAtZero k m) :=
  inferInstanceAs (IsDiscreteValuationRing (AtZero k))
instance instAlgebraKAtZero : Algebra k (BaseAtZero k m) :=
  inferInstanceAs (Algebra k (AtZero k))

instance instFieldRatFunc : Field (BaseRatFunc k m) := inferInstanceAs (Field (RatFunc k))
instance instAlgebraAtZeroRatFunc : Algebra (BaseAtZero k m) (BaseRatFunc k m) :=
  inferInstanceAs (Algebra (AtZero k) (RatFunc k))
instance instIsFractionRingAtZero : IsFractionRing (BaseAtZero k m) (BaseRatFunc k m) :=
  inferInstanceAs (IsFractionRing (AtZero k) (RatFunc k))

instance instCommRingPoly : CommRing (BasePoly k m) := inferInstanceAs (CommRing k[X])
instance instIsDedekindPoly : IsDedekindDomain (BasePoly k m) :=
  inferInstanceAs (IsDedekindDomain k[X])
instance instAlgebraPolyRatFunc : Algebra (BasePoly k m) (BaseRatFunc k m) :=
  inferInstanceAs (Algebra k[X] (RatFunc k))
instance instIsFractionRingPoly : IsFractionRing (BasePoly k m) (BaseRatFunc k m) :=
  inferInstanceAs (IsFractionRing k[X] (RatFunc k))

/-- Identity ring equiv `AtZero k ≃+* BaseAtZero k m`. -/
def equivAtZero : AtZero k ≃+* BaseAtZero k m := RingEquiv.refl _
/-- Identity ring equiv `RatFunc k ≃+* BaseRatFunc k m`. -/
def equivRatFunc : RatFunc k ≃+* BaseRatFunc k m := RingEquiv.refl _
/-- Identity ring equiv `k[X] ≃+* BasePoly k m`. -/
def equivPoly : k[X] ≃+* BasePoly k m := RingEquiv.refl _

end PowBase

set_option maxHeartbeats 1600000 in
/-- Core of `abhyankar_gm_cover`, stated for a generic extension field `E / F` with `E = F[t]`
and `t ^ m = algebraMap (RatFunc k) E RatFunc.X` to avoid `AdjoinRoot` instance diamonds. -/
private theorem abhyankar_gm_cover_aux {k F E : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field F] [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F]
    [Algebra k[X] F] [IsScalarTower k[X] (RatFunc k) F]
    [Field E] [Algebra k E] [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E]
    [Algebra k[X] E] [IsScalarTower k[X] (RatFunc k) E]
    [Algebra F E] [IsScalarTower k F E] [IsScalarTower (RatFunc k) F E]
    [IsScalarTower k[X] F E] [FiniteDimensional F E]
    (hunr : ∀ (P : Ideal (integralClosure k[X] F)) [P.IsMaximal],
      P.under k[X] ≠ Ideal.span {X} → P.ramificationIdx k[X] = 1)
    (m : ℕ) (hm : 1 ≤ m)
    (hdvd_m_all : ∀ e : ℕ, 1 ≤ e → e ≤ Module.finrank (RatFunc k) F → e ∣ m)
    (t : E) (ht_pow : t ^ m = algebraMap F E (algebraMap (RatFunc k) F RatFunc.X))
    (ht_gen : Algebra.adjoin F {t} = ⊤) :
    ∃ (ι : F →ₐ[k] RatFunc k),
      ι (algebraMap (RatFunc k) F RatFunc.X) = (RatFunc.X (K := k)) ^ m := by
  have : CharZero (RatFunc k) :=
    charZero_of_injective_algebraMap (algebraMap k (RatFunc k)).injective
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  set n := Module.finrank (RatFunc k) F
  let u : F := algebraMap (RatFunc k) F RatFunc.X
  have hu_ne : u ≠ 0 := by
    intro h0
    exact RatFunc.X_ne_zero ((algebraMap (RatFunc k) F).injective (h0.trans (map_zero _).symm))
  have : FiniteDimensional (RatFunc k) E := Module.Finite.trans F E
  -- Construct the `k`-algebra embedding `φ : RatFunc k →ₐ[k] E` sending `X ↦ t`
  have hφ_inj_poly : Function.Injective (aeval t : k[X] →ₐ[k] E) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp_ne
    have ht_alg : IsAlgebraic k t := ⟨p, hp_ne, hp⟩
    have ht_int : IsIntegral k t := isAlgebraic_iff_isIntegral.mp ht_alg
    have huE_int : IsIntegral k (algebraMap (RatFunc k) E RatFunc.X) := by
      have : algebraMap (RatFunc k) E RatFunc.X = t ^ m := by
        rw [ht_pow, ← IsScalarTower.algebraMap_apply (RatFunc k) F E]
      rw [this]; exact ht_int.pow m
    obtain ⟨q, hq_mon, hq_eval⟩ := huE_int
    have hq_ne : q ≠ 0 := hq_mon.ne_zero
    have hq_map : aeval (algebraMap (RatFunc k) E RatFunc.X) q =
        algebraMap (RatFunc k) E (algebraMap k[X] (RatFunc k) q) := by
      rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_algebraMap_apply, aeval_X_left]
      rfl
    rw [← aeval_def, hq_map] at hq_eval
    have hq0 : q = 0 := FaithfulSMul.algebraMap_injective k[X] (RatFunc k)
      ((algebraMap (RatFunc k) E).injective (by rw [hq_eval, map_zero, map_zero]))
    exact hq_ne hq0
  let φ : RatFunc k →ₐ[k] E :=
    IsFractionRing.liftAlgHom (K := RatFunc k) (g := aeval t) hφ_inj_poly
  have hφ_X : φ RatFunc.X = t := by
    rw [← RatFunc.algebraMap_X]
    change IsLocalization.lift _ (algebraMap k[X] (RatFunc k) X) = t
    rw [IsLocalization.lift_eq (M := nonZeroDivisors k[X])]
    exact aeval_X t
  have hφ_pow : ∀ r : RatFunc k, φ (ratFuncPow k hm r) = algebraMap (RatFunc k) E r := by
    have heq : φ.comp (ratFuncPow k hm) = IsScalarTower.toAlgHom k (RatFunc k) E := by
      apply AlgHom.coe_ringHom_injective
      apply IsLocalization.ringHom_ext (nonZeroDivisors k[X])
      apply Polynomial.ringHom_ext
      · intro c
        change φ (ratFuncPow k hm (algebraMap k (RatFunc k) c)) =
          algebraMap (RatFunc k) E (algebraMap k (RatFunc k) c)
        rw [AlgHom.commutes, AlgHom.commutes, ← IsScalarTower.algebraMap_apply k (RatFunc k) E]
      · change φ (ratFuncPow k hm (algebraMap k[X] (RatFunc k) X)) =
          algebraMap (RatFunc k) E (algebraMap k[X] (RatFunc k) X)
        rw [RatFunc.algebraMap_X, ratFuncPow_X, map_pow, hφ_X, ht_pow,
          ← IsScalarTower.algebraMap_apply (RatFunc k) F E]
    exact AlgHom.congr_fun heq
  -- View `E` as a `RatFunc k`-algebra via `φ : X ↦ t`
  have hEt_fin : FiniteDimensional (RatFunc k) (ViaRatFunc φ) := by
    let b := Module.finBasis (RatFunc k) E
    refine Module.Finite.of_fg_top (Submodule.fg_def.mpr
      ⟨Set.range (fun i => ViaRatFunc.equiv φ (b i)), Set.finite_range _, ?_⟩)
    rw [eq_top_iff]
    intro y _
    have hy : (ViaRatFunc.equiv φ).symm y = ∑ i, (b.repr ((ViaRatFunc.equiv φ).symm y) i) • b i :=
      (b.sum_repr _).symm
    have hy' : y = ∑ i, (ratFuncPow k hm (b.repr ((ViaRatFunc.equiv φ).symm y) i)) •
        ViaRatFunc.equiv φ (b i) := by
      apply (ViaRatFunc.equiv φ).symm.injective
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def]
      change algebraMap (RatFunc k) E (b.repr ((ViaRatFunc.equiv φ).symm y) i) * b i =
        φ (ratFuncPow k hm (b.repr ((ViaRatFunc.equiv φ).symm y) i)) * b i
      rw [hφ_pow]
    rw [hy']
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- Set up the `PowBase` algebras (`BaseAtZero k m → AtZero k`, `BaseRatFunc k m → RatFunc k`, `F`, `ViaRatFunc φ`)
  let : Algebra (BaseAtZero k m) (AtZero k) :=
    ((atZeroPow k hm).comp (PowBase.equivAtZero (k := k) (m := m)).symm.toRingHom).toAlgebra
  have : Algebra.IsIntegral (BaseAtZero k m) (AtZero k) := ⟨fun a => by
    have hi := atZeroPow_isIntegral (k := k) hm a
    obtain ⟨p, hp_mon, hp_ev⟩ := hi
    refine ⟨p.map (PowBase.equivAtZero (k := k) (m := m)).toRingHom, hp_mon.map _, ?_⟩
    rw [eval₂_map]
    exact hp_ev⟩
  let : Algebra (BaseRatFunc k m) (RatFunc k) :=
    ((ratFuncPow k hm).toRingHom.comp (PowBase.equivRatFunc (k := k) (m := m)).symm.toRingHom).toAlgebra
  let : Algebra (BaseAtZero k m) (RatFunc k) :=
    ((algebraMap (BaseRatFunc k m) (RatFunc k)).comp (algebraMap (BaseAtZero k m) (BaseRatFunc k m))).toAlgebra
  have : IsScalarTower (BaseAtZero k m) (BaseRatFunc k m) (RatFunc k) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (BaseAtZero k m) (AtZero k) (RatFunc k) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra (BaseRatFunc k m) F :=
    ((algebraMap (RatFunc k) F).comp (PowBase.equivRatFunc (k := k) (m := m)).symm.toRingHom).toAlgebra
  let : Algebra (BaseAtZero k m) F :=
    ((algebraMap (BaseRatFunc k m) F).comp (algebraMap (BaseAtZero k m) (BaseRatFunc k m))).toAlgebra
  have : IsScalarTower (BaseAtZero k m) (BaseRatFunc k m) F := IsScalarTower.of_algebraMap_eq' rfl
  let bF_base : Module.Basis (Fin n) (BaseRatFunc k m) F := by
    let b0 := Module.finBasis (RatFunc k) F
    refine Module.Basis.mk (v := fun i => b0 i) ?_ ?_
    · rw [linearIndependent_iff']
      intro s c hsum i hi
      have hsum' : ∑ j ∈ s, ((PowBase.equivRatFunc (k := k) (m := m)).symm (c j)) • b0 j = 0 := by
        rw [← hsum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def]; rfl
      exact (PowBase.equivRatFunc (k := k) (m := m)).symm.injective
        ((linearIndependent_iff'.mp b0.linearIndependent s _ hsum' i hi).trans (map_zero _).symm)
    · intro y _
      have hy : y = ∑ i : Fin n, (PowBase.equivRatFunc (k := k) (m := m) (b0.repr y i)) • b0 i := by
        conv_lhs => rw [← b0.sum_repr y]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def]; rfl
      rw [hy]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : FiniteDimensional (BaseRatFunc k m) F := Module.Finite.of_basis bF_base
  have hfinrank_baseF : Module.finrank (BaseRatFunc k m) F = n := by
    rw [Module.finrank_eq_card_basis bF_base, Fintype.card_fin]
  let : Algebra F (ViaRatFunc φ) := ((ViaRatFunc.equiv φ).toRingHom.comp (algebraMap F E)).toAlgebra
  have : FiniteDimensional F (ViaRatFunc φ) :=
    Module.Finite.of_basis ((Module.finBasis F E).map
      { toFun := ViaRatFunc.equiv φ, invFun := (ViaRatFunc.equiv φ).symm,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl,
        map_smul' := fun r x => by rw [Algebra.smul_def, Algebra.smul_def]; rfl })
  let : Algebra (BaseRatFunc k m) (ViaRatFunc φ) :=
    ((algebraMap F (ViaRatFunc φ)).comp (algebraMap (BaseRatFunc k m) F)).toAlgebra
  have : IsScalarTower (BaseRatFunc k m) F (ViaRatFunc φ) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (BaseRatFunc k m) (RatFunc k) (ViaRatFunc φ) := IsScalarTower.of_algebraMap_eq fun r => by
    change ViaRatFunc.equiv φ (algebraMap F E (algebraMap (RatFunc k) F ((PowBase.equivRatFunc (k := k) (m := m)).symm r))) =
      ViaRatFunc.equiv φ (φ (ratFuncPow k hm ((PowBase.equivRatFunc (k := k) (m := m)).symm r)))
    rw [← IsScalarTower.algebraMap_apply (RatFunc k) F E, hφ_pow]
  let : Algebra (BaseAtZero k m) (ViaRatFunc φ) :=
    ((algebraMap (BaseRatFunc k m) (ViaRatFunc φ)).comp (algebraMap (BaseAtZero k m) (BaseRatFunc k m))).toAlgebra
  have : IsScalarTower (BaseAtZero k m) (BaseRatFunc k m) (ViaRatFunc φ) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (BaseAtZero k m) F (ViaRatFunc φ) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (BaseAtZero k m) (AtZero k) (ViaRatFunc φ) := IsScalarTower.of_algebraMap_eq fun a => by
    change ViaRatFunc.equiv φ (algebraMap F E (algebraMap (RatFunc k) F (((PowBase.equivAtZero (k := k) (m := m)).symm a : AtZero k) : RatFunc k))) =
      ViaRatFunc.equiv φ (φ (ratFuncPow k hm (((PowBase.equivAtZero (k := k) (m := m)).symm a : AtZero k) : RatFunc k)))
    rw [← IsScalarTower.algebraMap_apply (RatFunc k) F E, hφ_pow]
  -- Local unramifiedness of `(ViaRatFunc φ)` at `0` (`AtZero k`) via `abhyankar_local`
  have hAtZero_unr : ∀ (P0 : Ideal (integralClosure (AtZero k) (ViaRatFunc φ))) [P0.IsMaximal],
      P0.ramificationIdx (AtZero k) = 1 := by
    intro P0 _
    have hπu : Irreducible (PowBase.equivAtZero (k := k) (m := m) (sZero k)) := sZero_irreducible k
    have hpow_s : algebraMap (BaseAtZero k m) (AtZero k)
        (PowBase.equivAtZero (k := k) (m := m) (sZero k)) = (sZero k) ^ m :=
      atZeroPow_sZero hm
    have hgen0 : Algebra.adjoin F {algebraMap (AtZero k) (ViaRatFunc φ) (sZero k)} = ⊤ := by
      have hsEt : algebraMap (AtZero k) (ViaRatFunc φ) (sZero k) = ViaRatFunc.equiv φ t := by
        change φ (algebraMap (AtZero k) (RatFunc k) (sZero k)) = t
        have : algebraMap (AtZero k) (RatFunc k) (sZero k) = RatFunc.X := by
          simp only [sZero, ← IsScalarTower.algebraMap_apply k[X] (AtZero k) (RatFunc k), RatFunc.algebraMap_X]
        rw [this, hφ_X]
      rw [hsEt, eq_top_iff]
      suffices ∀ yE : E, yE ∈ Algebra.adjoin F {t} →
          ViaRatFunc.equiv φ yE ∈ Algebra.adjoin F {ViaRatFunc.equiv φ t} by
        intro y _
        simpa using this ((ViaRatFunc.equiv φ).symm y) (by rw [ht_gen]; trivial)
      intro yE hy
      induction hy using Algebra.adjoin_induction with
      | mem x hx =>
          rw [Set.mem_singleton_iff] at hx; subst hx
          exact Algebra.subset_adjoin (Set.mem_singleton _)
      | algebraMap c =>
          exact Subalgebra.algebraMap_mem _ c
      | add _ _ _ _ ih1 ih2 => exact Subalgebra.add_mem _ ih1 ih2
      | mul _ _ _ _ ih1 ih2 => exact Subalgebra.mul_mem _ ih1 ih2
    have hdvd_m : ∀ e : ℕ, 1 ≤ e → e ≤ Module.finrank (BaseRatFunc k m) F → e ∣ m := fun e h1 h2 => by
      rw [hfinrank_baseF] at h2; exact hdvd_m_all e h1 h2
    exact abhyankar_local (k := k) (A_u := BaseAtZero k m) (K_u := BaseRatFunc k m)
      (A_t := AtZero k) (K_t := RatFunc k) (F := F) (E := (ViaRatFunc φ))
      hπu (sZero_irreducible k) hm hpow_s hgen0 hdvd_m P0
  -- Global unramifiedness of `(ViaRatFunc φ)` at EVERY maximal ideal of `k[X]`
  have hfin : ∀ (P : Ideal (integralClosure k[X] (ViaRatFunc φ))) [P.IsMaximal], P.ramificationIdx k[X] = 1 := by
    intro P _
    have htf_poly_Et : Module.IsTorsionFree k[X] (ViaRatFunc φ) := Module.IsTorsionFree.of_smul_eq_zero (fun r x h => by
      rw [Algebra.smul_def, mul_eq_zero] at h
      rcases h with h1 | h2
      · left
        rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) (ViaRatFunc φ)] at h1
        exact FaithfulSMul.algebraMap_injective k[X] (RatFunc k)
          ((algebraMap (RatFunc k) (ViaRatFunc φ)).injective (by rw [h1, map_zero, map_zero]))
      · exact Or.inr h2)
    have : Module.IsTorsionFree k[X] (integralClosure k[X] (ViaRatFunc φ)) := IsIntegralClosure.isTorsionFree k[X] (ViaRatFunc φ)
    have : IsDedekindDomain (integralClosure k[X] (ViaRatFunc φ)) := integralClosure.isDedekindDomain k[X] (RatFunc k) (ViaRatFunc φ)
    have : Module.Finite k[X] (integralClosure k[X] (ViaRatFunc φ)) :=
      IsIntegralClosure.finite k[X] (RatFunc k) (ViaRatFunc φ) (integralClosure k[X] (ViaRatFunc φ))
    have : Module.Flat k[X] (integralClosure k[X] (ViaRatFunc φ)) := inferInstance
    let p : Ideal k[X] := P.under k[X]
    have : P.LiesOver p := ⟨rfl⟩
    have hp_max : p.IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap k[X] (integralClosure k[X] (ViaRatFunc φ)))
        (Algebra.IsIntegral.isIntegral (R := k[X])) P
    by_cases hpX : p = Ideal.span {X}
    · -- Case 1: `P` lies over `(X)` -> localize to `AtZero k` and apply `hAtZero_unr`!
      have : P.LiesOver (Ideal.span ({X} : Set k[X])) := ⟨hpX.symm⟩
      let map_ic : integralClosure k[X] (ViaRatFunc φ) →+* integralClosure (AtZero k) (ViaRatFunc φ) := {
        toFun := fun x => ⟨x.1, IsIntegral.tower_top (R := k[X]) (A := AtZero k) x.2⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl
        map_zero' := Subtype.ext rfl
        map_add' := fun _ _ => Subtype.ext rfl
      }
      let : Algebra (integralClosure k[X] (ViaRatFunc φ)) (integralClosure (AtZero k) (ViaRatFunc φ)) := map_ic.toAlgebra
      have : IsScalarTower (integralClosure k[X] (ViaRatFunc φ)) (integralClosure (AtZero k) (ViaRatFunc φ)) (ViaRatFunc φ) :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      have : IsScalarTower k[X] (integralClosure k[X] (ViaRatFunc φ)) (integralClosure (AtZero k) (ViaRatFunc φ)) :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      have : IsScalarTower k[X] (AtZero k) (integralClosure (AtZero k) (ViaRatFunc φ)) :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      have hloc_Et : IsLocalization (Algebra.algebraMapSubmonoid (ViaRatFunc φ) (Ideal.span ({X} : Set k[X])).primeCompl) (ViaRatFunc φ) := by
        refine ⟨⟨?_, ?_, ?_⟩⟩
        · rintro ⟨_, a, ha, rfl⟩
          have ha_ne : a ≠ 0 := fun h0 => ha (h0 ▸ Ideal.zero_mem _)
          refine isUnit_iff_ne_zero.mpr (fun h0 => ha_ne ?_)
          have h0' : algebraMap k[X] (ViaRatFunc φ) a = 0 := h0
          rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) (ViaRatFunc φ)] at h0'
          exact FaithfulSMul.algebraMap_injective k[X] (RatFunc k)
            (((algebraMap (RatFunc k) (ViaRatFunc φ)).injective (by rw [h0', map_zero])).trans (map_zero _).symm)
        · intro x; exact ⟨⟨x, 1⟩, by simp⟩
        · intro a b h; exact ⟨1, by simpa using h⟩
      have hloc_ic : IsLocalization
          (Algebra.algebraMapSubmonoid (integralClosure k[X] (ViaRatFunc φ)) (Ideal.span ({X} : Set k[X])).primeCompl)
          (integralClosure (AtZero k) (ViaRatFunc φ)) :=
        IsLocalization.integralClosure (R := k[X]) (S := (ViaRatFunc φ)) (Rf := AtZero k) (Sf := (ViaRatFunc φ))
          (Ideal.span ({X} : Set k[X])).primeCompl
      let P0 : Ideal (integralClosure (AtZero k) (ViaRatFunc φ)) :=
        P.map (algebraMap (integralClosure k[X] (ViaRatFunc φ)) (integralClosure (AtZero k) (ViaRatFunc φ)))
      have hP0_max : P0.IsMaximal :=
        IsLocalization.isMaximal_of_isMaximal_disjoint
          (Algebra.algebraMapSubmonoid (integralClosure k[X] (ViaRatFunc φ)) (Ideal.span ({X} : Set k[X])).primeCompl)
          (integralClosure (AtZero k) (ViaRatFunc φ)) P
          (Ideal.disjoint_primeCompl_of_liesOver P (Ideal.span ({X} : Set k[X])))
      have hram_eq : P0.ramificationIdx (AtZero k) = P.ramificationIdx k[X] :=
        IsLocalization.AtPrime.ramificationIdx_map_eq_ramificationIdx
          (Ideal.span ({X} : Set k[X])) (AtZero k) (integralClosure (AtZero k) (ViaRatFunc φ)) P
      rw [← hram_eq]
      exact hAtZero_unr P0
    · -- Case 2: `P` does NOT lie over `(X)` -> `u` is a unit locally in `O_F`, Kummer + `hunr`!
      have : Algebra.IsSeparable (RatFunc k) F := inferInstance
      have : Algebra.IsSeparable (RatFunc k) E := inferInstance
      have : Algebra.IsSeparable F E := inferInstance
      have htf_poly_F : Module.IsTorsionFree k[X] F := Module.IsTorsionFree.of_smul_eq_zero (fun r x h => by
        rw [Algebra.smul_def, mul_eq_zero] at h
        rcases h with h1 | h2
        · left
          rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) F] at h1
          exact FaithfulSMul.algebraMap_injective k[X] (RatFunc k)
            ((algebraMap (RatFunc k) F).injective (by rw [h1, map_zero, map_zero]))
        · exact Or.inr h2)
      have htf_poly_E : Module.IsTorsionFree k[X] E := Module.IsTorsionFree.of_smul_eq_zero (fun r x h => by
        rw [Algebra.smul_def, mul_eq_zero] at h
        rcases h with h1 | h2
        · left
          rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) E] at h1
          exact FaithfulSMul.algebraMap_injective k[X] (RatFunc k)
            ((algebraMap (RatFunc k) E).injective (by rw [h1, map_zero, map_zero]))
        · exact Or.inr h2)
      let O_F := integralClosure k[X] F
      let O_E := integralClosure k[X] E
      have : Module.IsTorsionFree k[X] O_F := IsIntegralClosure.isTorsionFree k[X] F
      have : Module.IsTorsionFree k[X] O_E := IsIntegralClosure.isTorsionFree k[X] E
      have : IsDedekindDomain O_F := integralClosure.isDedekindDomain k[X] (RatFunc k) F
      have : Module.Finite k[X] O_F := IsIntegralClosure.finite k[X] (RatFunc k) F O_F
      have : IsFractionRing O_F F := IsIntegralClosure.isFractionRing_of_finite_extension k[X] (RatFunc k) F O_F
      have : IsDedekindDomain O_E := integralClosure.isDedekindDomain k[X] (RatFunc k) E
      have : Module.Finite k[X] O_E := IsIntegralClosure.finite k[X] (RatFunc k) E O_E
      have : IsFractionRing O_E E := IsIntegralClosure.isFractionRing_of_finite_extension k[X] (RatFunc k) E O_E
      -- `k[X] → k[X]` via `X ↦ X ^ m` (`BasePoly k m → k[X]`) is integral!
      let polyPow : BasePoly k m →+* k[X] :=
        (aeval (X ^ m : k[X])).toRingHom.comp (PowBase.equivPoly (k := k) (m := m)).symm.toRingHom
      let : Algebra (BasePoly k m) k[X] := polyPow.toAlgebra
      have hpolyPow_int : Algebra.IsIntegral (BasePoly k m) k[X] := ⟨fun q => by
        have hX_int : IsIntegral (BasePoly k m) (X : k[X]) := by
          refine ⟨X ^ m - C (PowBase.equivPoly (k := k) (m := m) X), monic_X_pow_sub_C _ (by omega), ?_⟩
          simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
          change (X : k[X]) ^ m - aeval (X ^ m : k[X]) X = 0
          rw [aeval_X, sub_self]
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ h1 h2 => exact h1.add h2
        | monomial d c =>
            rw [← C_mul_X_pow_eq_monomial]
            have hc : IsIntegral (BasePoly k m) (C c : k[X]) := by
              have : (C c : k[X]) = algebraMap (BasePoly k m) k[X] (PowBase.equivPoly (C c)) := by
                change C c = aeval (X ^ m : k[X]) (C c)
                rw [aeval_C]; rfl
              rw [this]; exact isIntegral_algebraMap
            exact hc.mul (hX_int.pow d)⟩
      -- Identify `integralClosure k[X] (ViaRatFunc φ)` with `O_E` via `ViaRatFunc.equiv φ`
      let : Algebra (BasePoly k m) (ViaRatFunc φ) :=
        ((algebraMap k[X] (ViaRatFunc φ)).comp (algebraMap (BasePoly k m) k[X])).toAlgebra
      have : IsScalarTower (BasePoly k m) k[X] (ViaRatFunc φ) := IsScalarTower.of_algebraMap_eq' rfl
      have halg_BasePoly_Et : ∀ q : k[X],
          algebraMap (BasePoly k m) (ViaRatFunc φ) (PowBase.equivPoly q) = ViaRatFunc.equiv φ (algebraMap k[X] E q) := by
        intro q
        rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) E]
        change ViaRatFunc.equiv φ (φ (algebraMap k[X] (RatFunc k) (aeval (X ^ m : k[X]) q))) =
          ViaRatFunc.equiv φ (algebraMap (RatFunc k) E (algebraMap k[X] (RatFunc k) q))
        rw [← hφ_pow, ratFuncPow_algebraMap]
        congr 3
      have hOE_iff_Et : ∀ y : E, IsIntegral k[X] y ↔ IsIntegral k[X] (ViaRatFunc.equiv φ y) := fun y => by
        have hBase : IsIntegral k[X] y ↔ IsIntegral (BasePoly k m) (ViaRatFunc.equiv φ y) := by
          constructor
          · rintro ⟨q, hq_mon, hq_ev⟩
            refine ⟨q.map (PowBase.equivPoly (k := k) (m := m)).toRingHom, hq_mon.map _, ?_⟩
            rw [eval₂_map]
            have hcomp : (algebraMap (BasePoly k m) (ViaRatFunc φ)).comp (PowBase.equivPoly (k := k) (m := m)).toRingHom =
                (ViaRatFunc.equiv φ).toRingHom.comp (algebraMap k[X] E) := by
              apply RingHom.ext; intro r; exact halg_BasePoly_Et r
            rw [hcomp]
            have hev := (hom_eval₂ q (algebraMap k[X] E) (ViaRatFunc.equiv φ).toRingHom y).symm
            change eval₂ _ ((ViaRatFunc.equiv φ).toRingHom y) q = 0
            rw [hev, hq_ev, map_zero]
          · rintro ⟨q, hq_mon, hq_ev⟩
            refine ⟨q.map (PowBase.equivPoly (k := k) (m := m)).symm.toRingHom, hq_mon.map _, ?_⟩
            rw [eval₂_map]
            have hcomp : (algebraMap k[X] E).comp (PowBase.equivPoly (k := k) (m := m)).symm.toRingHom =
                (ViaRatFunc.equiv φ).symm.toRingHom.comp (algebraMap (BasePoly k m) (ViaRatFunc φ)) := by
              apply RingHom.ext; intro r
              apply (ViaRatFunc.equiv φ).injective
              change ViaRatFunc.equiv φ (algebraMap k[X] E ((PowBase.equivPoly (k := k) (m := m)).symm r)) =
                ViaRatFunc.equiv φ ((ViaRatFunc.equiv φ).symm (algebraMap (BasePoly k m) (ViaRatFunc φ) r))
              rw [RingEquiv.apply_symm_apply, ← halg_BasePoly_Et]
              simp
            rw [hcomp]
            have hev := (hom_eval₂ q (algebraMap (BasePoly k m) (ViaRatFunc φ)) (ViaRatFunc.equiv φ).symm.toRingHom
              (ViaRatFunc.equiv φ y)).symm
            change eval₂ _ ((ViaRatFunc.equiv φ).symm.toRingHom (ViaRatFunc.equiv φ y)) q = 0
            rw [hev, hq_ev, map_zero]
        rw [hBase]
        exact ⟨fun h => IsIntegral.tower_top (R := BasePoly k m) (A := k[X]) h,
          fun h => isIntegral_trans (R := BasePoly k m) (A := k[X]) _ h⟩
      let eqOE_OEt : O_E ≃+* integralClosure k[X] (ViaRatFunc φ) := {
        toFun := fun x => ⟨ViaRatFunc.equiv φ x.1, (hOE_iff_Et x.1).mp x.2⟩
        invFun := fun x => ⟨(ViaRatFunc.equiv φ).symm x.1, (hOE_iff_Et _).mpr x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
      }
      let P_E : Ideal O_E := P.comap eqOE_OEt.toRingHom
      have hPE_max : P_E.IsMaximal := Ideal.comap_isMaximal_of_equiv eqOE_OEt
      -- `O_F ⊆ O_E` and `Q := P_E.under O_F`
      let mapOF_OE : O_F →+* O_E := {
        toFun := fun x => ⟨algebraMap F E x.1, x.2.map (IsScalarTower.toAlgHom k[X] F E)⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun _ _ => Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp)
        map_add' := fun _ _ => Subtype.ext (by simp)
      }
      let : Algebra O_F O_E := mapOF_OE.toAlgebra
      have : IsScalarTower k[X] O_F O_E := IsScalarTower.of_algebraMap_eq fun r => by
        apply Subtype.ext
        change algebraMap k[X] E r = algebraMap F E (algebraMap k[X] F r)
        rw [← IsScalarTower.algebraMap_apply k[X] F E]
      have : IsScalarTower O_F O_E E := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have : IsScalarTower O_F F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have hOF_OE_inj : Function.Injective (algebraMap O_F O_E) := fun x y h =>
        FaithfulSMul.algebraMap_injective O_F F ((algebraMap F E).injective (congrArg Subtype.val h))
      have htf_OF_OE : Module.IsTorsionFree O_F O_E := Module.IsTorsionFree.of_smul_eq_zero (fun a x h => by
        rw [Algebra.smul_def, mul_eq_zero] at h
        rcases h with h1 | h2
        · exact Or.inl (hOF_OE_inj (h1.trans (map_zero _).symm))
        · exact Or.inr h2)
      have : Module.Flat O_F O_E := inferInstance
      let Q : Ideal O_F := P_E.under O_F
      have : P_E.LiesOver Q := ⟨rfl⟩
      have hOE_int_OF : Algebra.IsIntegral O_F O_E := ⟨fun x => by
        obtain ⟨p, hp1, hp2⟩ := x.2
        have hx_poly : IsIntegral k[X] x := ⟨p, hp1, FaithfulSMul.algebraMap_injective O_E E (by
          rw [map_zero, hom_eval₂, ← IsScalarTower.algebraMap_eq k[X] O_E E]
          exact hp2)⟩
        exact IsIntegral.tower_top (R := k[X]) (A := O_F) hx_poly⟩
      have hQ_max : Q.IsMaximal :=
        Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap O_F O_E)
          hOE_int_OF.isIntegral P_E
      have hQ_prime : Q.IsPrime := hQ_max.isPrime
      have hQ_not_X : Q.under k[X] ≠ Ideal.span {X} := by
        intro hQX
        have hX_Q : algebraMap k[X] O_F X ∈ Q := by
          have : X ∈ Q.under k[X] := hQX.symm ▸ Ideal.mem_span_singleton_self X
          exact this
        have hu_PE : algebraMap k[X] O_E X ∈ P_E := by
          rw [IsScalarTower.algebraMap_apply k[X] O_F O_E]
          exact hX_Q
        have ht_in_OEt : algebraMap k[X] (integralClosure k[X] (ViaRatFunc φ)) X ∈ P := by
          have hpow_mem : (algebraMap k[X] (integralClosure k[X] (ViaRatFunc φ)) X) ^ m ∈ P := by
            have heq : (algebraMap k[X] (integralClosure k[X] (ViaRatFunc φ)) X) ^ m =
                eqOE_OEt (algebraMap k[X] O_E X) := by
              apply Subtype.ext
              change ViaRatFunc.equiv φ ((φ (algebraMap k[X] (RatFunc k) X)) ^ m) =
                ViaRatFunc.equiv φ (algebraMap k[X] E X)
              rw [RatFunc.algebraMap_X, hφ_X, ht_pow,
                IsScalarTower.algebraMap_apply k[X] (RatFunc k) E, RatFunc.algebraMap_X,
                ← IsScalarTower.algebraMap_apply (RatFunc k) F E]
            rw [heq]; exact hu_PE
          exact ‹P.IsMaximal›.isPrime.mem_of_pow_mem m hpow_mem
        have hle : Ideal.span ({X} : Set k[X]) ≤ p :=
          (Ideal.span_singleton_le_iff_mem p).mpr ht_in_OEt
        exact hpX ((atZero_maximal k).eq_of_le hp_max.ne_top hle).symm
      have hQ_ram : Q.ramificationIdx k[X] = 1 := hunr Q hQ_not_X
      -- Show `P_E.ramificationIdx O_F = 1` by localizing `O_F` at `Q` and applying Kummer lemma!
      have hQ_ne_bot : Q ≠ ⊥ := by
        intro hbot
        have hpoly_bot : Q.under k[X] = ⊥ := by
          rw [Ideal.under_def, hbot]
          ext a; simp only [Ideal.mem_comap, Ideal.mem_bot]
          exact ⟨fun h => FaithfulSMul.algebraMap_injective k[X] O_F (h.trans (map_zero _).symm),
            fun h => by rw [h, map_zero]⟩
        have hQ_under_max := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap k[X] O_F)
          (Algebra.IsIntegral.isIntegral (R := k[X])) Q
        rw [← Ideal.under_def, hpoly_bot] at hQ_under_max
        exact not_isMaximal_bot_of_irreducible irreducible_X hQ_under_max
      have hQ_le_nzd : Q.primeCompl ≤ nonZeroDivisors O_F := fun _ hx =>
        mem_nonZeroDivisors_of_ne_zero fun h0 => hx (h0 ▸ Ideal.zero_mem Q)
      let R_Q := Localization.subalgebra F Q.primeCompl hQ_le_nzd
      have : IsLocalization.AtPrime R_Q Q := Localization.subalgebra.isLocalization_subalgebra F _ _
      have : IsDiscreteValuationRing R_Q :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O_F (P := Q) hQ_ne_bot R_Q
      have : IsFractionRing R_Q F := Localization.subalgebra.isFractionRing F _ _
      let : Algebra k R_Q := ((algebraMap O_F R_Q).comp ((algebraMap k[X] O_F).comp C)).toAlgebra
      let : Algebra R_Q E := {
        algebraMap := (algebraMap F E).comp (algebraMap R_Q F)
        commutes' := fun _ _ => mul_comm _ _
        smul_def' := fun r x => Algebra.smul_def (r : F) x
      }
      have : IsScalarTower R_Q F E := ⟨fun a b x => mul_smul (a : F) b x⟩
      have : IsScalarTower O_F R_Q F := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have : IsScalarTower O_F R_Q E := ⟨fun a b x => mul_smul (a : F) (b : F) x⟩
      have hX_not_Q : algebraMap k[X] O_F X ∉ Q := by
        intro hmem
        have hle : Ideal.span ({X} : Set k[X]) ≤ Q.under k[X] :=
          (Ideal.span_singleton_le_iff_mem (Q.under k[X])).mpr hmem
        have hQ_under_max := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap k[X] O_F)
          (Algebra.IsIntegral.isIntegral (R := k[X])) Q
        exact hQ_not_X ((atZero_maximal k).eq_of_le hQ_under_max.ne_top hle).symm
      have hu_unit_RQ : IsUnit (algebraMap O_F R_Q (algebraMap k[X] O_F X)) :=
        IsLocalization.map_units R_Q (⟨algebraMap k[X] O_F X, hX_not_Q⟩ : Q.primeCompl)
      let w_u : R_Qˣ := hu_unit_RQ.unit
      have hwu_val : algebraMap R_Q E (w_u : R_Q) = algebraMap F E u := by
        change algebraMap F E (algebraMap O_F F (algebraMap k[X] O_F X)) =
          algebraMap F E (algebraMap (RatFunc k) F RatFunc.X)
        rw [← IsScalarTower.algebraMap_apply k[X] O_F F, IsScalarTower.algebraMap_apply k[X] (RatFunc k) F,
          RatFunc.algebraMap_X]
      have ht_int_RQ : IsIntegral R_Q t := by
        refine ⟨X ^ m - C (w_u : R_Q), monic_X_pow_sub_C (w_u : R_Q) (n := m) (Nat.one_le_iff_ne_zero.mp hm), ?_⟩
        simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
        change t ^ m - algebraMap R_Q E (w_u : R_Q) = 0
        rw [hwu_val, ht_pow, sub_self]
      let tRQ : integralClosure R_Q E := ⟨t, ht_int_RQ⟩
      have htRQ_pow : tRQ ^ m = algebraMap R_Q (integralClosure R_Q E) (w_u : R_Q) := by
        apply Subtype.ext
        change t ^ m = algebraMap R_Q E (w_u : R_Q)
        rw [hwu_val, ht_pow]
      -- Localize `O_E` to `integralClosure R_Q E`
      have htf_RQ_E : Module.IsTorsionFree R_Q E :=
        ⟨fun a ha m₁ m₂ hm => mul_left_cancel₀
          (fun (h0 : algebraMap R_Q E a = 0) => ha.ne_zero (FaithfulSMul.algebraMap_injective R_Q F ((algebraMap F E).injective
            (by rw [← IsScalarTower.algebraMap_apply R_Q F E, h0, map_zero, map_zero]))))
          (by simpa only [Algebra.smul_def] using hm)⟩
      let O_EQ := integralClosure R_Q E
      let O_EQ_subring : Subring E :=
        { carrier := O_EQ
          mul_mem' := O_EQ.mul_mem'
          one_mem' := O_EQ.one_mem'
          add_mem' := O_EQ.add_mem'
          zero_mem' := O_EQ.zero_mem'
          neg_mem' := fun {x} hx => by
            have h1 : (-1 : R_Q) • x = -x := by
              change ((-1 : R_Q) : F) • x = -x
              have hneg : ((-1 : R_Q) : F) = -1 := rfl
              rw [hneg, neg_one_smul]
            rw [← h1]
            exact O_EQ.smul_mem hx (-1) }
      let : CommRing O_EQ := O_EQ_subring.toCommRing
      have : Module.IsTorsionFree R_Q O_EQ :=
        ⟨fun a ha m₁ m₂ hm => Subtype.ext (mul_left_cancel₀
          (fun (h0 : algebraMap R_Q E a = 0) => ha.ne_zero (FaithfulSMul.algebraMap_injective R_Q F ((algebraMap F E).injective
            (by rw [← IsScalarTower.algebraMap_apply R_Q F E, h0, map_zero, map_zero]))))
          (show algebraMap R_Q E a * (m₁ : E) = algebraMap R_Q E a * (m₂ : E) by
            simpa only [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap] using
              congrArg Subtype.val hm))⟩
      have : IsDedekindDomain O_EQ := integralClosure.isDedekindDomain R_Q F E
      have : Module.Finite R_Q O_EQ := IsIntegralClosure.finite R_Q F E O_EQ
      have : IsFractionRing O_EQ E := IsIntegralClosure.isFractionRing_of_finite_extension R_Q F E O_EQ
      have hOE_eq_icOF : ∀ x : E, x ∈ O_E ↔ IsIntegral O_F x := fun x =>
        ⟨fun hx => IsIntegral.tower_top (R := k[X]) (A := O_F) hx,
         fun hx => isIntegral_trans (R := k[X]) (A := O_F) x hx⟩
      let eqOE_icOF : O_E ≃+* integralClosure O_F E := {
        toFun := fun x => ⟨x.1, (hOE_eq_icOF x.1).mp x.2⟩
        invFun := fun x => ⟨x.1, (hOE_eq_icOF x.1).mpr x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
      }
      let mapOE_OEQ : O_E →+* O_EQ := {
        toFun := fun x => ⟨x.1, IsIntegral.tower_top (R := O_F) (A := R_Q) ((hOE_eq_icOF x.1).mp x.2)⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl
        map_zero' := Subtype.ext rfl
        map_add' := fun _ _ => Subtype.ext rfl
      }
      let : Algebra O_E O_EQ := mapOE_OEQ.toAlgebra
      have : IsScalarTower O_F O_E O_EQ := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have : IsScalarTower O_F R_Q O_EQ := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have hloc_E : IsLocalization (Algebra.algebraMapSubmonoid E Q.primeCompl) E := by
        refine ⟨⟨?_, ?_, ?_⟩⟩
        · rintro ⟨_, a, ha, rfl⟩
          have ha_ne : a ≠ 0 := fun h0 => ha (h0 ▸ Ideal.zero_mem Q)
          exact isUnit_iff_ne_zero.mpr (fun h0 =>
            ha_ne (FaithfulSMul.algebraMap_injective O_F F ((algebraMap F E).injective (h0.trans (map_zero _).symm))))
        · intro x; exact ⟨⟨x, 1⟩, by simp⟩
        · intro a b h; exact ⟨1, by simpa using h⟩
      have hloc_OEQ : IsLocalization (Algebra.algebraMapSubmonoid O_E Q.primeCompl) O_EQ := by
        let : Algebra (integralClosure O_F E) O_EQ :=
          ((algebraMap O_E O_EQ).comp eqOE_icOF.symm.toRingHom).toAlgebra
        have : IsScalarTower (integralClosure O_F E) O_EQ E := IsScalarTower.of_algebraMap_eq fun _ => rfl
        have : IsScalarTower O_F (integralClosure O_F E) O_EQ := IsScalarTower.of_algebraMap_eq fun _ => rfl
        have hloc' : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure O_F E) Q.primeCompl) O_EQ :=
          IsLocalization.integralClosure (R := O_F) (S := E) (Rf := R_Q) (Sf := E) Q.primeCompl
        refine ⟨⟨?_, ?_, ?_⟩⟩
        · rintro ⟨_, a, ha, rfl⟩
          exact IsLocalization.map_units O_EQ
            (⟨algebraMap O_F (integralClosure O_F E) a, a, ha, rfl⟩ :
              Algebra.algebraMapSubmonoid (integralClosure O_F E) Q.primeCompl)
        · intro y
          obtain ⟨⟨x, ⟨_, a, ha, rfl⟩⟩, hx⟩ :=
            IsLocalization.surj (Algebra.algebraMapSubmonoid (integralClosure O_F E) Q.primeCompl) y
          exact ⟨⟨eqOE_icOF.symm x, ⟨algebraMap O_F O_E a, a, ha, rfl⟩⟩, hx⟩
        · intro a b hab
          have hab' : algebraMap (integralClosure O_F E) O_EQ (eqOE_icOF a) =
              algebraMap (integralClosure O_F E) O_EQ (eqOE_icOF b) := hab
          obtain ⟨⟨_, c, hc, rfl⟩, h⟩ :=
            (IsLocalization.eq_iff_exists (Algebra.algebraMapSubmonoid (integralClosure O_F E) Q.primeCompl) O_EQ).mp hab'
          exact ⟨⟨algebraMap O_F O_E c, c, hc, rfl⟩, eqOE_icOF.injective h⟩
      let P_Q := P_E.map (algebraMap O_E O_EQ)
      have hPQ_max : P_Q.IsMaximal :=
        IsLocalization.isMaximal_of_isMaximal_disjoint
          (Algebra.algebraMapSubmonoid O_E Q.primeCompl) O_EQ P_E
          (Ideal.disjoint_primeCompl_of_liesOver P_E Q)
      have hPE_ram_OF : P_E.ramificationIdx O_F = 1 := by
        have hram_eq : P_Q.ramificationIdx R_Q = P_E.ramificationIdx O_F :=
          IsLocalization.AtPrime.ramificationIdx_map_eq_ramificationIdx (R := O_F) (S := O_E) Q R_Q O_EQ P_E
        rw [← hram_eq]
        exact ramificationIdx_eq_one_of_pow_eq_unit k F tRQ ht_gen hm w_u htRQ_pow P_Q
      have hPE_ram_poly : P_E.ramificationIdx k[X] = 1 := by
        rw [Ideal.ramificationIdx_tower (R := k[X]) (S := O_F) (T := O_E) (q := Q) (r := P_E),
          hQ_ram, hPE_ram_OF, one_mul]
      -- Transfer `P_E.ramificationIdx k[X] = 1` across `eqOE_OEt` to `P.ramificationIdx (BasePoly k m) = 1`,
      -- then use `BasePoly k m ⊆ k[X] ⊆ integralClosure k[X] (ViaRatFunc φ)`!
      let : Algebra (BasePoly k m) (integralClosure k[X] (ViaRatFunc φ)) :=
        ((algebraMap k[X] (integralClosure k[X] (ViaRatFunc φ))).comp (algebraMap (BasePoly k m) k[X])).toAlgebra
      have : IsScalarTower (BasePoly k m) k[X] (integralClosure k[X] (ViaRatFunc φ)) :=
        IsScalarTower.of_algebraMap_eq' rfl
      have hP_ram_base : P.ramificationIdx (BasePoly k m) = 1 := by
        -- `eqOE_OEt` intertwines `k[X] → O_E` and `BasePoly k m → integralClosure k[X] (ViaRatFunc φ)`
        have hcomm : ∀ q : k[X],
            eqOE_OEt (algebraMap k[X] O_E q) =
              algebraMap (BasePoly k m) (integralClosure k[X] (ViaRatFunc φ)) (PowBase.equivPoly q) := fun q =>
          Subtype.ext (halg_BasePoly_Et q).symm
        let p_E := P_E.under k[X]
        let p_b := P.under (BasePoly k m)
        have : P_E.LiesOver p_E := ⟨rfl⟩
        have : P.LiesOver p_b := ⟨rfl⟩
        have hp_map : p_E.map (PowBase.equivPoly (k := k) (m := m)).toRingHom = p_b := by
          ext r
          constructor
          · intro hr
            rw [Ideal.mem_map_iff_of_surjective (PowBase.equivPoly (k := k) (m := m)).toRingHom
              (PowBase.equivPoly (k := k) (m := m)).surjective] at hr
            obtain ⟨q, hq, rfl⟩ := hr
            show algebraMap (BasePoly k m) (integralClosure k[X] (ViaRatFunc φ)) (PowBase.equivPoly q) ∈ P
            rw [← hcomm q]
            exact hq
          · intro hr
            rw [Ideal.mem_map_iff_of_surjective (PowBase.equivPoly (k := k) (m := m)).toRingHom
              (PowBase.equivPoly (k := k) (m := m)).surjective]
            refine ⟨(PowBase.equivPoly (k := k) (m := m)).symm r, ?_, RingEquiv.apply_symm_apply _ r⟩
            show eqOE_OEt (algebraMap k[X] O_E ((PowBase.equivPoly (k := k) (m := m)).symm r)) ∈ P
            rw [hcomm, RingEquiv.apply_symm_apply]
            exact hr
        have hpE_ne : p_E.map (algebraMap k[X] O_E) ≠ ⊥ := by
          have hpE_max : p_E.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap k[X] O_E)
            (Algebra.IsIntegral.isIntegral (R := k[X])) P_E
          have hpE_ne_bot : p_E ≠ ⊥ := by
            intro hbot; rw [hbot] at hpE_max
            exact not_isMaximal_bot_of_irreducible irreducible_X hpE_max
          exact (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective k[X] O_E)).not.mpr hpE_ne_bot
        have hmap_eq : (p_E.map (algebraMap k[X] O_E)).map eqOE_OEt.toRingHom =
            p_b.map (algebraMap (BasePoly k m) (integralClosure k[X] (ViaRatFunc φ))) := by
          rw [← hp_map, Ideal.map_map, Ideal.map_map]
          congr 1; apply RingHom.ext; intro q; exact hcomm q
        have hpb_ne : p_b.map (algebraMap (BasePoly k m) (integralClosure k[X] (ViaRatFunc φ))) ≠ ⊥ := by
          rw [← hmap_eq]
          exact (Ideal.map_eq_bot_iff_of_injective eqOE_OEt.injective).not.mpr hpE_ne
        have hP_eq_map : P = P_E.map eqOE_OEt.toRingHom :=
          (Ideal.map_comap_of_surjective eqOE_OEt.toRingHom eqOE_OEt.surjective P).symm
        rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p_E P_E hpE_ne] at hPE_ram_poly
        rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p_b P hpb_ne, ← hmap_eq, hP_eq_map]
        have hdvd_iff : ∀ d : ℕ,
            (P_E.map eqOE_OEt.toRingHom) ^ d ∣ (p_E.map (algebraMap k[X] O_E)).map eqOE_OEt.toRingHom ↔
              P_E ^ d ∣ p_E.map (algebraMap k[X] O_E) := fun d => by
          constructor
          · rintro ⟨K, hK⟩
            refine ⟨K.comap eqOE_OEt.toRingHom, ?_⟩
            have hK' : K = (K.comap eqOE_OEt.toRingHom).map eqOE_OEt.toRingHom :=
              (Ideal.map_comap_of_surjective eqOE_OEt.toRingHom eqOE_OEt.surjective K).symm
            rw [hK', ← Ideal.map_pow, ← Ideal.map_mul] at hK
            have hcom := congrArg (Ideal.comap eqOE_OEt.toRingHom) hK
            rwa [Ideal.comap_map_of_bijective eqOE_OEt.toRingHom eqOE_OEt.bijective,
              Ideal.comap_map_of_bijective eqOE_OEt.toRingHom eqOE_OEt.bijective] at hcom
          · rintro ⟨J, hJ⟩
            refine ⟨J.map eqOE_OEt.toRingHom, ?_⟩
            rw [hJ, Ideal.map_mul, Ideal.map_pow]
        have h1 : P_E ^ 1 ∣ p_E.map (algebraMap k[X] O_E) := by
          rw [← hPE_ram_poly]; exact pow_multiplicity_dvd _ _
        have h2 : ¬ P_E ^ 2 ∣ p_E.map (algebraMap k[X] O_E) := by
          intro hpow2
          have hPE_ne_bot : P_E ≠ ⊥ := by
            intro hbot
            have : p_E = ⊥ := by
              rw [show p_E = P_E.under k[X] from rfl, Ideal.under_def, hbot]
              ext a; simp only [Ideal.mem_comap, Ideal.mem_bot]
              exact ⟨fun h => FaithfulSMul.algebraMap_injective k[X] O_E (h.trans (map_zero _).symm),
                fun h => by rw [h, map_zero]⟩
            exact hpE_ne (by rw [this, Ideal.map_bot])
          have hfin_mult : FiniteMultiplicity P_E (p_E.map (algebraMap k[X] O_E)) :=
            FiniteMultiplicity.of_prime_left
              (IsDedekindDomain.HeightOneSpectrum.prime ⟨P_E, hPE_max.isPrime, hPE_ne_bot⟩) hpE_ne
          have hle : 2 ≤ multiplicity P_E (p_E.map (algebraMap k[X] O_E)) :=
            hfin_mult.le_multiplicity_of_pow_dvd hpow2
          omega
        exact multiplicity_eq_of_dvd_of_not_dvd ((hdvd_iff 1).mpr h1) (mt (hdvd_iff 2).mp h2)
      have htower := Ideal.ramificationIdx_tower (R := BasePoly k m) (S := k[X])
        (T := integralClosure k[X] (ViaRatFunc φ)) (q := p) (r := P)
      rw [hP_ram_base] at htower
      exact Nat.eq_one_of_mul_eq_one_left htower.symm
  -- Unramifiedness of `InvTwist k (ViaRatFunc φ)` at `∞` (`AtZero k`) via `abhyankar_local`!
  have hinf : ∀ (P : Ideal (integralClosure (AtZero k) (InvTwist k (ViaRatFunc φ)))) [P.IsMaximal],
      P.ramificationIdx (AtZero k) = 1 := by
    intro P _
    let : Algebra (BaseRatFunc k m) (InvTwist k F) :=
      ((algebraMap (RatFunc k) (InvTwist k F)).comp (PowBase.equivRatFunc (k := k) (m := m)).symm.toRingHom).toAlgebra
    let : Algebra (BaseAtZero k m) (InvTwist k F) :=
      ((algebraMap (BaseRatFunc k m) (InvTwist k F)).comp (algebraMap (BaseAtZero k m) (BaseRatFunc k m))).toAlgebra
    have : IsScalarTower (BaseAtZero k m) (BaseRatFunc k m) (InvTwist k F) := IsScalarTower.of_algebraMap_eq' rfl
    let bFinf_base : Module.Basis (Fin (Module.finrank (RatFunc k) (InvTwist k F)))
        (BaseRatFunc k m) (InvTwist k F) := by
      let b0 := Module.finBasis (RatFunc k) (InvTwist k F)
      refine Module.Basis.mk (v := fun i => b0 i) ?_ ?_
      · rw [linearIndependent_iff']
        intro s c hsum i hi
        have hsum' : ∑ j ∈ s, ((PowBase.equivRatFunc (k := k) (m := m)).symm (c j)) • b0 j = 0 := by
          rw [← hsum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Algebra.smul_def, Algebra.smul_def]; rfl
        exact (PowBase.equivRatFunc (k := k) (m := m)).symm.injective
          ((linearIndependent_iff'.mp b0.linearIndependent s _ hsum' i hi).trans (map_zero _).symm)
      · intro y _
        have hy : y = ∑ i, (PowBase.equivRatFunc (k := k) (m := m) (b0.repr y i)) • b0 i := by
          conv_lhs => rw [← b0.sum_repr y]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Algebra.smul_def, Algebra.smul_def]; rfl
        rw [hy]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have : FiniteDimensional (BaseRatFunc k m) (InvTwist k F) := Module.Finite.of_basis bFinf_base
    have hfinrank_Finf : Module.finrank (BaseRatFunc k m) (InvTwist k F) = n := by
      rw [Module.finrank_eq_card_basis bFinf_base, Fintype.card_fin, InvTwist.finrank_eq]
    let : Algebra (InvTwist k F) (InvTwist k (ViaRatFunc φ)) :=
      ((InvTwist.equiv k).toRingHom.comp ((algebraMap F (ViaRatFunc φ)).comp (InvTwist.equiv k).symm.toRingHom)).toAlgebra
    have : FiniteDimensional (InvTwist k F) (InvTwist k (ViaRatFunc φ)) := by
      let b0 := Module.finBasis F E
      refine Module.Finite.of_basis (Module.Basis.mk
        (v := fun i => InvTwist.equiv k (ViaRatFunc.equiv φ (b0 i))) ?_ ?_)
      · rw [linearIndependent_iff']
        intro s c hsum i hi
        have h0 := congrArg (fun z => (ViaRatFunc.equiv φ).symm ((InvTwist.equiv k).symm z)) hsum
        simp only [map_sum, map_zero] at h0
        have hsum' : ∑ j ∈ s, ((InvTwist.equiv k).symm (c j)) • b0 j = 0 := by
          rw [← h0]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Algebra.smul_def, Algebra.smul_def]; rfl
        exact (InvTwist.equiv k).symm.injective
          ((linearIndependent_iff'.mp b0.linearIndependent s _ hsum' i hi).trans (map_zero _).symm)
      · intro y _
        let yE : E := (ViaRatFunc.equiv φ).symm ((InvTwist.equiv k).symm y)
        have hy : y = ∑ i, (InvTwist.equiv k (b0.repr yE i)) •
            InvTwist.equiv k (ViaRatFunc.equiv φ (b0 i)) := by
          apply (InvTwist.equiv k).symm.injective
          apply (ViaRatFunc.equiv φ).symm.injective
          rw [map_sum, map_sum]
          change yE = _
          conv_lhs => rw [← b0.sum_repr yE]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Algebra.smul_def, Algebra.smul_def]; rfl
        rw [hy]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let : Algebra (BaseRatFunc k m) (InvTwist k (ViaRatFunc φ)) :=
      ((algebraMap (InvTwist k F) (InvTwist k (ViaRatFunc φ))).comp (algebraMap (BaseRatFunc k m) (InvTwist k F))).toAlgebra
    have : IsScalarTower (BaseRatFunc k m) (InvTwist k F) (InvTwist k (ViaRatFunc φ)) := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower (BaseRatFunc k m) (RatFunc k) (InvTwist k (ViaRatFunc φ)) := IsScalarTower.of_algebraMap_eq fun r => by
      change InvTwist.equiv k (ViaRatFunc.equiv φ (algebraMap F E (algebraMap (RatFunc k) F (ratFuncInv k ((PowBase.equivRatFunc (k := k) (m := m)).symm r))))) =
        InvTwist.equiv k (ViaRatFunc.equiv φ (φ (ratFuncInv k (ratFuncPow k hm ((PowBase.equivRatFunc (k := k) (m := m)).symm r)))))
      rw [← IsScalarTower.algebraMap_apply (RatFunc k) F E, ratFuncPow_comm_inv, hφ_pow]
    let : Algebra (BaseAtZero k m) (InvTwist k (ViaRatFunc φ)) :=
      ((algebraMap (BaseRatFunc k m) (InvTwist k (ViaRatFunc φ))).comp (algebraMap (BaseAtZero k m) (BaseRatFunc k m))).toAlgebra
    have : IsScalarTower (BaseAtZero k m) (BaseRatFunc k m) (InvTwist k (ViaRatFunc φ)) := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower (BaseAtZero k m) (InvTwist k F) (InvTwist k (ViaRatFunc φ)) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower (BaseAtZero k m) (AtZero k) (InvTwist k (ViaRatFunc φ)) := IsScalarTower.of_algebraMap_eq fun a => by
      change InvTwist.equiv k (ViaRatFunc.equiv φ (algebraMap F E (algebraMap (RatFunc k) F (ratFuncInv k (((PowBase.equivAtZero (k := k) (m := m)).symm a : AtZero k) : RatFunc k))))) =
        InvTwist.equiv k (ViaRatFunc.equiv φ (φ (ratFuncInv k (ratFuncPow k hm (((PowBase.equivAtZero (k := k) (m := m)).symm a : AtZero k) : RatFunc k)))))
      rw [← IsScalarTower.algebraMap_apply (RatFunc k) F E, ratFuncPow_comm_inv, hφ_pow]
    have hπu : Irreducible (PowBase.equivAtZero (k := k) (m := m) (sZero k)) := sZero_irreducible k
    have hpow_s : algebraMap (BaseAtZero k m) (AtZero k)
        (PowBase.equivAtZero (k := k) (m := m) (sZero k)) = (sZero k) ^ m :=
      atZeroPow_sZero hm
    have hgen_inf : Algebra.adjoin (InvTwist k F) {algebraMap (AtZero k) (InvTwist k (ViaRatFunc φ)) (sZero k)} = ⊤ := by
      have hsEt_inf : algebraMap (AtZero k) (InvTwist k (ViaRatFunc φ)) (sZero k) =
          InvTwist.equiv k (ViaRatFunc.equiv φ t⁻¹) := by
        change InvTwist.equiv k (ViaRatFunc.equiv φ (φ (ratFuncInv k (algebraMap (AtZero k) (RatFunc k) (sZero k))))) = _
        have : algebraMap (AtZero k) (RatFunc k) (sZero k) = RatFunc.X := by
          simp only [sZero, ← IsScalarTower.algebraMap_apply k[X] (AtZero k) (RatFunc k), RatFunc.algebraMap_X]
        rw [this, ratFuncInv_X, map_inv₀, hφ_X]
      rw [hsEt_inf, eq_top_iff]
      -- Note `t = (t⁻¹)^(m - 1) * u`!
      have ht_ne : t ≠ 0 := fun h0 => by
        rw [h0, zero_pow (by omega)] at ht_pow
        exact hu_ne ((algebraMap F E).injective (ht_pow.symm.trans (map_zero _).symm))
      have ht_in : InvTwist.equiv k (ViaRatFunc.equiv φ t) ∈
          Algebra.adjoin (InvTwist k F) {InvTwist.equiv k (ViaRatFunc.equiv φ t⁻¹)} := by
        have ht_expr : InvTwist.equiv k (ViaRatFunc.equiv φ t) =
            (InvTwist.equiv k (ViaRatFunc.equiv φ t⁻¹)) ^ (m - 1) *
              algebraMap (InvTwist k F) (InvTwist k (ViaRatFunc φ)) (InvTwist.equiv k u) := by
          apply (InvTwist.equiv k).symm.injective
          apply (ViaRatFunc.equiv φ).symm.injective
          change t = (t⁻¹) ^ (m - 1) * algebraMap F E u
          rw [← ht_pow, inv_pow]
          have hm_eq : t ^ m = t ^ (m - 1) * t := by rw [← pow_succ, Nat.sub_add_cancel hm]
          rw [hm_eq, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ht_ne), one_mul]
        rw [ht_expr]
        exact Subalgebra.mul_mem _
          (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _)
          (Subalgebra.algebraMap_mem _ _)
      suffices ∀ yE : E, yE ∈ Algebra.adjoin F {t} →
          InvTwist.equiv k (ViaRatFunc.equiv φ yE) ∈
            Algebra.adjoin (InvTwist k F) {InvTwist.equiv k (ViaRatFunc.equiv φ t⁻¹)} by
        intro y _
        simpa using this ((ViaRatFunc.equiv φ).symm ((InvTwist.equiv k).symm y)) (by rw [ht_gen]; trivial)
      intro yE hy
      induction hy using Algebra.adjoin_induction with
      | mem x hx =>
          rw [Set.mem_singleton_iff] at hx; subst hx
          exact ht_in
      | algebraMap c =>
          exact Subalgebra.algebraMap_mem _ (InvTwist.equiv k c)
      | add _ _ _ _ ih1 ih2 => exact Subalgebra.add_mem _ ih1 ih2
      | mul _ _ _ _ ih1 ih2 => exact Subalgebra.mul_mem _ ih1 ih2
    have hdvd_m : ∀ e : ℕ, 1 ≤ e → e ≤ Module.finrank (BaseRatFunc k m) (InvTwist k F) → e ∣ m := fun e h1 h2 => by
      rw [hfinrank_Finf] at h2; exact hdvd_m_all e h1 h2
    exact abhyankar_local (k := k) (A_u := BaseAtZero k m) (K_u := BaseRatFunc k m)
      (A_t := AtZero k) (K_t := RatFunc k) (F := (InvTwist k F)) (E := (InvTwist k (ViaRatFunc φ)))
      hπu (sZero_irreducible k) hm hpow_s hgen_inf hdvd_m P
  -- Apply Hermite–Minkowski on `ℙ¹_k` to conclude `[(ViaRatFunc φ) : RatFunc k] = 1`, i.e., `φ` is bijective!
  have hEt_deg1 : Module.finrank (RatFunc k) (ViaRatFunc φ) = 1 :=
    hermite_minkowski_P1 (k := k) (E := (ViaRatFunc φ)) hfin hinf
  have hφ_surj : Function.Surjective φ := by
    let lin : RatFunc k →ₗ[RatFunc k] (ViaRatFunc φ) :=
      { toFun := fun r => ViaRatFunc.equiv φ (φ r)
        map_add' := fun _ _ => map_add φ _ _
        map_smul' := fun r x => by
          change φ (r * x) = φ r * φ x
          exact map_mul φ r x }
    have hlin_inj : Function.Injective lin := φ.injective
    have hcard : Module.finrank (RatFunc k) (RatFunc k) = Module.finrank (RatFunc k) (ViaRatFunc φ) := by
      rw [Module.finrank_self, hEt_deg1]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hcard).mp hlin_inj
  let φ_equiv : RatFunc k ≃ₐ[k] E := AlgEquiv.ofBijective φ ⟨φ.injective, hφ_surj⟩
  let ι : F →ₐ[k] RatFunc k := φ_equiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom k F E)
  refine ⟨ι, ?_⟩
  apply φ_equiv.injective
  change φ (ι u) = φ ((RatFunc.X (K := k)) ^ m)
  rw [show φ (ι u) = algebraMap F E u from φ_equiv.apply_symm_apply (algebraMap F E u),
    map_pow, hφ_X, ht_pow]

/-- **Abhyankar's Lemma + Hermite–Minkowski on `𝔾_m`:**
Let `k` be an algebraically closed field of characteristic 0 and `F / RatFunc k` a finite field
extension unramified at every maximal ideal of `k[X]` other than `(X)`.
Then there exist `m ≥ 1` and a `k`-algebra embedding `ι : F →ₐ[k] RatFunc k` sending
`algebraMap (RatFunc k) F RatFunc.X ↦ RatFunc.X ^ m`. -/
theorem abhyankar_gm_cover {k F : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field F] [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F]
    [Algebra k[X] F] [IsScalarTower k[X] (RatFunc k) F]
    (hunr : ∀ (P : Ideal (integralClosure k[X] F)) [P.IsMaximal],
      P.under k[X] ≠ Ideal.span {X} → P.ramificationIdx k[X] = 1) :
    ∃ (m : ℕ) (ι : F →ₐ[k] RatFunc k),
      1 ≤ m ∧ ι (algebraMap (RatFunc k) F RatFunc.X) = (RatFunc.X (K := k)) ^ m := by
  set n := Module.finrank (RatFunc k) F
  set m := n.factorial
  have hm : 1 ≤ m := Nat.factorial_pos n
  let u : F := algebraMap (RatFunc k) F RatFunc.X
  have hpoly_not_unit : ¬ IsUnit (X ^ m - C u : F[X]) := by
    intro hu1
    have hdeg := natDegree_eq_zero_of_isUnit hu1
    rw [natDegree_X_pow_sub_C] at hdeg
    omega
  have hpoly_ne : (X ^ m - C u : F[X]) ≠ 0 := (monic_X_pow_sub_C u (by omega)).ne_zero
  obtain ⟨fs, hfs_prime, hfs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors (X ^ m - C u : F[X]) hpoly_ne
  have hfs_ne : fs ≠ 0 := by
    intro h0
    rw [h0, Multiset.prod_zero] at hfs_assoc
    exact hpoly_not_unit (associated_one_iff_isUnit.mp hfs_assoc.symm)
  obtain ⟨g, hg_mem⟩ := Multiset.exists_mem_of_ne_zero hfs_ne
  have hg_irr : Irreducible g := (hfs_prime g hg_mem).irreducible
  have hg_dvd : g ∣ (X ^ m - C u : F[X]) := (Multiset.dvd_prod hg_mem).trans hfs_assoc.dvd
  have : Fact (Irreducible g) := ⟨hg_irr⟩
  let t : AdjoinRoot g := AdjoinRoot.root g
  have ht_pow : t ^ m = algebraMap F (AdjoinRoot g) u := by
    obtain ⟨q, hq⟩ := hg_dvd
    have h0 := congrArg (aeval t) hq
    simp only [map_sub, map_pow, aeval_X, aeval_C, map_mul] at h0
    have hgt : aeval t g = 0 := by
      change aeval (AdjoinRoot.root g) g = 0
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [hgt, zero_mul, sub_eq_zero] at h0
    exact h0
  have : IsScalarTower k (RatFunc k) (AdjoinRoot g) := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap F (AdjoinRoot g) (algebraMap k F c) =
      algebraMap F (AdjoinRoot g) (algebraMap (RatFunc k) F (algebraMap k (RatFunc k) c))
    rw [← IsScalarTower.algebraMap_apply k (RatFunc k) F]
  have : IsScalarTower k[X] (RatFunc k) (AdjoinRoot g) := IsScalarTower.of_algebraMap_eq fun p => by
    change algebraMap F (AdjoinRoot g) (algebraMap k[X] F p) =
      algebraMap F (AdjoinRoot g) (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p))
    rw [← IsScalarTower.algebraMap_apply k[X] (RatFunc k) F]
  have : FiniteDimensional F (AdjoinRoot g) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hg_irr.ne_zero).basis
  have ht_gen : Algebra.adjoin F {t} = ⊤ := by
    suffices ∀ p : F[X], aeval t p ∈ Algebra.adjoin F {t} by
      rw [eq_top_iff]; intro y _
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
      rw [← AdjoinRoot.aeval_eq]; exact this p
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h1 h2 => rw [map_add]; exact Subalgebra.add_mem _ h1 h2
    | monomial d c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
          (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton t)) d)
  obtain ⟨ι, hι⟩ := abhyankar_gm_cover_aux (k := k) (F := F) (E := AdjoinRoot g) hunr m hm
    (fun e h1 h2 => Nat.dvd_factorial h1 h2) t ht_pow ht_gen
  exact ⟨m, ι, hm, hι⟩

end GlobalGmCover

end TwoBand.A245046.K3Abhyankar
