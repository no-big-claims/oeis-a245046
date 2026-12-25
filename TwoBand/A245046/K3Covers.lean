import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# A245046 · Hermite–Minkowski on `ℙ¹_k` and Abhyankar's Lemma for Unramified `𝔾_m`-Covers

Purely algebraic core of Module 3 (`K3CurveExclusion`):
1. Dedekind domain / DVR discriminant & different-ideal criteria:
   - `differentIdeal_eq_top_of_unramified`: all `ramificationIdx = 1` over `k`-algebra `A` (`CharZero k`)
     implies `differentIdeal A B = ⊤`.
   - `isUnit_discr_of_differentIdeal_eq_top`: over a PID Dedekind domain `A`, `differentIdeal A B = ⊤`
     implies `IsUnit (Algebra.discr A e)` for every `A`-basis `e` of `B`.
   - `ramificationIdx_eq_one_of_pow_eq_unit`: a Kummer extension `x^n = w ∈ Aˣ` (`n ≥ 1`, `CharZero k`)
     over a DVR `A` is unramified at every maximal ideal.
2. `hermite_minkowski_P1`: over an algebraically closed field `k` of characteristic 0, every finite
   extension `E / RatFunc k` unramified at all primes of `k[X]` and at `∞` satisfies `[E : RatFunc k] = 1`.
-/

noncomputable section

namespace TwoBand.A245046.K3Covers

open Polynomial
open scoped Classical

/-! ### Section 1: Dedekind Domain & DVR Discriminant / Unramifiedness Criteria -/

section DedekindHelpers

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable (k : Type*) {A : Type*} (K : Type*) {L : Type*} [Field k] [CharZero k]
  [CommRing A] [IsDedekindDomain A] [Algebra k A]
  [Field K] [Algebra A K] [IsFractionRing A K]
  [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [FiniteDimensional K L]

omit [IsDedekindDomain A] in
include k in
/-- In characteristic zero, every residue field of a `k`-algebra is characteristic zero, hence
all residue field extensions are separable. -/
private lemma hasSeparableResidueFields_of_charZero
    {B : Type*} [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]
    (p : Ideal A) [p.IsMaximal] :
    Algebra.HasSeparableResidueFieldsAt A B p := by
  constructor
  intro Q hQ hQover
  let : Field (A ⧸ p) := Ideal.Quotient.field p
  let : Algebra k (A ⧸ p) := ((Ideal.Quotient.mk p).comp (algebraMap k A)).toAlgebra
  have : CharZero (A ⧸ p) := charZero_of_injective_algebraMap (algebraMap k (A ⧸ p)).injective
  have : CharZero p.ResidueField :=
    charZero_of_injective_algebraMap (algebraMap (A ⧸ p) p.ResidueField).injective
  infer_instance

include k K in
/-- If every maximal ideal `P` of `B = integralClosure A L` has `P.ramificationIdx A = 1`,
then `differentIdeal A B = ⊤`. -/
theorem differentIdeal_eq_top_of_unramified
    [IsDedekindDomain (integralClosure A L)] [Module.IsTorsionFree A (integralClosure A L)]
    (hunr : ∀ (P : Ideal (integralClosure A L)) [P.IsMaximal], P.ramificationIdx A = 1) :
    differentIdeal A (integralClosure A L) = ⊤ := by
  let : Algebra k K := ((algebraMap A K).comp (algebraMap k A)).toAlgebra
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.IsSeparable K L := inferInstance
  have : Module.Finite A (integralClosure A L) := IsIntegralClosure.finite A K L (integralClosure A L)
  have : IsFractionRing (integralClosure A L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K L (integralClosure A L)
  have : Algebra.IsSeparable (FractionRing A) (FractionRing (integralClosure A L)) := by
    let : Algebra k (FractionRing A) :=
      ((algebraMap A (FractionRing A)).comp (algebraMap k A)).toAlgebra
    have : CharZero (FractionRing A) :=
      charZero_of_injective_algebraMap (algebraMap k (FractionRing A)).injective
    infer_instance
  by_contra hne
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal (differentIdeal A (integralClosure A L)) hne
  have : P.IsPrime := hPmax.isPrime
  have : (P.under A).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
      (algebraMap A (integralClosure A L)) (Algebra.IsIntegral.isIntegral (R := A)) P
  have : Algebra.HasSeparableResidueFieldsAt A (integralClosure A L) (P.under A) :=
    hasSeparableResidueFields_of_charZero k (B := integralClosure A L) (P.under A)
  have hUnrP : Algebra.IsUnramifiedAt A P :=
    (Ideal.ramificationIdx_eq_one_iff (R := A) (q := P)).mp (hunr P)
  have hnotdvd : ¬ P ∣ differentIdeal A (integralClosure A L) :=
    (not_dvd_differentIdeal_iff (A := A) (B := integralClosure A L) (P := P)).mpr hUnrP
  exact hnotdvd (Ideal.dvd_iff_le.mpr hle)

include k K in
/-- Over a PID Dedekind domain `A`, `differentIdeal A (integralClosure A L) = ⊤` implies that
every `A`-basis of `integralClosure A L` has unit discriminant in `A`. -/
theorem isUnit_discr_of_differentIdeal_eq_top [IsPrincipalIdealRing A]
    [IsDedekindDomain (integralClosure A L)] [Module.IsTorsionFree A (integralClosure A L)]
    (hdiff : differentIdeal A (integralClosure A L) = ⊤)
    {n : ℕ} (e : Module.Basis (Fin n) A (integralClosure A L)) :
    IsUnit (Algebra.discr A e) := by
  let : Algebra k K := ((algebraMap A K).comp (algebraMap k A)).toAlgebra
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.IsSeparable K L := inferInstance
  have : Module.Finite A (integralClosure A L) := IsIntegralClosure.finite A K L (integralClosure A L)
  have : Module.Free A (integralClosure A L) := Module.Free.of_basis e
  have : IsFractionRing (integralClosure A L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K L (integralClosure A L)
  have : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure A L) (nonZeroDivisors A)) L :=
    IsIntegralClosure.isLocalization A K L (integralClosure A L)
  let eK : Module.Basis (Fin n) K L :=
    Module.Basis.localizationLocalization K (nonZeroDivisors A) L e
  have heK_apply : ∀ i, eK i = algebraMap (integralClosure A L) L (e i) := fun i =>
    Module.Basis.localizationLocalization_apply K (nonZeroDivisors A) L e i
  have hdual_eq : Submodule.traceDual A K (1 : Submodule (integralClosure A L) L) = 1 := by
    have h1 := coeIdeal_differentIdeal A K L (integralClosure A L)
    rw [hdiff, FractionalIdeal.coeIdeal_top] at h1
    have h2 : FractionalIdeal.dual A K (1 : FractionalIdeal (nonZeroDivisors (integralClosure A L)) L) = 1 := by
      have := congrArg Inv.inv h1
      simpa only [inv_one, inv_inv] using this.symm
    have h3 := congrArg (fun I : FractionalIdeal (nonZeroDivisors (integralClosure A L)) L =>
      (I : Submodule (integralClosure A L) L)) h2
    simpa only [FractionalIdeal.coe_dual_one, FractionalIdeal.coe_one] using h3
  have hspan_one : ((1 : Submodule (integralClosure A L) L).restrictScalars A) =
      Submodule.span A (Set.range eK) := by
    apply le_antisymm
    · intro x hx
      rw [Submodule.restrictScalars_mem, Submodule.mem_one] at hx
      obtain ⟨b, rfl⟩ := hx
      have hrep := e.sum_repr b
      have hx_eq : algebraMap (integralClosure A L) L b = ∑ i, (e.repr b i) • eK i := by
        conv_lhs => rw [← hrep]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, map_mul, heK_apply,
          ← IsScalarTower.algebraMap_apply A (integralClosure A L) L, ← Algebra.smul_def]
      rw [hx_eq]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change eK i ∈ Submodule.restrictScalars A (1 : Submodule (integralClosure A L) L)
      rw [Submodule.restrictScalars_mem, Submodule.mem_one, heK_apply]
      exact ⟨e i, rfl⟩
  have hdual_span : Submodule.span A (Set.range eK.traceDual) = Submodule.span A (Set.range eK) := by
    have h := Submodule.traceDual_span_of_basis A (1 : Submodule (integralClosure A L) L) eK hspan_one
    rw [hdual_eq, hspan_one] at h
    exact h.symm
  have hex_M : ∀ j : Fin n, ∃ c : Fin n → A, eK.traceDual j = ∑ i, c i • eK i := by
    intro j
    have hmem : eK.traceDual j ∈ Submodule.span A (Set.range eK) := by
      rw [← hdual_span]; exact Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hmem
    exact ⟨c, hc.symm⟩
  choose M hM using hex_M
  let T : Matrix (Fin n) (Fin n) A := Algebra.traceMatrix A e
  let Mmat : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => M j i
  have hTM : T * Mmat = 1 := by
    ext i k
    apply FaithfulSMul.algebraMap_injective A K
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.one_apply,
      apply_ite (algebraMap A K), map_one, map_zero]
    have hT_entry : ∀ j, algebraMap A K (T i j) = Algebra.trace K L (eK i * eK j) := by
      intro j
      change algebraMap A K (Algebra.trace A (integralClosure A L) (e i * e j)) =
        Algebra.trace K L (eK i * eK j)
      rw [← Algebra.trace_localization A (nonZeroDivisors A) (Rₘ := K) (Sₘ := L) (e i * e j)]
      rw [map_mul, heK_apply, heK_apply]
    calc ∑ j, algebraMap A K (T i j) * algebraMap A K (Mmat j k)
        = ∑ j, Algebra.trace K L (eK i * eK j) * algebraMap A K (M k j) := by
            refine Finset.sum_congr rfl fun j _ => by rw [hT_entry]; rfl
      _ = ∑ j, Algebra.trace K L (eK i * (M k j • eK j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_comm, ← smul_eq_mul, ← LinearMap.map_smul, ← mul_smul_comm, algebraMap_smul]
      _ = Algebra.trace K L (eK i * ∑ j, M k j • eK j) := by
            rw [← map_sum, Finset.mul_sum]
      _ = Algebra.trace K L (eK i * eK.traceDual k) := by rw [← hM k]
      _ = if i = k then 1 else 0 := eK.trace_mul_traceDual i k
  have hdet : Algebra.discr A e * Mmat.det = 1 := by
    rw [Algebra.discr_def]
    change T.det * Mmat.det = 1
    rw [← Matrix.det_mul, hTM, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨Mmat.det, hdet⟩

include k in
/-- **Kummer Unramifiedness Lemma:**
Let `A` be a DVR containing a characteristic-zero field `k`, `K = Frac(A)`, `L / K` finite
generated by `x ∈ B := integralClosure A L` satisfying `x ^ n = w` for a unit `w ∈ Aˣ` and `1 ≤ n`.
Then every maximal ideal `P` of `B` has `P.ramificationIdx A = 1`. -/
theorem ramificationIdx_eq_one_of_pow_eq_unit [IsDiscreteValuationRing A]
    (x : integralClosure A L) (hxgen : Algebra.adjoin K {algebraMap (integralClosure A L) L x} = ⊤)
    {n : ℕ} (hn : 1 ≤ n) (w : Aˣ) (hxpow : x ^ n = algebraMap A (integralClosure A L) (w : A))
    (P : Ideal (integralClosure A L)) [P.IsMaximal] :
    P.ramificationIdx A = 1 := by
  let : Algebra k K := ((algebraMap A K).comp (algebraMap k A)).toAlgebra
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.IsSeparable K L := inferInstance
  have : Module.IsTorsionFree A (integralClosure A L) := Module.IsTorsionFree.of_smul_eq_zero (fun r y h => by
    have hL := congrArg (algebraMap (integralClosure A L) L) h
    rw [map_zero, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply A (integralClosure A L) L, mul_eq_zero] at hL
    rcases hL with h1 | h2
    · left
      rw [IsScalarTower.algebraMap_apply A K L] at h1
      exact FaithfulSMul.algebraMap_injective A K
        ((algebraMap K L).injective (by rw [h1, map_zero, map_zero]))
    · right
      exact FaithfulSMul.algebraMap_injective (integralClosure A L) L
        (by rw [h2, map_zero]))
  have : IsDedekindDomain (integralClosure A L) := integralClosure.isDedekindDomain A K L
  have : Module.Finite A (integralClosure A L) := IsIntegralClosure.finite A K L (integralClosure A L)
  have : IsFractionRing (integralClosure A L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K L (integralClosure A L)
  have : Algebra.IsSeparable (FractionRing A) (FractionRing (integralClosure A L)) := by
    let : Algebra k (FractionRing A) :=
      ((algebraMap A (FractionRing A)).comp (algebraMap k A)).toAlgebra
    have : CharZero (FractionRing A) :=
      charZero_of_injective_algebraMap (algebraMap k (FractionRing A)).injective
    infer_instance
  have hx_int : IsIntegral A x := Algebra.IsIntegral.isIntegral x
  have hroot : aeval x (X ^ n - C (w : A)) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C, hxpow, sub_self]
  obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hx_int hroot
  have hderiv := congrArg (fun p : A[X] => aeval x (derivative p)) hq
  simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, derivative_mul,
    map_add, map_mul, map_pow, map_natCast, aeval_X, minpoly.aeval, zero_mul, add_zero] at hderiv
  have hn_unit : IsUnit ((n : integralClosure A L)) := by
    have hn_k : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : IsUnit (algebraMap k A (n : k)) := (isUnit_iff_ne_zero.mpr hn_k).map (algebraMap k A)
    have h2 : (n : integralClosure A L) = algebraMap A (integralClosure A L) (algebraMap k A (n : k)) := by
      simp
    rw [h2]
    exact h1.map (algebraMap A (integralClosure A L))
  have hx_unit : IsUnit x := by
    have hxn : IsUnit (x ^ n) := by rw [hxpow]; exact w.isUnit.map (algebraMap A (integralClosure A L))
    exact (isUnit_pow_iff (by omega : n ≠ 0)).mp hxn
  have hprod_unit : IsUnit ((n : integralClosure A L) * x ^ (n - 1)) :=
    hn_unit.mul (hx_unit.pow (n - 1))
  have hd_unit : IsUnit (aeval x (derivative (minpoly A x))) := by
    rw [hderiv] at hprod_unit
    exact isUnit_of_mul_isUnit_left hprod_unit
  have hmem_diff : aeval x (derivative (minpoly A x)) ∈ differentIdeal A (integralClosure A L) :=
    aeval_derivative_mem_differentIdeal A K L x hxgen
  have hdiff_top : differentIdeal A (integralClosure A L) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ hmem_diff hd_unit
  have hnotdvd : ¬ P ∣ differentIdeal A (integralClosure A L) := by
    rw [hdiff_top, Ideal.dvd_iff_le]
    intro hle
    exact ‹P.IsMaximal›.ne_top (top_unique hle)
  have hUnr : Algebra.IsUnramifiedAt A P :=
    (not_dvd_differentIdeal_iff (A := A) (B := integralClosure A L) (P := P)).mp hnotdvd
  exact Ideal.ramificationIdx_eq_one P A

end DedekindHelpers

/-! ### Section 2: `RatFunc` Inversion, `AtZero`, and Hermite–Minkowski for `ℙ¹_k` -/

section RatFuncInversion

variable (k : Type*) [Field k]

instance atZero_prime : (Ideal.span ({X} : Set k[X])).IsPrime :=
  (Ideal.span_singleton_prime X_ne_zero).mpr prime_X

instance atZero_maximal : (Ideal.span ({X} : Set k[X])).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible irreducible_X

private lemma atZero_primeCompl_le_nzd :
    (Ideal.span ({X} : Set k[X])).primeCompl ≤ nonZeroDivisors k[X] :=
  fun _ hx => mem_nonZeroDivisors_of_ne_zero fun h0 => hx (h0 ▸ Ideal.zero_mem _)

/-- The DVR `k[X]_{(X)}` as a subalgebra of `RatFunc k`. -/
abbrev AtZero (k : Type*) [Field k] :=
  Localization.subalgebra (RatFunc k) (Ideal.span ({X} : Set k[X])).primeCompl
    (atZero_primeCompl_le_nzd k)

instance atZero_isLocalizationAtPrime :
    IsLocalization.AtPrime (AtZero k) (Ideal.span ({X} : Set k[X])) :=
  Localization.subalgebra.isLocalization_subalgebra (RatFunc k) _ _

instance atZero_dvr : IsDiscreteValuationRing (AtZero k) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain k[X]
    (P := Ideal.span ({X} : Set k[X]))
    (mt Ideal.span_singleton_eq_bot.mp X_ne_zero) (AtZero k)

instance atZero_isFractionRing : IsFractionRing (AtZero k) (RatFunc k) :=
  Localization.subalgebra.isFractionRing (RatFunc k) _ _

instance atZero_algebra_k : Algebra k (AtZero k) :=
  ((algebraMap k[X] (AtZero k)).comp C).toAlgebra

instance atZero_isScalarTower_k : IsScalarTower k k[X] (AtZero k) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance atZero_isScalarTower_k_ratFunc : IsScalarTower k (AtZero k) (RatFunc k) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k (RatFunc k) c = algebraMap (AtZero k) (RatFunc k) (algebraMap k[X] (AtZero k) (C c))
    rw [← IsScalarTower.algebraMap_apply k[X] (AtZero k) (RatFunc k), RatFunc.algebraMap_C]
    rfl

/-- Explicit reversal polynomial `∑_{i ≤ d} (p.coeff i) X^(d - i)` satisfying
`X^d * aeval X⁻¹ p = algebraMap q` and `q.coeff 0 = p.leadingCoeff`. -/
private lemma aeval_X_inv_mul_X_pow (p : k[X]) :
    ∃ q : k[X], q.coeff 0 = p.leadingCoeff ∧
      (RatFunc.X (K := k)) ^ p.natDegree * aeval (RatFunc.X (K := k))⁻¹ p =
        algebraMap k[X] (RatFunc k) q := by
  set d := p.natDegree
  let q : k[X] := ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * X ^ (d - i)
  refine ⟨q, ?_, ?_⟩
  · simp only [q, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single d]
    · simp only [Nat.sub_self, ↓reduceIte, mul_one]; rfl
    · intro i hi hid
      have hne : (0 : ℕ) ≠ d - i := by
        have : i < d + 1 := Finset.mem_range.mp hi
        omega
      simp [hne]
    · intro hd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd
  · rw [aeval_eq_sum_range, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hX : (RatFunc.X (K := k)) ≠ 0 := RatFunc.X_ne_zero
    rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, Algebra.smul_def,
      ← mul_left_comm, inv_pow, ← div_eq_mul_inv,
      show (RatFunc.X (K := k)) ^ d / (RatFunc.X (K := k)) ^ i = (RatFunc.X (K := k)) ^ (d - i) by
        rw [div_eq_iff (pow_ne_zero i hX), ← pow_add, Nat.sub_add_cancel hid]]
    rfl

/-- The `k`-algebra involution of `RatFunc k` sending `X ↦ X⁻¹`. -/
def ratFuncInvHom : RatFunc k →ₐ[k] RatFunc k := by
  have hinj : Function.Injective (aeval (RatFunc.X (K := k))⁻¹ : k[X] →ₐ[k] RatFunc k) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    obtain ⟨q, hq0, hq⟩ := aeval_X_inv_mul_X_pow k p
    rw [hp, mul_zero] at hq
    have hq_zero : q = 0 :=
      (FaithfulSMul.algebraMap_injective k[X] (RatFunc k)) (by rw [← hq, map_zero])
    rw [hq_zero, coeff_zero] at hq0
    exact leadingCoeff_eq_zero.mp hq0.symm
  exact IsFractionRing.liftAlgHom (K := RatFunc k) (g := aeval (RatFunc.X (K := k))⁻¹) hinj

@[simp]
lemma ratFuncInvHom_algebraMap (p : k[X]) :
    ratFuncInvHom k (algebraMap k[X] (RatFunc k) p) = aeval (RatFunc.X (K := k))⁻¹ p := by
  dsimp only [ratFuncInvHom]
  exact IsLocalization.lift_eq (M := nonZeroDivisors k[X]) _ p

@[simp]
lemma ratFuncInvHom_X : ratFuncInvHom k RatFunc.X = (RatFunc.X (K := k))⁻¹ := by
  conv_lhs => rw [← RatFunc.algebraMap_X]
  rw [ratFuncInvHom_algebraMap, aeval_X]

lemma ratFuncInvHom_comp_self :
    (ratFuncInvHom k).comp (ratFuncInvHom k) = AlgHom.id k (RatFunc k) := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (nonZeroDivisors k[X])
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.coe_comp, AlgHom.coe_toRingHom, Function.comp_apply, AlgHom.id_toRingHom,
      RingHom.id_apply, RatFunc.algebraMap_C]
    change ratFuncInvHom k (ratFuncInvHom k (algebraMap k (RatFunc k) c)) = algebraMap k (RatFunc k) c
    rw [AlgHom.commutes, AlgHom.commutes]
  · change ratFuncInvHom k (ratFuncInvHom k (algebraMap k[X] (RatFunc k) X)) =
      algebraMap k[X] (RatFunc k) X
    rw [RatFunc.algebraMap_X, ratFuncInvHom_X, map_inv₀, ratFuncInvHom_X, inv_inv]

/-- The `k`-algebra equivalence `RatFunc k ≃ₐ[k] RatFunc k` sending `X ↦ X⁻¹`. -/
def ratFuncInv : RatFunc k ≃ₐ[k] RatFunc k :=
  AlgEquiv.ofAlgHom (ratFuncInvHom k) (ratFuncInvHom k)
    (ratFuncInvHom_comp_self k) (ratFuncInvHom_comp_self k)

@[simp]
lemma ratFuncInv_X : ratFuncInv k RatFunc.X = (RatFunc.X (K := k))⁻¹ := ratFuncInvHom_X k

@[simp]
lemma ratFuncInv_self (r : RatFunc k) : ratFuncInv k (ratFuncInv k r) = r :=
  AlgHom.congr_fun (ratFuncInvHom_comp_self k) r

lemma ratFuncInv_algebraMap_mul_X_pow (p : k[X]) :
    ∃ q : k[X], q.coeff 0 = p.leadingCoeff ∧
      (RatFunc.X (K := k)) ^ p.natDegree * ratFuncInv k (algebraMap k[X] (RatFunc k) p) =
        algebraMap k[X] (RatFunc k) q := by
  change ∃ q : k[X], q.coeff 0 = p.leadingCoeff ∧
    (RatFunc.X (K := k)) ^ p.natDegree * ratFuncInvHom k (algebraMap k[X] (RatFunc k) p) =
      algebraMap k[X] (RatFunc k) q
  rw [ratFuncInvHom_algebraMap]
  exact aeval_X_inv_mul_X_pow k p

/-- Uniformizer `s = X` of `AtZero k`. -/
def sZero : AtZero k := algebraMap k[X] (AtZero k) X

lemma sZero_not_isUnit : ¬ IsUnit (sZero k) := by
  intro hu
  have hmem : sZero k ∈ IsLocalRing.maximalIdeal (AtZero k) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (p := Ideal.span ({X} : Set k[X]))]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self X)
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)

lemma sZero_irreducible : Irreducible (sZero k) := by
  have hspan : IsLocalRing.maximalIdeal (AtZero k) = Ideal.span {sZero k} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (p := Ideal.span ({X} : Set k[X])),
      Ideal.map_span, Set.image_singleton]
    rfl
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer (sZero k)).mpr hspan

/-- Every element of `k[X]` whose image under `ratFuncInv` lies in `AtZero k` is constant. -/
lemma natDegree_eq_zero_of_ratFuncInv_mem_atZero {p : k[X]} (hp : p ≠ 0)
    (hmem : ratFuncInv k (algebraMap k[X] (RatFunc k) p) ∈
      Set.range (algebraMap (AtZero k) (RatFunc k))) :
    p.natDegree = 0 := by
  obtain ⟨a, ha⟩ := hmem
  obtain ⟨q, hq0, hq⟩ := ratFuncInv_algebraMap_mul_X_pow k p
  have hq_unit : IsUnit (algebraMap k[X] (AtZero k) q) := by
    refine IsLocalization.map_units (M := (Ideal.span ({X} : Set k[X])).primeCompl) (AtZero k) ⟨q, ?_⟩
    show q ∉ Ideal.span ({X} : Set k[X])
    rw [Ideal.mem_span_singleton, X_dvd_iff, hq0]
    exact leadingCoeff_ne_zero.mpr hp
  have heq : (sZero k) ^ p.natDegree * a = algebraMap k[X] (AtZero k) q := by
    apply FaithfulSMul.algebraMap_injective (AtZero k) (RatFunc k)
    rw [map_mul, map_pow, ha]
    simp only [sZero, ← IsScalarTower.algebraMap_apply k[X] (AtZero k) (RatFunc k),
      RatFunc.algebraMap_X]
    exact hq
  by_contra hdeg
  have hpos : 0 < p.natDegree := Nat.pos_of_ne_zero hdeg
  have hs_unit : IsUnit ((sZero k) ^ p.natDegree) := by
    rw [← heq] at hq_unit
    exact isUnit_of_mul_isUnit_left hq_unit
  exact sZero_not_isUnit k ((isUnit_pow_iff hpos.ne').mp hs_unit)

/-- Type synonym twisting a `RatFunc k`-algebra by `ratFuncInv k` (moving `∞` to `0`). -/
def InvTwist (_k : Type*) (E : Type*) := E

namespace InvTwist

instance instCommRing {k E : Type*} [CommRing E] : CommRing (InvTwist k E) := ‹CommRing E›
instance instField {k E : Type*} [Field E] : Field (InvTwist k E) := ‹Field E›
instance instIsDomain {k E : Type*} [Field E] : IsDomain (InvTwist k E) := inferInstance

/-- Identity ring equivalence `E ≃+* InvTwist k E`. -/
def equiv (k : Type*) {E : Type*} [CommRing E] : E ≃+* InvTwist k E := RingEquiv.refl E

instance instAlgebraRatFunc {k E : Type*} [Field k] [Field E] [Algebra (RatFunc k) E] :
    Algebra (RatFunc k) (InvTwist k E) :=
  ((algebraMap (RatFunc k) E).comp (ratFuncInv k).toRingHom).toAlgebra

instance instAlgebraAtZero {k E : Type*} [Field k] [Field E] [Algebra (RatFunc k) E] :
    Algebra (AtZero k) (InvTwist k E) where
  algebraMap := (algebraMap (RatFunc k) (InvTwist k E)).comp (algebraMap (AtZero k) (RatFunc k))
  commutes' _ _ := mul_comm _ _
  smul_def' r x := Algebra.smul_def (r : RatFunc k) x

instance instIsScalarTowerAtZero {k E : Type*} [Field k] [Field E] [Algebra (RatFunc k) E] :
    IsScalarTower (AtZero k) (RatFunc k) (InvTwist k E) :=
  ⟨fun a b x => mul_smul (a : RatFunc k) b x⟩

/-- Transport a `RatFunc k`-basis of `E` across the semilinear twist `equiv k : E ≃+* InvTwist k E`. -/
def mapBasis {k E ι : Type*} [Field k] [Field E] [Algebra (RatFunc k) E]
    (b : Module.Basis ι (RatFunc k) E) : Module.Basis ι (RatFunc k) (InvTwist k E) := by
  have hsmul : ∀ (r : RatFunc k) (x : E),
      (equiv k).symm (r • equiv k x) = (ratFuncInv k r) • x := fun r x => by
    rw [Algebra.smul_def, Algebra.smul_def]
    rfl
  refine Module.Basis.mk (v := fun i => equiv k (b i)) ?_ ?_
  · rw [linearIndependent_iff']
    intro s g hsum i hi
    have h0 := congrArg (equiv k).symm hsum
    rw [map_sum, map_zero] at h0
    have hsum' : ∑ j ∈ s, (ratFuncInv k (g j)) • b j = 0 := by
      rw [← h0]; exact Finset.sum_congr rfl fun j _ => (hsmul (g j) (b j)).symm
    have hgi : ratFuncInv k (g i) = 0 := linearIndependent_iff'.mp b.linearIndependent s _ hsum' i hi
    exact (ratFuncInv k).injective (hgi.trans (map_zero _).symm)
  · intro y _
    have hy : (equiv k).symm y ∈ Submodule.span (RatFunc k) (Set.range b) := by
      rw [b.span_eq]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy
    obtain ⟨c, hc⟩ := hy
    rw [Finsupp.mem_span_range_iff_exists_finsupp]
    refine ⟨c.mapRange (ratFuncInv k) (map_zero _), ?_⟩
    apply (equiv k).symm.injective
    rw [← hc, Finsupp.sum, Finsupp.sum, map_sum]
    have hsupp : (c.mapRange (ratFuncInv k) (map_zero _)).support = c.support := by
      ext i
      simp only [Finsupp.mem_support_iff, Finsupp.mapRange_apply, ne_eq]
      exact ⟨fun h h0 => h (by rw [h0, map_zero]),
        fun h h0 => h ((ratFuncInv k).injective (h0.trans (map_zero _).symm))⟩
    rw [hsupp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.mapRange_apply, hsmul, ratFuncInv_self]

lemma mapBasis_apply {k E ι : Type*} [Field k] [Field E] [Algebra (RatFunc k) E]
    (b : Module.Basis ι (RatFunc k) E) (i : ι) :
    mapBasis b i = equiv k (b i) := by
  simp [mapBasis]

lemma mapBasis_repr {k E ι : Type*} [Field k] [Field E] [Algebra (RatFunc k) E]
    (b : Module.Basis ι (RatFunc k) E) (x : E) (i : ι) :
    (mapBasis b).repr (equiv k x) i = ratFuncInv k (b.repr x i) := by
  have h1 : (equiv k x : InvTwist k E) = ∑ j ∈ (b.repr x).support, (ratFuncInv k (b.repr x j)) • mapBasis b j := by
    apply (equiv k).symm.injective
    rw [RingEquiv.symm_apply_apply, map_sum]
    conv_lhs => rw [← b.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mapBasis_apply, Algebra.smul_def, Algebra.smul_def]
    change algebraMap (RatFunc k) E (b.repr x j) * b j =
      algebraMap (RatFunc k) E (ratFuncInv k (ratFuncInv k (b.repr x j))) * b j
    rw [ratFuncInv_self]
  conv_lhs => rw [h1]
  rw [map_sum, Finsupp.finsetSum_apply]
  by_cases hi : i ∈ (b.repr x).support
  · rw [Finset.sum_eq_single i]
    · simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro j _ hji
      simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hji)]
    · intro hi'; exact absurd hi hi'
  · rw [Finset.sum_eq_zero]
    · have h0 : b.repr x i = 0 := Finsupp.notMem_support_iff.mp hi
      rw [h0, map_zero]
    · intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne hji.symm]

instance instFiniteDimensional {k E : Type*} [Field k] [Field E] [Algebra (RatFunc k) E]
    [FiniteDimensional (RatFunc k) E] :
    FiniteDimensional (RatFunc k) (InvTwist k E) :=
  Module.Finite.of_basis (mapBasis (Module.finBasis (RatFunc k) E))

lemma finrank_eq {k E : Type*} [Field k] [Field E] [Algebra (RatFunc k) E]
    [FiniteDimensional (RatFunc k) E] :
    Module.finrank (RatFunc k) (InvTwist k E) = Module.finrank (RatFunc k) E := by
  rw [Module.finrank_eq_card_basis (mapBasis (Module.finBasis (RatFunc k) E)), Fintype.card_fin]

lemma minpoly_equiv {k E : Type*} [Field k] [Field E] [Algebra (RatFunc k) E]
    [FiniteDimensional (RatFunc k) E] (y : E) :
    minpoly (RatFunc k) (equiv k y) = (minpoly (RatFunc k) y).map (ratFuncInv k).toRingHom := by
  have hint : IsIntegral (RatFunc k) y := Algebra.IsIntegral.isIntegral y
  have hroot : aeval (equiv k y) ((minpoly (RatFunc k) y).map (ratFuncInv k).toRingHom) = 0 := by
    rw [aeval_def, eval₂_map]
    have hcomp : (algebraMap (RatFunc k) (InvTwist k E)).comp (ratFuncInv k).toRingHom =
        (equiv k).toRingHom.comp (algebraMap (RatFunc k) E) := by
      ext r
      change algebraMap (RatFunc k) E (ratFuncInv k (ratFuncInv k r)) = algebraMap (RatFunc k) E r
      rw [ratFuncInv_self]
    rw [hcomp]
    have hev := (hom_eval₂ (minpoly (RatFunc k) y) (algebraMap (RatFunc k) E)
      (equiv k).toRingHom y).symm
    change eval₂ ((equiv k).toRingHom.comp (algebraMap (RatFunc k) E)) ((equiv k).toRingHom y)
      (minpoly (RatFunc k) y) = 0
    rw [hev]
    change equiv k (aeval y (minpoly (RatFunc k) y)) = 0
    rw [minpoly.aeval, map_zero]
  have hirr : Irreducible ((minpoly (RatFunc k) y).map (ratFuncInv k).toRingHom) :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv (ratFuncInv k).toRingEquiv).toMulEquiv).mpr
      (minpoly.irreducible hint)
  have hmon : ((minpoly (RatFunc k) y).map (ratFuncInv k).toRingHom).Monic :=
    (minpoly.monic hint).map _
  exact (minpoly.eq_of_irreducible_of_monic hirr hroot hmon).symm

end InvTwist

set_option maxHeartbeats 1200000 in
/-- **Hermite–Minkowski Theorem on `ℙ¹_k`:**
Over an algebraically closed field `k` of characteristic 0, every finite field extension
`E / RatFunc k` that is unramified at every maximal ideal of `k[X]` and at `∞` (`InvTwist k E`
over `AtZero k`) is trivial (`Module.finrank (RatFunc k) E = 1`). -/
theorem hermite_minkowski_P1 {k E : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field E] [Algebra (RatFunc k) E] [FiniteDimensional (RatFunc k) E]
    [Algebra k[X] E] [IsScalarTower k[X] (RatFunc k) E]
    (hfin : ∀ (P : Ideal (integralClosure k[X] E)) [P.IsMaximal], P.ramificationIdx k[X] = 1)
    (hinf : ∀ (P : Ideal (integralClosure (AtZero k) (InvTwist k E))) [P.IsMaximal],
      P.ramificationIdx (AtZero k) = 1) :
    Module.finrank (RatFunc k) E = 1 := by
  have : CharZero (RatFunc k) :=
    charZero_of_injective_algebraMap (algebraMap k (RatFunc k)).injective
  have : Algebra.IsSeparable (RatFunc k) E := inferInstance
  have : Algebra.IsSeparable (RatFunc k) (InvTwist k E) := inferInstance
  set B := integralClosure k[X] E
  set Binf := integralClosure (AtZero k) (InvTwist k E)
  set N := Module.finrank (RatFunc k) E
  have hN_pos : 1 ≤ N := Module.finrank_pos (R := RatFunc k) (M := E)
  have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  have : Module.IsTorsionFree k[X] E := Module.IsTorsionFree.of_smul_eq_zero (fun r x h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h1 | h2
    · left
      rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) E] at h1
      exact FaithfulSMul.algebraMap_injective k[X] (RatFunc k)
        ((algebraMap (RatFunc k) E).injective (by rw [h1, map_zero, map_zero]))
    · exact Or.inr h2)
  have : Module.IsTorsionFree k[X] B := IsIntegralClosure.isTorsionFree k[X] E
  have : Module.IsTorsionFree (AtZero k) (InvTwist k E) :=
    Module.IsTorsionFree.of_smul_eq_zero (fun r x h => by
      rw [Algebra.smul_def, mul_eq_zero] at h
      rcases h with h1 | h2
      · left
        rw [IsScalarTower.algebraMap_apply (AtZero k) (RatFunc k) (InvTwist k E)] at h1
        exact FaithfulSMul.algebraMap_injective (AtZero k) (RatFunc k)
          ((algebraMap (RatFunc k) (InvTwist k E)).injective (by rw [h1, map_zero, map_zero]))
      · exact Or.inr h2)
  have : Module.IsTorsionFree (AtZero k) Binf := IsIntegralClosure.isTorsionFree (AtZero k) (InvTwist k E)
  have : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] (RatFunc k) E
  have : Module.Finite k[X] B := IsIntegralClosure.finite k[X] (RatFunc k) E B
  have : Module.Free k[X] B := IsIntegralClosure.module_free k[X] (RatFunc k) E B
  have : IsFractionRing B E := IsIntegralClosure.isFractionRing_of_finite_extension k[X] (RatFunc k) E B
  have : IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors k[X])) E :=
    IsIntegralClosure.isLocalization k[X] (RatFunc k) E B
  have : IsDedekindDomain Binf := integralClosure.isDedekindDomain (AtZero k) (RatFunc k) (InvTwist k E)
  have : Module.Finite (AtZero k) Binf := IsIntegralClosure.finite (AtZero k) (RatFunc k) (InvTwist k E) Binf
  have : Module.Free (AtZero k) Binf := IsIntegralClosure.module_free (AtZero k) (RatFunc k) (InvTwist k E) Binf
  have : IsFractionRing Binf (InvTwist k E) := IsIntegralClosure.isFractionRing_of_finite_extension (AtZero k) (RatFunc k) (InvTwist k E) Binf
  have : IsLocalization (Algebra.algebraMapSubmonoid Binf (nonZeroDivisors (AtZero k))) (InvTwist k E) :=
    IsIntegralClosure.isLocalization (AtZero k) (RatFunc k) (InvTwist k E) Binf
  have hrankB : Module.finrank k[X] B = N := IsIntegralClosure.rank k[X] (RatFunc k) E B
  have hrankBinf : Module.finrank (AtZero k) Binf = N := by
    rw [IsIntegralClosure.rank (AtZero k) (RatFunc k) (InvTwist k E) Binf, InvTwist.finrank_eq]
  -- Unramifiedness gives `differentIdeal = ⊤` at finite places and at `∞`
  have hdiff_fin : differentIdeal k[X] B = ⊤ := differentIdeal_eq_top_of_unramified k (RatFunc k) hfin
  have hdiff_inf : differentIdeal (AtZero k) Binf = ⊤ := differentIdeal_eq_top_of_unramified k (RatFunc k) hinf
  -- Uniformizer `s = X⁻¹` in `E`
  let xE : E := algebraMap (RatFunc k) E RatFunc.X
  have hxE_ne : xE ≠ 0 := by
    intro h0
    change algebraMap (RatFunc k) E RatFunc.X = 0 at h0
    exact RatFunc.X_ne_zero ((algebraMap (RatFunc k) E).injective (h0.trans (map_zero _).symm))
  let sE : E := xE⁻¹
  have hsE_eq : (InvTwist.equiv k).symm (algebraMap (AtZero k) (InvTwist k E) (sZero k)) = sE := by
    change algebraMap (RatFunc k) E (ratFuncInv k (algebraMap (AtZero k) (RatFunc k) (sZero k))) = xE⁻¹
    have h1 : algebraMap (AtZero k) (RatFunc k) (sZero k) = RatFunc.X := by
      simp only [sZero, ← IsScalarTower.algebraMap_apply k[X] (AtZero k) (RatFunc k)]
      exact RatFunc.algebraMap_X
    rw [h1, ratFuncInv_X, map_inv₀]
  -- Key Fact 1: Every `y ∈ B ∩ Binf` lies in `k`
  have hB_inter_Binf : ∀ y : E, y ∈ B → InvTwist.equiv k y ∈ Binf →
      ∃ c : k, y = algebraMap (RatFunc k) E (algebraMap k (RatFunc k) c) := by
    intro y hyB hyBinf
    let q := minpoly (RatFunc k) y
    have hq_mon : q.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral y)
    have hq_A : ∀ i, q.coeff i ∈ Set.range (algebraMap k[X] (RatFunc k)) := by
      have h1 : minpoly (RatFunc k) y = (minpoly k[X] y).map (algebraMap k[X] (RatFunc k)) := by
        simpa using minpoly.isIntegrallyClosed_eq_field_fractions (R := k[X]) (K := (RatFunc k)) (L := E) hyB
      intro i
      change (minpoly (RatFunc k) y).coeff i ∈ _
      rw [h1, coeff_map]
      exact ⟨(minpoly k[X] y).coeff i, rfl⟩
    have hq_inf : ∀ i, ratFuncInv k (q.coeff i) ∈ Set.range (algebraMap (AtZero k) (RatFunc k)) := by
      have hmin_eq : minpoly (RatFunc k) (InvTwist.equiv k y) = q.map (ratFuncInv k).toRingHom :=
        InvTwist.minpoly_equiv y
      have h2 : minpoly (RatFunc k) (InvTwist.equiv k y) =
          (minpoly (AtZero k) (InvTwist.equiv k y)).map (algebraMap (AtZero k) (RatFunc k)) := by
        simpa using minpoly.isIntegrallyClosed_eq_field_fractions (R := (AtZero k)) (K := (RatFunc k)) (L := (InvTwist k E)) hyBinf
      intro i
      have hc := congrArg (fun p : (RatFunc k)[X] => p.coeff i) (hmin_eq.symm.trans h2)
      simp only [coeff_map] at hc
      exact ⟨(minpoly (AtZero k) (InvTwist.equiv k y)).coeff i, hc.symm⟩
    have hq_k : ∀ i, ∃ c : k, q.coeff i = algebraMap k (RatFunc k) c := by
      intro i
      obtain ⟨p, hp⟩ := hq_A i
      by_cases hp0 : p = 0
      · exact ⟨0, by rw [← hp, hp0, map_zero, map_zero]⟩
      · have hdeg : p.natDegree = 0 :=
          natDegree_eq_zero_of_ratFuncInv_mem_atZero k hp0 (by rw [hp]; exact hq_inf i)
        set c0 : k := p.coeff 0
        refine ⟨c0, ?_⟩
        rw [← hp, eq_C_of_natDegree_eq_zero hdeg, RatFunc.algebraMap_C]
        rfl
    choose c hc using hq_k
    let qk : k[X] := ∑ i ∈ Finset.range (q.natDegree + 1), C (c i) * X ^ i
    have hqk_map : qk.map (algebraMap k (RatFunc k)) = q := by
      ext i
      rw [coeff_map]
      simp only [qk, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hi : i < q.natDegree + 1
      · rw [Finset.sum_eq_single i]
        · simp [hc i]
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi'; exact absurd (Finset.mem_range.mpr hi) hi'
      · rw [Finset.sum_eq_zero]
        · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
        · intro j hj
          have : j < q.natDegree + 1 := Finset.mem_range.mp hj
          simp [show i ≠ j by omega]
    have hqk_deg : qk.natDegree = q.natDegree := by
      have := congrArg natDegree hqk_map
      rwa [natDegree_map_eq_of_injective (algebraMap k (RatFunc k)).injective] at this
    have hqk_mon : qk.Monic := by
      rw [Monic, ← (algebraMap k (RatFunc k)).injective.eq_iff, map_one, ← leadingCoeff_map_of_injective
        (algebraMap k (RatFunc k)).injective, hqk_map]
      exact hq_mon
    have hqk_pos : 0 < qk.degree := by
      rw [degree_eq_natDegree hqk_mon.ne_zero, hqk_deg]
      exact_mod_cast minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral y)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root qk (ne_of_gt hqk_pos)
    have hX_dvd_q : (X - C (algebraMap k (RatFunc k) r)) ∣ q := by
      obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr hr
      refine ⟨g.map (algebraMap k (RatFunc k)), ?_⟩
      rw [← hqk_map, hg, Polynomial.map_mul, Polynomial.map_sub, map_X, Polynomial.map_C]
    have hirr : Irreducible q := minpoly.irreducible (Algebra.IsIntegral.isIntegral y)
    have hq_eq_lin : q = X - C (algebraMap k (RatFunc k) r) := by
      obtain ⟨u, hu⟩ := hX_dvd_q
      rcases hirr.isUnit_or_isUnit hu with hu1 | hu2
      · exfalso
        have hdeg1 : (X - C (algebraMap k (RatFunc k) r)).natDegree = 1 := natDegree_X_sub_C _
        have hdeg0 : (X - C (algebraMap k (RatFunc k) r)).natDegree = 0 := natDegree_eq_zero_of_isUnit hu1
        omega
      · have hmon1 : (X - C (algebraMap k (RatFunc k) r)).Monic := monic_X_sub_C _
        have hu_eq : u = 1 := by
          have hdeg0 := natDegree_eq_zero_of_isUnit hu2
          set u0 := u.coeff 0
          have hu_C : u = C u0 := eq_C_of_natDegree_eq_zero hdeg0
          have hlc := congrArg leadingCoeff hu
          rw [hq_mon.leadingCoeff, leadingCoeff_mul, hmon1.leadingCoeff, one_mul,
            hu_C, leadingCoeff_C] at hlc
          rw [hu_C, ← hlc, C_1]
        rw [hu, hu_eq, mul_one]
    have hroot_y : aeval y (X - C (algebraMap k (RatFunc k) r)) = 0 := by
      rw [← hq_eq_lin]; exact minpoly.aeval (RatFunc k) y
    simp only [map_sub, aeval_X, aeval_C, sub_eq_zero] at hroot_y
    exact ⟨r, hroot_y⟩
  -- Key Fact 2: If `y ∈ B` and `y ≠ 0`, then `xE * y ∉ Binf` (i.e. `y ∉ sE * Binf`)
  have hnot_s_Binf : ∀ y : E, y ∈ B → y ≠ 0 → InvTwist.equiv k (xE * y) ∉ Binf := by
    intro y hyB hy0 hxy_inf
    let q := minpoly (RatFunc k) y
    have hq_mon : q.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral y)
    have hq_irr : Irreducible q := minpoly.irreducible (Algebra.IsIntegral.isIntegral y)
    set m := q.natDegree
    have hm_pos : 1 ≤ m := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral y)
    have hq0_ne : q.coeff 0 ≠ 0 := by
      intro h0
      obtain ⟨g, hg⟩ := X_dvd_iff.mpr h0
      rcases hq_irr.isUnit_or_isUnit hg with hu1 | hu2
      · exact not_isUnit_X hu1
      · have hdeg0 := natDegree_eq_zero_of_isUnit hu2
        set g0 := g.coeff 0
        have hg_C : g = C g0 := eq_C_of_natDegree_eq_zero hdeg0
        have h1 : q = C g0 * X := by rw [hg, hg_C, mul_comm]
        have hlc := congrArg leadingCoeff h1
        rw [hq_mon.leadingCoeff, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one] at hlc
        have hqX : q = X := by rw [h1, ← hlc, C_1, one_mul]
        have hroot : aeval y q = 0 := minpoly.aeval (RatFunc k) y
        rw [hqX, aeval_X] at hroot
        exact hy0 hroot
    have hq_A : q = (minpoly k[X] y).map (algebraMap k[X] (RatFunc k)) := by
      simpa [q] using minpoly.isIntegrallyClosed_eq_field_fractions (R := k[X]) (K := (RatFunc k)) (L := E) hyB
    let p₀ : k[X] := (minpoly k[X] y).coeff 0
    have hp₀_eq : algebraMap k[X] (RatFunc k) p₀ = q.coeff 0 := by
      rw [hq_A, coeff_map]
    have hp₀_ne : p₀ ≠ 0 := fun h => hq0_ne (by rw [← hp₀_eq, h, map_zero])
    let qS : (RatFunc k)[X] := ∑ i ∈ Finset.range (m + 1), C (RatFunc.X ^ (m - i) * q.coeff i) * X ^ i
    have hqS_coeff : ∀ i, qS.coeff i = if i ≤ m then RatFunc.X ^ (m - i) * q.coeff i else 0 := by
      intro i
      simp only [qS, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hi : i ≤ m
      · rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hi'
      · rw [Finset.sum_eq_zero]
        · simp [hi]
        · intro j hj
          have : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          simp [show i ≠ j by omega]
    have hqS_deg : qS.natDegree = m := by
      have hdeg_le : qS.natDegree ≤ m := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro i hi; rw [hqS_coeff i]; simp [show ¬ i ≤ m by omega]
      have hcm : qS.coeff m = 1 := by
        rw [hqS_coeff m, ite_eq_left_iff.mpr (fun h => absurd le_rfl h), Nat.sub_self, pow_zero, one_mul]
        exact hq_mon.coeff_natDegree
      exact le_antisymm hdeg_le (le_natDegree_of_ne_zero (by rw [hcm]; exact one_ne_zero))
    have hqS_mon : qS.Monic := by
      rw [Monic, leadingCoeff, hqS_deg, hqS_coeff m, ite_eq_left_iff.mpr (fun h => absurd le_rfl h),
        Nat.sub_self, pow_zero, one_mul]
      exact hq_mon.coeff_natDegree
    have hqS_root : aeval (xE * y) qS = 0 := by
      have hsum : aeval (xE * y) qS = xE ^ m * aeval y q := by
        rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.mul_sum, hqS_deg]
        refine Finset.sum_congr rfl fun i hi => ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [hqS_coeff i, ite_eq_left_iff.mpr (fun h => absurd him h), Algebra.smul_def, Algebra.smul_def,
          map_mul, map_pow, mul_pow]
        change (xE ^ (m - i) * algebraMap (RatFunc k) E (q.coeff i)) * (xE ^ i * y ^ i) =
          xE ^ m * (algebraMap (RatFunc k) E (q.coeff i) * y ^ i)
        have hpow : xE ^ (m - i) * xE ^ i = xE ^ m := by rw [← pow_add, Nat.sub_add_cancel him]
        calc (xE ^ (m - i) * algebraMap (RatFunc k) E (q.coeff i)) * (xE ^ i * y ^ i)
            = (xE ^ (m - i) * xE ^ i) * (algebraMap (RatFunc k) E (q.coeff i) * y ^ i) := by ring
          _ = xE ^ m * (algebraMap (RatFunc k) E (q.coeff i) * y ^ i) := by rw [hpow]
      rw [hsum, minpoly.aeval (RatFunc k) y, mul_zero]
    have hmin_eq : minpoly (RatFunc k) (xE * y) = qS := by
      have hdvd : minpoly (RatFunc k) (xE * y) ∣ qS := minpoly.dvd (RatFunc k) (xE * y) hqS_root
      set r := minpoly (RatFunc k) (xE * y)
      set d := r.natDegree
      let rS : (RatFunc k)[X] := ∑ i ∈ Finset.range (d + 1), C ((RatFunc.X (K := k))⁻¹ ^ (d - i) * r.coeff i) * X ^ i
      have hrS_coeff : ∀ i, rS.coeff i = if i ≤ d then (RatFunc.X (K := k))⁻¹ ^ (d - i) * r.coeff i else 0 := by
        intro i
        simp only [rS, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
        by_cases hi : i ≤ d
        · rw [Finset.sum_eq_single i]
          · simp [hi]
          · intro j _ hji; simp [Ne.symm hji]
          · intro hi'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hi'
        · rw [Finset.sum_eq_zero]
          · simp [hi]
          · intro j hj
            have : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simp [show i ≠ j by omega]
      have hrS_deg_le : rS.natDegree ≤ d := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro i hi; rw [hrS_coeff i]; simp [show ¬ i ≤ d by omega]
      have hrS_ne : rS ≠ 0 := by
        intro h0
        have := congrArg (fun p : (RatFunc k)[X] => p.coeff d) h0
        rw [hrS_coeff d, ite_eq_left_iff.mpr (fun h => absurd le_rfl h), Nat.sub_self, pow_zero, one_mul,
          (minpoly.monic (Algebra.IsIntegral.isIntegral (xE * y))).coeff_natDegree, coeff_zero] at this
        exact one_ne_zero this
      have hrS_root : aeval y rS = 0 := by
        have hsum : aeval y rS = (xE⁻¹) ^ d * aeval (xE * y) r := by
          rw [aeval_eq_sum_range, aeval_eq_sum_range]
          have hdeg_rS : rS.natDegree = d := by
            refine le_antisymm hrS_deg_le (le_natDegree_of_ne_zero ?_)
            rw [hrS_coeff d, ite_eq_left_iff.mpr (fun h => absurd le_rfl h), Nat.sub_self, pow_zero, one_mul,
              (minpoly.monic (Algebra.IsIntegral.isIntegral (xE * y))).coeff_natDegree]
            exact one_ne_zero
          rw [hdeg_rS, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [hrS_coeff i, ite_eq_left_iff.mpr (fun h => absurd hid h), Algebra.smul_def, Algebra.smul_def,
            map_mul, map_pow, map_inv₀, mul_pow]
          change ((xE⁻¹) ^ (d - i) * algebraMap (RatFunc k) E (r.coeff i)) * y ^ i =
            (xE⁻¹) ^ d * (algebraMap (RatFunc k) E (r.coeff i) * (xE ^ i * y ^ i))
          have hpow : (xE⁻¹) ^ d * xE ^ i = (xE⁻¹) ^ (d - i) := by
            rw [inv_pow, inv_pow]
            have h1 : xE ^ d = xE ^ (d - i) * xE ^ i := by
              rw [← pow_add, Nat.sub_add_cancel hid]
            rw [h1, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero i hxE_ne), mul_one]
          calc ((xE⁻¹) ^ (d - i) * algebraMap (RatFunc k) E (r.coeff i)) * y ^ i
              = ((xE⁻¹) ^ d * xE ^ i) * algebraMap (RatFunc k) E (r.coeff i) * y ^ i := by rw [hpow]
            _ = (xE⁻¹) ^ d * (algebraMap (RatFunc k) E (r.coeff i) * (xE ^ i * y ^ i)) := by ring
        rw [hsum, minpoly.aeval (RatFunc k) (xE * y), mul_zero]
      have hm_le_d : m ≤ d :=
        (natDegree_le_of_dvd (minpoly.dvd (RatFunc k) y hrS_root) hrS_ne).trans hrS_deg_le
      have hd_le_m : d ≤ m := by
        rw [← hqS_deg]
        exact natDegree_le_of_dvd hdvd hqS_mon.ne_zero
      have hd_eq : d = m := le_antisymm hd_le_m hm_le_d
      obtain ⟨u, hu⟩ := hdvd
      have hu_deg : u.natDegree = 0 := by
        have hu_ne : u ≠ 0 := by rintro rfl; simp at hu; exact hqS_mon.ne_zero hu
        have h1 := congrArg natDegree hu
        rw [hqS_deg, natDegree_mul (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (xE * y))) hu_ne] at h1
        change m = d + u.natDegree at h1
        omega
      have hu_eq : u = 1 := by
        set u0 := u.coeff 0
        have hu_C : u = C u0 := eq_C_of_natDegree_eq_zero hu_deg
        have hlc := congrArg leadingCoeff hu
        rw [hqS_mon.leadingCoeff, leadingCoeff_mul,
          (minpoly.monic (Algebra.IsIntegral.isIntegral (xE * y))).leadingCoeff, one_mul,
          hu_C, leadingCoeff_C] at hlc
        rw [hu_C, ← hlc, C_1]
      rw [hu, hu_eq, mul_one]
    have hmin_inf : minpoly (RatFunc k) (InvTwist.equiv k (xE * y)) = qS.map (ratFuncInv k).toRingHom := by
      rw [InvTwist.minpoly_equiv, hmin_eq]
    have h2 : minpoly (RatFunc k) (InvTwist.equiv k (xE * y)) =
        (minpoly (AtZero k) (InvTwist.equiv k (xE * y))).map (algebraMap (AtZero k) (RatFunc k)) := by
      simpa using minpoly.isIntegrallyClosed_eq_field_fractions (R := (AtZero k)) (K := (RatFunc k)) (L := (InvTwist k E)) hxy_inf
    have hcoeff0 : ratFuncInv k (qS.coeff 0) ∈ Set.range (algebraMap (AtZero k) (RatFunc k)) := by
      have hc := congrArg (fun p : (RatFunc k)[X] => p.coeff 0) (hmin_inf.symm.trans h2)
      simp only [coeff_map] at hc
      exact ⟨(minpoly (AtZero k) (InvTwist.equiv k (xE * y))).coeff 0, hc.symm⟩
    have hqS0 : qS.coeff 0 = algebraMap k[X] (RatFunc k) (X ^ m * p₀) := by
      rw [hqS_coeff 0, ite_eq_left_iff.mpr (fun h => absurd (Nat.zero_le m) h), Nat.sub_zero,
        map_mul, map_pow, RatFunc.algebraMap_X, hp₀_eq]
    rw [hqS0] at hcoeff0
    have hdeg0 := natDegree_eq_zero_of_ratFuncInv_mem_atZero k
      (mul_ne_zero (pow_ne_zero m X_ne_zero) hp₀_ne) hcoeff0
    rw [natDegree_mul (pow_ne_zero m X_ne_zero) hp₀_ne, natDegree_X_pow] at hdeg0
    omega
  -- Key Fact 3: Every `y : E` has some `d : ℕ` with `sE ^ d * y ∈ Binf`
  have hex_pole : ∀ y : E, ∃ d : ℕ, InvTwist.equiv k (sE ^ d * y) ∈ Binf := by
    intro y
    obtain ⟨⟨b, ⟨a, ha⟩⟩, hloc⟩ := IsLocalization.surj
      (Algebra.algebraMapSubmonoid Binf (nonZeroDivisors (AtZero k))) (InvTwist.equiv k y)
    obtain ⟨a₀, ha₀_mem, rfl⟩ := ha
    have ha₀_ne : a₀ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha₀_mem
    obtain ⟨d, hassoc⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha₀_ne (sZero_irreducible k)
    obtain ⟨u, hu⟩ := hassoc.symm
    refine ⟨d, ?_⟩
    have h1 : algebraMap Binf (InvTwist k E) (algebraMap (AtZero k) Binf (sZero k ^ d * u)) * InvTwist.equiv k y =
        algebraMap Binf (InvTwist k E) b := by
      rw [hu, mul_comm]; exact hloc
    have hu_inv : algebraMap (AtZero k) (InvTwist k E) (↑(u⁻¹) : (AtZero k)) * algebraMap Binf (InvTwist k E) b =
        InvTwist.equiv k (sE ^ d * y) := by
      have h2 := congrArg (fun z : (InvTwist k E) => algebraMap (AtZero k) (InvTwist k E) (↑(u⁻¹) : (AtZero k)) * z) h1.symm
      rw [← IsScalarTower.algebraMap_apply (AtZero k) Binf (InvTwist k E), map_mul, map_pow] at h2
      have h3 : algebraMap (AtZero k) (InvTwist k E) (↑(u⁻¹) : (AtZero k)) * (algebraMap (AtZero k) (InvTwist k E) (sZero k) ^ d *
          algebraMap (AtZero k) (InvTwist k E) (u : (AtZero k)) * InvTwist.equiv k y) =
          algebraMap (AtZero k) (InvTwist k E) (sZero k) ^ d * InvTwist.equiv k y := by
        calc algebraMap (AtZero k) (InvTwist k E) (↑(u⁻¹) : (AtZero k)) * (algebraMap (AtZero k) (InvTwist k E) (sZero k) ^ d *
              algebraMap (AtZero k) (InvTwist k E) (u : (AtZero k)) * InvTwist.equiv k y)
            = (algebraMap (AtZero k) (InvTwist k E) (↑(u⁻¹) : (AtZero k)) * algebraMap (AtZero k) (InvTwist k E) (u : (AtZero k))) *
                (algebraMap (AtZero k) (InvTwist k E) (sZero k) ^ d * InvTwist.equiv k y) := by ring
          _ = algebraMap (AtZero k) (InvTwist k E) (sZero k) ^ d * InvTwist.equiv k y := by
                rw [← map_mul, Units.inv_mul, map_one, one_mul]
      rw [h3] at h2
      rw [h2]
      apply (InvTwist.equiv k).symm.injective
      simp only [RingEquiv.symm_apply_apply, map_mul, map_pow, hsE_eq]
    rw [← hu_inv]
    exact mul_mem (algebraMap (AtZero k) Binf (↑(u⁻¹) : (AtZero k))).2 b.2
  let poleOrder : E → ℕ := fun y => Nat.find (hex_pole y)
  have hpole_mem : ∀ y : E, InvTwist.equiv k (sE ^ poleOrder y * y) ∈ Binf :=
    fun y => Nat.find_spec (hex_pole y)
  have hpole_le : ∀ (y : E) (d : ℕ), InvTwist.equiv k (sE ^ d * y) ∈ Binf → poleOrder y ≤ d :=
    fun y d hd => Nat.find_min' (hex_pole y) hd
  have hex_basis : ∃ S : ℕ, ∃ e : Module.Basis (Fin N) k[X] B,
      ∑ i : Fin N, poleOrder (algebraMap B E (e i)) = S := by
    let b0 := (Module.Free.chooseBasis k[X] B).reindex
      (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_chooseBasisIndex, hrankB]))
    exact ⟨_, b0, rfl⟩
  let Smin : ℕ := Nat.find hex_basis
  obtain ⟨e, he_sum⟩ := Nat.find_spec hex_basis
  have hSmin_le : ∀ e' : Module.Basis (Fin N) k[X] B,
      Smin ≤ ∑ i : Fin N, poleOrder (algebraMap B E (e' i)) :=
    fun e' => Nat.find_min' hex_basis ⟨e', rfl⟩
  let d : Fin N → ℕ := fun i => poleOrder (algebraMap B E (e i))
  let g : Fin N → Binf := fun i => ⟨InvTwist.equiv k (sE ^ d i * algebraMap B E (e i)), hpole_mem _⟩
  have hg_val : ∀ i, (InvTwist.equiv k).symm (algebraMap Binf (InvTwist k E) (g i)) = sE ^ d i * algebraMap B E (e i) :=
    fun _ => rfl
  -- Prove `Submodule.span (AtZero k) (Set.range g) = ⊤` via Nakayama's lemma
  have hg_span : Submodule.span (AtZero k) (Set.range g) = ⊤ := by
    let mA := IsLocalRing.maximalIdeal (AtZero k)
    let Q := Binf ⧸ (mA • (⊤ : Submodule (AtZero k) Binf))
    have hmA_eq : mA = Ideal.span {sZero k} := by
      change IsLocalRing.maximalIdeal (AtZero k) = Ideal.span {sZero k}
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (p := Ideal.span ({X} : Set k[X])),
        Ideal.map_span, Set.image_singleton]
      rfl
    have hmem_mA : ∀ z : Binf, z ∈ mA • (⊤ : Submodule (AtZero k) Binf) ↔ ∃ w : Binf, z = sZero k • w := by
      intro z
      rw [hmA_eq, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
      simp only [Submodule.mem_top, true_and, eq_comm]
    let : Module k Q := Module.compHom Q (algebraMap k (AtZero k))
    have hlin : LinearIndependent k (fun i : Fin N =>
        Submodule.Quotient.mk (p := mA • (⊤ : Submodule (AtZero k) Binf)) (g i)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra hc_ne
      have hex_nz : ∃ i : Fin N, c i ≠ 0 := by
        by_contra hall; push Not at hall; exact hc_ne hall
      let S_nz : Finset (Fin N) := Finset.univ.filter (fun i => c i ≠ 0)
      have hSnz_ne : S_nz.Nonempty := by
        obtain ⟨i, hi⟩ := hex_nz
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image S_nz d hSnz_ne
      have hcj : c j ≠ 0 := (Finset.mem_filter.mp hj_mem).2
      have hsum_mem : ∑ i : Fin N, algebraMap k (AtZero k) (c i) • g i ∈ mA • (⊤ : Submodule (AtZero k) Binf) := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change (mA • (⊤ : Submodule (AtZero k) Binf)).mkQ (∑ i : Fin N, algebraMap k (AtZero k) (c i) • g i) = 0
        rw [map_sum]
        have hterm : ∀ i : Fin N, (mA • (⊤ : Submodule (AtZero k) Binf)).mkQ (algebraMap k (AtZero k) (c i) • g i) =
            c i • Submodule.Quotient.mk (p := mA • (⊤ : Submodule (AtZero k) Binf)) (g i) := fun _ => rfl
        simp_rw [hterm]
        exact hc
      obtain ⟨w, hw⟩ := (hmem_mA _).mp hsum_mem
      let coeffA : Fin N → k[X] := fun i =>
        if i = j then 1 else if c i = 0 then 0 else C (c i / c j) * X ^ (d j - d i)
      let e'_j : B := ∑ i : Fin N, coeffA i • e i
      let M_elem : Matrix (Fin N) (Fin N) k[X] :=
        Matrix.of fun r t => if t = j then coeffA r else if r = t then 1 else 0
      let M_inv : Matrix (Fin N) (Fin N) k[X] :=
        Matrix.of fun r t => if t = j then (if r = j then 1 else -coeffA r) else if r = t then 1 else 0
      have hM_mul : M_elem * M_inv = 1 := by
        refine Matrix.ext fun r t => ?_
        simp only [Matrix.mul_apply, Matrix.of_apply, M_elem, M_inv, Matrix.one_apply]
        by_cases ht : t = j
        · rw [ht]
          by_cases hr : r = j
          · rw [hr]
            rw [Finset.sum_eq_single j]
            · simp [coeffA]
            · intro l _ hlj; simp [hlj, Ne.symm hlj]
            · intro hj'; exact absurd (Finset.mem_univ j) hj'
          · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)]
            simp only [↓reduceIte, hr]
            have hrest : ∑ x ∈ (Finset.univ.erase j).erase r,
                (if x = j then coeffA r else if r = x then 1 else 0) *
                (if x = j then (1 : k[X]) else -coeffA x) = 0 := by
              refine Finset.sum_eq_zero fun x hx => ?_
              have hxr : x ≠ r := (Finset.mem_erase.mp hx).1
              have hxj : x ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              simp [hxj, Ne.symm hxr]
            rw [hrest, add_zero]
            simp
        · rw [Finset.sum_eq_single t]
          · simp [ht]
          · intro l _ hlt
            by_cases hlj : l = j <;> simp [ht, Ne.symm ht, hlt, hlj]
          · intro ht'; exact absurd (Finset.mem_univ t) ht'
      have hM_inv_mul : M_inv * M_elem = 1 := by
        refine Matrix.ext fun r t => ?_
        simp only [Matrix.mul_apply, Matrix.of_apply, M_elem, M_inv, Matrix.one_apply]
        by_cases ht : t = j
        · rw [ht]
          by_cases hr : r = j
          · rw [hr]
            rw [Finset.sum_eq_single j]
            · simp [coeffA]
            · intro l _ hlj; simp [hlj, Ne.symm hlj]
            · intro hj'; exact absurd (Finset.mem_univ j) hj'
          · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)]
            simp only [↓reduceIte, hr]
            have hrest : ∑ x ∈ (Finset.univ.erase j).erase r,
                (if x = j then -coeffA r else if r = x then (1 : k[X]) else 0) *
                coeffA x = 0 := by
              refine Finset.sum_eq_zero fun x hx => ?_
              have hxr : x ≠ r := (Finset.mem_erase.mp hx).1
              have hxj : x ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              simp [hxj, Ne.symm hxr]
            rw [hrest, add_zero]
            simp [hr, coeffA]
        · rw [Finset.sum_eq_single t]
          · simp [ht]
          · intro l _ hlt
            by_cases hlj : l = j <;> simp [ht, Ne.symm ht, hlt, hlj]
          · intro ht'; exact absurd (Finset.mem_univ t) ht'
      let e' : Module.Basis (Fin N) k[X] B := e.map (LinearEquiv.ofLinearMap
        (Matrix.toLin e e M_elem) (Matrix.toLin e e M_inv)
        (by rw [← Matrix.toLin_mul, hM_mul, Matrix.toLin_one])
        (by rw [← Matrix.toLin_mul, hM_inv_mul, Matrix.toLin_one]))
      have he'_apply : ∀ t : Fin N, e' t = if t = j then e'_j else e t := by
        intro t
        simp only [e', Module.Basis.map_apply, LinearEquiv.coe_ofLinearMap, Matrix.toLin_apply,
          Module.Basis.repr_self, Matrix.mulVec, dotProduct, Finsupp.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        by_cases ht : t = j
        · rw [ht]
          simp only [↓reduceIte, M_elem, Matrix.of_apply, e'_j]
        · simp only [ht, ↓reduceIte, M_elem, Matrix.of_apply]
          rw [Finset.sum_eq_single t]
          · simp
          · intro r _ hrt; simp [hrt]
          · intro ht'; exact absurd (Finset.mem_univ t) ht'
      have he'_j_eq : InvTwist.equiv k (sE ^ d j * algebraMap B E e'_j) =
          algebraMap Binf (InvTwist k E) (algebraMap k (AtZero k) (c j)⁻¹ • (sZero k • w)) := by
        apply (InvTwist.equiv k).symm.injective
        rw [RingEquiv.symm_apply_apply]
        have hsmul_symm : ∀ (a : (AtZero k)) (b : Binf),
            (InvTwist.equiv k).symm (algebraMap Binf (InvTwist k E) (a • b)) =
              (InvTwist.equiv k).symm (algebraMap (AtZero k) (InvTwist k E) a) * (InvTwist.equiv k).symm (algebraMap Binf (InvTwist k E) b) := by
          intro a b
          rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply (AtZero k) Binf (InvTwist k E), map_mul]
        have hk_symm : ∀ a : k,
            (InvTwist.equiv k).symm (algebraMap (AtZero k) (InvTwist k E) (algebraMap k (AtZero k) a)) =
              algebraMap (RatFunc k) E (algebraMap k (RatFunc k) a) := fun a => by
          change algebraMap (RatFunc k) E (ratFuncInv k (algebraMap k (RatFunc k) a)) = _
          rw [AlgEquiv.commutes]
        rw [hsmul_symm, hsmul_symm, hk_symm, hsE_eq]
        have hw_E : sE * (InvTwist.equiv k).symm (algebraMap Binf (InvTwist k E) w) =
            ∑ i : Fin N, algebraMap (RatFunc k) E (algebraMap k (RatFunc k) (c i)) * (sE ^ d i * algebraMap B E (e i)) := by
          have := congrArg (fun z : Binf => (InvTwist.equiv k).symm (algebraMap Binf (InvTwist k E) z)) hw
          rw [hsmul_symm, hsE_eq, map_sum, map_sum] at this
          rw [← this]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hsmul_symm, hk_symm, hg_val i]
        rw [hw_E, Finset.mul_sum]
        simp only [e'_j, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply k[X] B E]
        by_cases hij : i = j
        · subst hij
          simp only [coeffA, ↓reduceIte, map_one, one_mul]
          rw [← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hcj, map_one, map_one, one_mul]
        · by_cases hci : c i = 0
          · simp [coeffA, hij, hci]
          · have hdi_le : d i ≤ d j := hj_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩)
            simp only [coeffA, hij, hci, ↓reduceIte, map_mul, map_pow]
            have hX_A : algebraMap k[X] E X = xE := by
              rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) E, RatFunc.algebraMap_X]
            have hC_A : algebraMap k[X] E (C (c i / c j)) = algebraMap (RatFunc k) E (algebraMap k (RatFunc k) (c i / c j)) := by
              rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) E, RatFunc.algebraMap_C]; rfl
            rw [hX_A, hC_A]
            have hs_pow : sE ^ d j * xE ^ (d j - d i) = sE ^ d i := by
              have h1 : sE ^ d j = sE ^ d i * sE ^ (d j - d i) := by
                rw [← pow_add, Nat.add_sub_cancel' hdi_le]
              rw [h1, mul_assoc, ← mul_pow, inv_mul_cancel₀ hxE_ne, one_pow, mul_one]
            have hdiv : algebraMap (RatFunc k) E (algebraMap k (RatFunc k) (c i / c j)) =
                algebraMap (RatFunc k) E (algebraMap k (RatFunc k) (c j)⁻¹) * algebraMap (RatFunc k) E (algebraMap k (RatFunc k) (c i)) := by
              rw [div_eq_inv_mul, map_mul, map_mul]
            rw [hdiv]
            calc sE ^ d j * (algebraMap (RatFunc k) E (algebraMap k (RatFunc k) (c j)⁻¹) *
                    algebraMap (RatFunc k) E (algebraMap k (RatFunc k) (c i)) * xE ^ (d j - d i) * algebraMap B E (e i))
                = algebraMap (RatFunc k) E (algebraMap k (RatFunc k) (c j)⁻¹) *
                    (algebraMap (RatFunc k) E (algebraMap k (RatFunc k) (c i)) *
                      ((sE ^ d j * xE ^ (d j - d i)) * algebraMap B E (e i))) := by ring
              _ = algebraMap (RatFunc k) E (algebraMap k (RatFunc k) (c j)⁻¹) *
                    (algebraMap (RatFunc k) E (algebraMap k (RatFunc k) (c i)) * (sE ^ d i * algebraMap B E (e i))) := by
                  rw [hs_pow]
      by_cases hdj : d j = 0
      · have he'_j_ne : algebraMap B E e'_j ≠ 0 := by
          intro h0
          have he'_j0 : e'_j = 0 :=
            (FaithfulSMul.algebraMap_injective B E) (h0.trans (map_zero _).symm)
          have := e'.ne_zero j
          rw [he'_apply j, ite_eq_left_iff.mpr (fun h => absurd rfl h)] at this
          exact this he'_j0
        have hmem_xy : InvTwist.equiv k (xE * algebraMap B E e'_j) ∈ Binf := by
          have h1 : algebraMap B E e'_j =
              sE * (InvTwist.equiv k).symm (algebraMap Binf (InvTwist k E) (algebraMap k (AtZero k) (c j)⁻¹ • w)) := by
            have h2 := congrArg (InvTwist.equiv k).symm he'_j_eq
            simp only [hdj, pow_zero, one_mul, RingEquiv.symm_apply_apply] at h2
            have hsmul_symm : ∀ (a : (AtZero k)) (b : Binf),
                (InvTwist.equiv k).symm (algebraMap Binf (InvTwist k E) (a • b)) =
                  (InvTwist.equiv k).symm (algebraMap (AtZero k) (InvTwist k E) a) *
                    (InvTwist.equiv k).symm (algebraMap Binf (InvTwist k E) b) := fun a b => by
              rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply (AtZero k) Binf (InvTwist k E), map_mul]
            rw [h2, hsmul_symm, hsmul_symm, hsmul_symm, hsE_eq]
            ring
          have h3 : InvTwist.equiv k (xE * algebraMap B E e'_j) =
              algebraMap Binf (InvTwist k E) (algebraMap k (AtZero k) (c j)⁻¹ • w) := by
            apply (InvTwist.equiv k).symm.injective
            rw [RingEquiv.symm_apply_apply, h1, ← mul_assoc, mul_inv_cancel₀ hxE_ne, one_mul]
          rw [h3]
          exact (algebraMap k (AtZero k) (c j)⁻¹ • w).2
        exact hnot_s_Binf (algebraMap B E e'_j) e'_j.2 he'_j_ne hmem_xy
      · have hdj_pos : 1 ≤ d j := Nat.pos_of_ne_zero hdj
        have hmem_prev : InvTwist.equiv k (sE ^ (d j - 1) * algebraMap B E e'_j) ∈ Binf := by
          have hsmul_symm : ∀ (a : (AtZero k)) (b : Binf),
              (InvTwist.equiv k).symm (algebraMap Binf (InvTwist k E) (a • b)) =
                (InvTwist.equiv k).symm (algebraMap (AtZero k) (InvTwist k E) a) *
                  (InvTwist.equiv k).symm (algebraMap Binf (InvTwist k E) b) := fun a b => by
            rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply (AtZero k) Binf (InvTwist k E), map_mul]
          have h2 := congrArg (InvTwist.equiv k).symm he'_j_eq
          rw [RingEquiv.symm_apply_apply, hsmul_symm, hsmul_symm, hsE_eq] at h2
          have hpow : sE ^ d j = sE * sE ^ (d j - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hdj_pos]
          rw [hpow, mul_assoc] at h2
          have hcan : sE ^ (d j - 1) * algebraMap B E e'_j =
              (InvTwist.equiv k).symm (algebraMap Binf (InvTwist k E) (algebraMap k (AtZero k) (c j)⁻¹ • w)) := by
            apply mul_left_cancel₀ (inv_ne_zero hxE_ne)
            rw [hsmul_symm]
            calc sE * (sE ^ (d j - 1) * algebraMap B E e'_j)
                = (InvTwist.equiv k).symm (algebraMap (AtZero k) (InvTwist k E) (algebraMap k (AtZero k) (c j)⁻¹)) *
                    (sE * (InvTwist.equiv k).symm (algebraMap Binf (InvTwist k E) w)) := h2
              _ = sE * ((InvTwist.equiv k).symm (algebraMap (AtZero k) (InvTwist k E) (algebraMap k (AtZero k) (c j)⁻¹)) *
                    (InvTwist.equiv k).symm (algebraMap Binf (InvTwist k E) w)) := by ring
          have h3 : InvTwist.equiv k (sE ^ (d j - 1) * algebraMap B E e'_j) =
              algebraMap Binf (InvTwist k E) (algebraMap k (AtZero k) (c j)⁻¹ • w) := by
            apply (InvTwist.equiv k).symm.injective
            rw [RingEquiv.symm_apply_apply, hcan]
          rw [h3]
          exact (algebraMap k (AtZero k) (c j)⁻¹ • w).2
        have hpole_lt : poleOrder (algebraMap B E e'_j) < d j :=
          lt_of_le_of_lt (hpole_le _ (d j - 1) hmem_prev) (by omega)
        have hsum_lt : ∑ i : Fin N, poleOrder (algebraMap B E (e' i)) < Smin := by
          rw [show Smin = ∑ i : Fin N, poleOrder (algebraMap B E (e i)) from he_sum.symm]
          refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
          · rw [he'_apply i]
            split_ifs with hij
            · subst hij; exact hpole_lt.le
            · exact le_rfl
          · rw [he'_apply j, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
            exact hpole_lt
        exact not_lt_of_ge (hSmin_le e') hsum_lt
    let S_g : Submodule (AtZero k) Binf := Submodule.span (AtZero k) (Set.range g)
    have hsurj_k : Function.Surjective ((Ideal.Quotient.mk mA).comp (algebraMap k (AtZero k))) := by
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨⟨p, ⟨q, hq⟩⟩, ha_eq⟩ :=
        IsLocalization.mk'_surjective (Ideal.span ({X} : Set k[X])).primeCompl a
      have hq0 : q.coeff 0 ≠ 0 := by
        intro h0
        exact hq (Ideal.mem_span_singleton.mpr (X_dvd_iff.mpr h0))
      refine ⟨p.coeff 0 / q.coeff 0, ?_⟩
      rw [RingHom.comp_apply, Ideal.Quotient.eq, ← ha_eq]
      have hmul_mem : algebraMap k[X] (AtZero k) q *
          (algebraMap k (AtZero k) (p.coeff 0 / q.coeff 0) - IsLocalization.mk' (AtZero k) p ⟨q, hq⟩) ∈ mA := by
        have hsub : algebraMap k[X] (AtZero k) q *
            (algebraMap k (AtZero k) (p.coeff 0 / q.coeff 0) - IsLocalization.mk' (AtZero k) p ⟨q, hq⟩) =
            algebraMap k[X] (AtZero k) (q * C (p.coeff 0 / q.coeff 0) - p) := by
          rw [mul_sub, IsLocalization.mk'_spec' (AtZero k) p ⟨q, hq⟩, map_sub, map_mul]
          rfl
        rw [hsub, hmA_eq, Ideal.mem_span_singleton]
        have hdvd : X ∣ (q * C (p.coeff 0 / q.coeff 0) - p) := by
          rw [X_dvd_iff, coeff_sub, coeff_mul_C, div_eq_mul_inv, ← mul_assoc, mul_comm (q.coeff 0),
            mul_assoc, mul_inv_cancel₀ hq0, mul_one, sub_self]
        obtain ⟨r, hr⟩ := hdvd
        exact ⟨algebraMap k[X] (AtZero k) r, by rw [hr, map_mul]; rfl⟩
      have hq_unit : IsUnit (algebraMap k[X] (AtZero k) q) := IsLocalization.map_units (AtZero k) ⟨q, hq⟩
      have := mA.mul_mem_left (↑(hq_unit.unit⁻¹) : (AtZero k)) hmul_mem
      rwa [← mul_assoc, IsUnit.val_inv_mul, one_mul] at this
    let f : Module.Basis (Fin N) (AtZero k) Binf := (Module.Free.chooseBasis (AtZero k) Binf).reindex
      (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_chooseBasisIndex, hrankBinf]))
    have hQ_span_f : Submodule.span k (Set.range (fun i : Fin N =>
        Submodule.Quotient.mk (p := mA • (⊤ : Submodule (AtZero k) Binf)) (f i))) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective (mA • (⊤ : Submodule (AtZero k) Binf)) z
      change (mA • (⊤ : Submodule (AtZero k) Binf)).mkQ b ∈ _
      rw [← f.sum_repr b, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      obtain ⟨c, hc⟩ := hsurj_k (Ideal.Quotient.mk mA (f.repr b i))
      have hdiff_mA : algebraMap k (AtZero k) c - f.repr b i ∈ mA := by
        rw [← Ideal.Quotient.eq]; exact hc
      have hmk_eq : (mA • (⊤ : Submodule (AtZero k) Binf)).mkQ (f.repr b i • f i) =
          c • Submodule.Quotient.mk (p := mA • (⊤ : Submodule (AtZero k) Binf)) (f i) := by
        symm
        change Submodule.Quotient.mk (algebraMap k (AtZero k) c • f i) =
          Submodule.Quotient.mk (f.repr b i • f i)
        rw [Submodule.Quotient.eq, ← sub_smul]
        exact Submodule.smul_mem_smul hdiff_mA trivial
      rw [hmk_eq]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)
    have hfinQ : FiniteDimensional k Q :=
      Module.Finite.of_fg_top (by rw [← hQ_span_f]; exact Submodule.fg_span (Set.finite_range _))
    have hdimQ_le : Module.finrank k Q ≤ N := by
      have h1 := finrank_span_le_card (R := k) (s := Set.range (fun i : Fin N =>
        Submodule.Quotient.mk (p := mA • (⊤ : Submodule (AtZero k) Binf)) (f i)))
      rw [hQ_span_f, finrank_top] at h1
      exact h1.trans (by simpa using (Finset.card_image_le (s := Finset.univ)
        (f := fun i : Fin N => Submodule.Quotient.mk (p := mA • (⊤ : Submodule (AtZero k) Binf)) (f i))))
    have hdimQ_ge : N ≤ Module.finrank k Q := by
      simpa using hlin.fintype_card_le_finrank
    have hdimQ_eq : Module.finrank k Q = N := le_antisymm hdimQ_le hdimQ_ge
    have hQ_span_g : Submodule.span k (Set.range (fun i : Fin N =>
        Submodule.Quotient.mk (p := mA • (⊤ : Submodule (AtZero k) Binf)) (g i))) = ⊤ :=
      hlin.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin]; exact hdimQ_eq.symm)
    have hle_sup : (⊤ : Submodule (AtZero k) Binf) ≤ S_g ⊔ mA • (⊤ : Submodule (AtZero k) Binf) := by
      intro b _
      have hmem : Submodule.Quotient.mk (p := mA • (⊤ : Submodule (AtZero k) Binf)) b ∈
          Submodule.span k (Set.range (fun i : Fin N =>
            Submodule.Quotient.mk (p := mA • (⊤ : Submodule (AtZero k) Binf)) (g i))) := by
        rw [hQ_span_g]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hsub : b - ∑ i : Fin N, algebraMap k (AtZero k) (c i) • g i ∈ mA • (⊤ : Submodule (AtZero k) Binf) := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change (mA • (⊤ : Submodule (AtZero k) Binf)).mkQ (b - ∑ i : Fin N, algebraMap k (AtZero k) (c i) • g i) = 0
        rw [map_sub, map_sum, sub_eq_zero]
        have hterm : ∀ i : Fin N, (mA • (⊤ : Submodule (AtZero k) Binf)).mkQ (algebraMap k (AtZero k) (c i) • g i) =
            c i • Submodule.Quotient.mk (p := mA • (⊤ : Submodule (AtZero k) Binf)) (g i) := fun _ => rfl
        simp_rw [hterm]
        exact hc.symm
      have hsum_Sg : ∑ i : Fin N, algebraMap k (AtZero k) (c i) • g i ∈ S_g :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hb_eq : b = (∑ i : Fin N, algebraMap k (AtZero k) (c i) • g i) +
          (b - ∑ i : Fin N, algebraMap k (AtZero k) (c i) • g i) := by abel
      rw [hb_eq]
      exact Submodule.add_mem_sup hsum_Sg hsub
    have hfg : (⊤ : Submodule (AtZero k) Binf).FG := Module.Finite.fg_top
    have hmA_jac : mA ≤ Ideal.jacobson (⊥ : Ideal (AtZero k)) := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot hfg hmA_jac
      (by simpa [sup_comm] using hle_sup))
  -- Build `(AtZero k)`-basis `gBasis` of `Binf`
  let eK := Module.Basis.localizationLocalization (RatFunc k) (nonZeroDivisors k[X]) E e
  have hg_li : LinearIndependent (AtZero k) g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcE := congrArg (fun z : Binf => (InvTwist.equiv k).symm (algebraMap Binf (InvTwist k E) z)) hc
    rw [map_sum, map_sum, map_zero, map_zero] at hcE
    have hsumE : ∑ j : Fin N, (ratFuncInv k (algebraMap (AtZero k) (RatFunc k) (c j)) * (RatFunc.X (K := k))⁻¹ ^ d j) • eK j = 0 := by
      rw [← hcE]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_rhs =>
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply (AtZero k) Binf (InvTwist k E), map_mul, hg_val j]
      rw [Module.Basis.localizationLocalization_apply, Algebra.smul_def]
      change algebraMap (RatFunc k) E (ratFuncInv k (algebraMap (AtZero k) (RatFunc k) (c j)) * (RatFunc.X (K := k))⁻¹ ^ d j) *
          algebraMap B E (e j) =
        algebraMap (RatFunc k) E (ratFuncInv k (algebraMap (AtZero k) (RatFunc k) (c j))) * (sE ^ d j * algebraMap B E (e j))
      rw [map_mul, map_pow, map_inv₀, mul_assoc]
    have hcoeff0 := Fintype.linearIndependent_iff.mp eK.linearIndependent _ hsumE i
    have hXinv_ne : ((RatFunc.X (K := k))⁻¹) ^ d i ≠ 0 := pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero)
    have hci0 : ratFuncInv k (algebraMap (AtZero k) (RatFunc k) (c i)) = 0 :=
      (mul_eq_zero.mp hcoeff0).resolve_right hXinv_ne
    exact FaithfulSMul.algebraMap_injective (AtZero k) (RatFunc k)
      ((ratFuncInv k).injective (by rw [hci0, map_zero, map_zero]))
  let gBasis : Module.Basis (Fin N) (AtZero k) Binf := Module.Basis.mk hg_li hg_span.ge
  -- Compare discriminants of `e` and `gBasis`
  have hdiscr_e : IsUnit (Algebra.discr k[X] e) :=
    isUnit_discr_of_differentIdeal_eq_top k (RatFunc k) hdiff_fin e
  have hdiscr_g : IsUnit (Algebra.discr (AtZero k) gBasis) :=
    isUnit_discr_of_differentIdeal_eq_top k (RatFunc k) hdiff_inf gBasis
  let gK := Module.Basis.localizationLocalization (RatFunc k) (nonZeroDivisors (AtZero k)) (InvTwist k E) gBasis
  have hdiscr_rel : algebraMap (AtZero k) (RatFunc k) (Algebra.discr (AtZero k) gBasis) =
      (RatFunc.X (K := k)) ^ (2 * ∑ i : Fin N, d i) *
        ratFuncInv k (algebraMap k[X] (RatFunc k) (Algebra.discr k[X] e)) := by
    have h1 : algebraMap (AtZero k) (RatFunc k) (Algebra.discr (AtZero k) gBasis) = Algebra.discr (RatFunc k) gK :=
      (Algebra.discr_localizationLocalization (AtZero k) (nonZeroDivisors (AtZero k))
        (InvTwist k E) gBasis).symm
    have h2 : algebraMap k[X] (RatFunc k) (Algebra.discr k[X] e) = Algebra.discr (RatFunc k) eK :=
      (Algebra.discr_localizationLocalization k[X] (nonZeroDivisors k[X]) E e).symm
    have htrace_twist : ∀ z : E, Algebra.trace (RatFunc k) (InvTwist k E) (InvTwist.equiv k z) =
        ratFuncInv k (Algebra.trace (RatFunc k) E z) := by
      intro z
      let b' := InvTwist.mapBasis eK
      rw [Algebra.trace_eq_matrix_trace eK, Algebra.trace_eq_matrix_trace b']
      simp only [Matrix.trace, Matrix.diag, map_sum, Algebra.leftMulMatrix_eq_repr_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [InvTwist.mapBasis_apply]
      have hmul : InvTwist.equiv k z * InvTwist.equiv k (eK i) = InvTwist.equiv k (z * eK i) := rfl
      rw [hmul]
      exact InvTwist.mapBasis_repr eK (z * eK i) i
    have hdiscr_gK : Algebra.discr (RatFunc k) gK =
        (RatFunc.X (K := k)) ^ (2 * ∑ i : Fin N, d i) * ratFuncInv k (Algebra.discr (RatFunc k) eK) := by
      let eKinf : Fin N → (InvTwist k E) := fun i => InvTwist.equiv k (eK i)
      have hgK_eq : ∀ i, gK i = (RatFunc.X (K := k)) ^ d i • eKinf i := fun i => by
        rw [Module.Basis.localizationLocalization_apply]
        apply (InvTwist.equiv k).symm.injective
        rw [Algebra.smul_def, Module.Basis.coe_mk]
        change (InvTwist.equiv k).symm (algebraMap Binf (InvTwist k E) (g i)) =
          algebraMap (RatFunc k) E (ratFuncInv k ((RatFunc.X (K := k)) ^ d i)) * (eK i)
        rw [hg_val i, Module.Basis.localizationLocalization_apply, map_pow, ratFuncInv_X,
          map_pow, map_inv₀]
      have hT_gK : Algebra.traceMatrix (RatFunc k) gK =
          Matrix.diagonal (fun i => (RatFunc.X (K := k)) ^ d i) *
            (Algebra.traceMatrix (RatFunc k) eK).map (ratFuncInv k) *
          Matrix.diagonal (fun i => (RatFunc.X (K := k)) ^ d i) := by
        ext i j
        simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.mul_apply,
          Matrix.diagonal_apply, Matrix.map_apply, ite_mul, zero_mul, mul_ite, mul_zero,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hgK_eq i, hgK_eq j, smul_mul_smul_comm, LinearMap.map_smul, smul_eq_mul]
        have hmul : eKinf i * eKinf j = InvTwist.equiv k (eK i * eK j) := rfl
        rw [hmul, htrace_twist (eK i * eK j)]
        ring
      have hdet_map : ((Algebra.traceMatrix (RatFunc k) eK).map (ratFuncInv k)).det =
          ratFuncInv k (Algebra.traceMatrix (RatFunc k) eK).det := by
        simpa using (RingHom.map_det (ratFuncInv k).toRingHom
          (Algebra.traceMatrix (RatFunc k) eK)).symm
      rw [Algebra.discr_def, Algebra.discr_def, hT_gK, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_diagonal, hdet_map, Finset.prod_pow_eq_pow_sum, two_mul, pow_add]
      ring
    rw [h1, h2, hdiscr_gK]
  have hsum_d_zero : ∑ i : Fin N, d i = 0 := by
    have hdeg_e : (Algebra.discr k[X] e).natDegree = 0 := natDegree_eq_zero_of_isUnit hdiscr_e
    set c_e : k := (Algebra.discr k[X] e).coeff 0
    have he_const : ratFuncInv k (algebraMap k[X] (RatFunc k) (Algebra.discr k[X] e)) = algebraMap k (RatFunc k) c_e := by
      rw [eq_C_of_natDegree_eq_zero hdeg_e, RatFunc.algebraMap_C]
      exact (ratFuncInv k).commutes c_e
    rw [he_const] at hdiscr_rel
    have hpow_eq : Algebra.discr (AtZero k) gBasis =
        (sZero k) ^ (2 * ∑ i : Fin N, d i) * algebraMap k (AtZero k) c_e := by
      apply FaithfulSMul.algebraMap_injective (AtZero k) (RatFunc k)
      rw [hdiscr_rel, map_mul, map_pow]
      have hsK : algebraMap (AtZero k) (RatFunc k) (sZero k) = RatFunc.X := by
        simp only [sZero, ← IsScalarTower.algebraMap_apply k[X] (AtZero k) (RatFunc k)]
        exact RatFunc.algebraMap_X
      rw [hsK]
      rfl
    by_contra hnz
    have hpos : 0 < 2 * ∑ i : Fin N, d i := by omega
    have hs_unit : IsUnit ((sZero k) ^ (2 * ∑ i : Fin N, d i)) := by
      rw [hpow_eq] at hdiscr_g
      exact isUnit_of_mul_isUnit_left hdiscr_g
    exact sZero_not_isUnit k ((isUnit_pow_iff hpos.ne').mp hs_unit)
  have hd_zero : ∀ i : Fin N, d i = 0 := fun i =>
    Finset.sum_eq_zero_iff.mp hsum_d_zero i (Finset.mem_univ i)
  have he_in_k : ∀ i : Fin N, ∃ c : k, algebraMap B E (e i) = algebraMap (RatFunc k) E (algebraMap k (RatFunc k) c) := by
    intro i
    have hmem : InvTwist.equiv k (algebraMap B E (e i)) ∈ Binf := by
      have := hpole_mem (algebraMap B E (e i))
      simpa only [d, hd_zero i, pow_zero, one_mul] using this
    exact hB_inter_Binf (algebraMap B E (e i)) (e i).2 hmem
  by_contra hN_ne1
  have hN_ge2 : 2 ≤ N := by omega
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1]
  obtain ⟨c0, hc0⟩ := he_in_k i0
  obtain ⟨c1, hc1⟩ := he_in_k i1
  have hdep : (algebraMap k (RatFunc k) c1) • eK i0 - (algebraMap k (RatFunc k) c0) • eK i1 = 0 := by
    rw [Module.Basis.localizationLocalization_apply, Module.Basis.localizationLocalization_apply,
      hc0, hc1, Algebra.smul_def, Algebra.smul_def]
    ring
  have hlin_eK := Fintype.linearIndependent_iff.mp eK.linearIndependent
    (fun i => if i = i0 then algebraMap k (RatFunc k) c1 else if i = i1 then -algebraMap k (RatFunc k) c0 else 0)
  have hsum0 : ∑ i : Fin N,
      (if i = i0 then algebraMap k (RatFunc k) c1 else if i = i1 then -algebraMap k (RatFunc k) c0 else 0) • eK i = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase i0).erase i1,
        (if x = i0 then algebraMap k (RatFunc k) c1 else if x = i1 then -algebraMap k (RatFunc k) c0 else 0) • eK x = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx1 : x ≠ i1 := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hx0, hx1]
    rw [hrest, add_zero]
    simp only [↓reduceIte, hi01.symm, neg_smul, ← sub_eq_add_neg]
    exact hdep
  have hc0_zero : algebraMap k (RatFunc k) c0 = 0 := by
    have := hlin_eK hsum0 i1
    simpa [hi01.symm] using this
  have heK0 : eK i0 = 0 := by
    rw [Module.Basis.localizationLocalization_apply, hc0, hc0_zero, map_zero]
  exact eK.ne_zero i0 heK0

end RatFuncInversion

end TwoBand.A245046.K3Covers
