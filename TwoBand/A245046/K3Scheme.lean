import TwoBand.A245046.K3Algebra
import OAI.NumberTheory.Vojta.Statements
import OAI.NumberTheory.Vojta.Comparison.GeneralType
import OAI.NumberTheory.Vojta.Geometry.Birational.Existence
import OAI.NumberTheory.Vojta.Geometry.Birational.PoleCriterion
import OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionCriteria
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Discrepancy
import OAI.NumberTheory.Vojta.Geometry.Exceptional.ResolutionIndependence
import OAI.NumberTheory.Vojta.Geometry.Scheme.Image
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# A245046 · Projective Compactification and Log-General-Type Pair `(X_{C,s}, D_{C,s})`

Constructs the projective compactification `π : X ⟶ Sp ℚ` of the smooth affine surface
`S°_{C, s} = Spec (K3Ring ℚ C s)` (`5 k² = u - u⁻¹ - s (v - v⁻¹) - 5 C`) with boundary
`D = (range openMap)ᶜ`, and proves:
1. `k3Ring_formallySmooth` & `k3Aff_smooth`: direct 20-line infinitesimal lifting using
   `k3Ring_smooth_span_eq_top`.
2. `k3Aff_geometricallyIntegral`: via `pullbackSpecIso`, `k3RingTensorEquiv`, and
   `k3Ring_isDomain`.
3. `k3X`, `k3Pi`, `k3D`, `k3Open`: projective closure `emb.image` via
   `IsQuasiProjective.of_affine`, with `IsProjective k3Pi`, `GeometricallyIntegral k3Pi`,
   `IsOpenImmersion k3Open`, `IsClosed k3D`, `k3D ≠ Set.univ`.
4. `k3Pair_logGeneral`, `k3Pair_geomLogGeneral`, `k3Pair_pair`: zero-blow-up proof via
   `exists_resolves_projective`, `big_of_section` on `boundaryLine (f ⁻¹' D)`, and
   `eff_iff_dvr` on `canonical (f ≫ π)` using the rational 2-form `ω₀ = (k u v)⁻¹ du ∧ dv`
   and the DVR identity `t * z² ∈ R → z ∈ R`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open scoped TensorProduct

namespace TwoBand.A245046.K3

/-! ## Section 1 · Infinitesimal Formal Smoothness and `Smooth` for `Spec (K3Ring ℚ C s)` -/

/-- Direct infinitesimal lifting proof that `K3Ring ℚ C s` is formally smooth over `ℚ`
whenever `1 ≤ C` and `s = ±1`. -/
theorem k3Ring_formallySmooth {C : ℕ} {s : ℤ} (hC : 1 ≤ C) (hs : s = 1 ∨ s = -1) :
    Algebra.FormallySmooth ℚ (K3Ring ℚ C s) := by
  refine Algebra.FormallySmooth.of_comp_surjective fun D _ _ I hI f => ?_
  have hmul_zero : ∀ a b : D, a ∈ I → b ∈ I → a * b = 0 := by
    intro a b ha hb
    have hmem : a * b ∈ I ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul ha hb
    rw [hI] at hmem
    exact Ideal.mem_bot.mp hmem
  let mk : D →ₐ[ℚ] D ⧸ I := Ideal.Quotient.mkₐ ℚ I
  have hmk_surj : Function.Surjective mk := Ideal.Quotient.mk_surjective
  have hmk_zero_iff : ∀ d : D, mk d = 0 ↔ d ∈ I := fun d => Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨k₁, hk₁⟩ := hmk_surj (f kCoord)
  obtain ⟨u₁, hu₁⟩ := hmk_surj (f uCoord)
  obtain ⟨u₁', hu₁'⟩ := hmk_surj (f uInvCoord)
  obtain ⟨v₁, hv₁⟩ := hmk_surj (f vCoord)
  obtain ⟨v₁', hv₁'⟩ := hmk_surj (f vInvCoord)
  -- Step 1: lift `u * u' = 1` and `v * v' = 1` exactly to `D`
  let e₁ : D := u₁ * u₁' - 1
  have he₁ : e₁ ∈ I := (hmk_zero_iff e₁).mp (by
    change mk (u₁ * u₁' - 1) = 0
    rw [map_sub, map_mul, map_one, hu₁, hu₁', ← map_mul, uCoord_mul_uInvCoord, map_one, sub_self])
  have he₁_sq : e₁ * e₁ = 0 := hmul_zero e₁ e₁ he₁ he₁
  let u₂ : D := u₁
  let u₂' : D := u₁' * (1 - e₁)
  have hu₂_mul : u₂ * u₂' = 1 := by
    dsimp only [u₂, u₂']
    have h1 : u₁ * u₁' = 1 + e₁ := by dsimp only [e₁]; ring
    rw [← mul_assoc, h1]
    linear_combination -he₁_sq
  have hu₂_mk : mk u₂ = f uCoord := hu₁
  have hu₂'_mk : mk u₂' = f uInvCoord := by
    simp only [u₂', map_mul, map_sub, map_one, hu₁', (hmk_zero_iff e₁).mpr he₁, sub_zero, mul_one]
  let e₂ : D := v₁ * v₁' - 1
  have he₂ : e₂ ∈ I := (hmk_zero_iff e₂).mp (by
    change mk (v₁ * v₁' - 1) = 0
    rw [map_sub, map_mul, map_one, hv₁, hv₁', ← map_mul, vCoord_mul_vInvCoord, map_one, sub_self])
  have he₂_sq : e₂ * e₂ = 0 := hmul_zero e₂ e₂ he₂ he₂
  let v₂ : D := v₁
  let v₂' : D := v₁' * (1 - e₂)
  have hv₂_mul : v₂ * v₂' = 1 := by
    dsimp only [v₂, v₂']
    have h1 : v₁ * v₁' = 1 + e₂ := by dsimp only [e₂]; ring
    rw [← mul_assoc, h1]
    linear_combination -he₂_sq
  have hv₂_mk : mk v₂ = f vCoord := hv₁
  have hv₂'_mk : mk v₂' = f vInvCoord := by
    simp only [v₂', map_mul, map_sub, map_one, hv₁', (hmk_zero_iff e₂).mpr he₂, sub_zero, mul_one]
  -- Step 2: compute residual `ε ∈ I` and use the smooth cover identity
  let ε : D := 5 * k₁ ^ 2 - u₂ + u₂' + (s : D) * (v₂ - v₂') + 5 * (C : D)
  have hε : ε ∈ I := (hmk_zero_iff ε).mp (by
    simp only [ε, map_add, map_sub, map_mul, map_pow, map_ofNat, map_intCast, map_natCast,
      hk₁, hu₂_mk, hu₂'_mk, hv₂_mk, hv₂'_mk]
    have h := congrArg f (k3Ring_eq (B := ℚ) (C := C) (s := s))
    simpa only [map_zero, map_add, map_sub, map_mul, map_pow, map_ofNat, map_intCast, map_natCast] using h)
  have hε_sq : ε * ε = 0 := hmul_zero ε ε hε hε
  have h1_mem : (1 : K3Ring ℚ C s) ∈
      Ideal.span ({kCoord, uCoord + uInvCoord, vCoord + vInvCoord} : Set (K3Ring ℚ C s)) := by
    rw [k3Ring_smooth_span_eq_top hC hs]; trivial
  rw [Ideal.mem_span_insert] at h1_mem
  obtain ⟨p₀, z₁, hz₁, hp₀⟩ := h1_mem
  rw [Ideal.mem_span_insert] at hz₁
  obtain ⟨q₀, z₂, hz₂, hq₀⟩ := hz₁
  rw [Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_left] at hz₂
  obtain ⟨r₀, hr₀⟩ := hz₂
  have hcomb0 : p₀ * kCoord + q₀ * (uCoord + uInvCoord) + r₀ * (vCoord + vInvCoord) = 1 := by
    rw [hr₀] at hq₀; rw [hq₀] at hp₀
    linear_combination -hp₀
  obtain ⟨p₁, hp₁⟩ := hmk_surj (f p₀)
  obtain ⟨q, hq⟩ := hmk_surj (f q₀)
  obtain ⟨r, hr⟩ := hmk_surj (f r₀)
  let δ : D := p₁ * k₁ + q * (u₂ + u₂') + r * (v₂ + v₂') - 1
  have hδ : δ ∈ I := (hmk_zero_iff δ).mp (by
    simp only [δ, map_sub, map_add, map_mul, map_one, hp₁, hk₁, hq, hu₂_mk, hu₂'_mk, hr, hv₂_mk, hv₂'_mk]
    have h := congrArg f hcomb0
    exact sub_eq_zero.mpr (by simpa only [map_add, map_mul, map_one] using h))
  have hδε : δ * ε = 0 := hmul_zero δ ε hδ hε
  let p : D := ((10 : ℚ)⁻¹ : ℚ) • p₁
  have h10p : 10 * p = p₁ := by
    dsimp only [p]
    have h10 : (10 : D) = (10 : ℚ) • (1 : D) := by
      rw [Algebra.smul_def, mul_one, map_ofNat]
    rw [h10, smul_mul_assoc, one_mul, smul_smul]
    norm_num
  have hs2 : (s : D) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  -- Step 3: first-order Newton correction
  let kHat : D := k₁ - p * ε
  let uHat : D := u₂ * (1 + q * ε)
  let uHat' : D := u₂' * (1 - q * ε)
  let vHat : D := v₂ * (1 - (s : D) * r * ε)
  let vHat' : D := v₂' * (1 + (s : D) * r * ε)
  have h1_hat : uHat * uHat' = 1 := by
    dsimp only [uHat, uHat']
    linear_combination hu₂_mul - u₂ * u₂' * q ^ 2 * hε_sq
  have h2_hat : vHat * vHat' = 1 := by
    dsimp only [vHat, vHat']
    linear_combination hv₂_mul - v₂ * v₂' * (s : D) ^ 2 * r ^ 2 * hε_sq
  have h3_hat : 5 * kHat ^ 2 - uHat + uHat' + (s : D) * (vHat - vHat') + 5 * (C : D) = 0 := by
    dsimp only [kHat, uHat, uHat', vHat, vHat']
    have hε_def : 5 * k₁ ^ 2 - u₂ + u₂' + (s : D) * (v₂ - v₂') + 5 * (C : D) = ε := rfl
    have hδ_def : p₁ * k₁ + q * (u₂ + u₂') + r * (v₂ + v₂') - 1 = δ := rfl
    linear_combination hε_def - hδε - ε * hδ_def - k₁ * ε * h10p +
      5 * p ^ 2 * hε_sq - (v₂ + v₂') * r * ε * hs2
  let g : K3Ring ℚ C s →ₐ[ℚ] D := k3Eval kHat uHat uHat' vHat vHat' h1_hat h2_hat h3_hat
  refine ⟨g, ?_⟩
  apply k3AlgHom_ext
  · change mk (g kCoord) = f kCoord
    rw [k3Eval_k]
    simp only [kHat, map_sub, map_mul, hk₁, (hmk_zero_iff ε).mpr hε, mul_zero, sub_zero]
  · change mk (g uCoord) = f uCoord
    rw [k3Eval_u]
    simp only [uHat, map_mul, map_add, map_one, hu₂_mk, (hmk_zero_iff ε).mpr hε, mul_zero, add_zero, mul_one]
  · change mk (g uInvCoord) = f uInvCoord
    rw [k3Eval_uInv]
    simp only [uHat', map_mul, map_sub, map_one, hu₂'_mk, (hmk_zero_iff ε).mpr hε, mul_zero, sub_zero, mul_one]
  · change mk (g vCoord) = f vCoord
    rw [k3Eval_v]
    simp only [vHat, map_mul, map_sub, map_one, hv₂_mk, (hmk_zero_iff ε).mpr hε, mul_zero, sub_zero, mul_one]
  · change mk (g vInvCoord) = f vInvCoord
    rw [k3Eval_vInv]
    simp only [vHat', map_mul, map_add, map_one, hv₂'_mk, (hmk_zero_iff ε).mpr hε, mul_zero, add_zero, mul_one]

theorem k3Ring_smooth {C : ℕ} {s : ℤ} (hC : 1 ≤ C) (hs : s = 1 ∨ s = -1) :
    Algebra.Smooth ℚ (K3Ring ℚ C s) :=
  { formallySmooth := k3Ring_formallySmooth hC hs
    finitePresentation := inferInstance }

/-- Affine scheme `S°_{C, s} = Spec (K3Ring ℚ C s)` and its structure map to `Sp ℚ`. -/
abbrev k3Aff (C : ℕ) (s : ℤ) : Scheme.{0} := Sp (K3Ring ℚ C s)

abbrev k3AffPi (C : ℕ) (s : ℤ) : k3Aff C s ⟶ Sp ℚ :=
  Sp.map (algebraMap ℚ (K3Ring ℚ C s))

instance k3Aff_isIntegral (C : ℕ) (s : ℤ) : IsIntegral (k3Aff C s) := by
  have : IsDomain (K3Ring ℚ C s) := k3Ring_isDomain (K := ℚ) C s
  exact inferInstanceAs (IsIntegral (Spec (CommRingCat.of (K3Ring ℚ C s))))

instance k3AffPi_locallyOfFiniteType (C : ℕ) (s : ℤ) :
    LocallyOfFiniteType (k3AffPi C s) := by
  unfold k3AffPi Sp.map
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

theorem k3AffPi_smooth {C : ℕ} {s : ℤ} (hC : 1 ≤ C) (hs : s = 1 ∨ s = -1) :
    Smooth (k3AffPi C s) := by
  have : Algebra.Smooth ℚ (K3Ring ℚ C s) := k3Ring_smooth hC hs
  unfold k3AffPi Sp.map
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr inferInstance

/-! ## Section 2 · Geometric Integrality of `S°_{C, s}` -/

theorem k3AffPi_geometricallyIntegral (C : ℕ) (s : ℤ) :
    GeometricallyIntegral (k3AffPi C s) := by
  constructor
  intro K _ z P fst snd hpb
  obtain ⟨φ, rfl⟩ := Spec.map_surjective z
  let : Algebra ℚ K := φ.hom.toAlgebra
  have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hdom : IsDomain (K3Ring K C s) := k3Ring_isDomain (K := K) C s
  have hφ : φ = CommRingCat.ofHom (algebraMap ℚ K) := rfl
  -- Identify `P` with `Spec (K3Ring K C s)` via `pullbackSpecIso` + `k3RingTensorEquiv`
  have h1 : P ≅ pullback (Spec.map (CommRingCat.ofHom (algebraMap ℚ (K3Ring ℚ C s))))
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ K))) :=
    hφ ▸ hpb.isoPullback
  let h2 : pullback (Spec.map (CommRingCat.ofHom (algebraMap ℚ (K3Ring ℚ C s))))
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ K))) ≅
      Spec (CommRingCat.of (TensorProduct ℚ (K3Ring ℚ C s) K)) :=
    pullbackSpecIso ℚ (K3Ring ℚ C s) K
  let eqRing : TensorProduct ℚ (K3Ring ℚ C s) K ≃+* K3Ring K C s :=
    (Algebra.TensorProduct.comm ℚ (K3Ring ℚ C s) K).toRingEquiv.trans
      (k3RingTensorEquiv (R := ℚ) (S := K) C s).toRingEquiv
  let h3 : Spec (CommRingCat.of (TensorProduct ℚ (K3Ring ℚ C s) K)) ≅ Sp (K3Ring K C s) :=
    Scheme.Spec.mapIso eqRing.symm.toCommRingCatIso.op
  let isoP : P ≅ Sp (K3Ring K C s) := h1 ≪≫ h2 ≪≫ h3
  have : IsIntegral (Sp (K3Ring K C s)) := inferInstanceAs (IsIntegral (Spec (CommRingCat.of (K3Ring K C s))))
  have : Nonempty P := ⟨isoP.inv (Classical.arbitrary (Sp (K3Ring K C s)))⟩
  exact isIntegral_of_isOpenImmersion isoP.hom

/-! ## Section 3 · Projective Compactification `(X_{C,s}, D_{C,s})` -/

/-- A chosen projective compactification of `S°_{C, s} = Spec (K3Ring ℚ C s)` over `Sp ℚ`,
constructed canonically via `IsQuasiProjective.of_affine` and scheme-theoretic image. -/
structure K3CompactData (C : ℕ) (s : ℤ) where
  ι : Type
  hfin : Finite ι
  projMap : k3Aff C s ⟶ PSpace ι
  hImm : IsImmersion (Limits.prod.lift (k3AffPi C s) projMap)

def mkK3CompactData (C : ℕ) (s : ℤ) : K3CompactData C s := by
  have hqp : IsQuasiProjective (k3AffPi C s) := IsQuasiProjective.of_affine (k3AffPi C s)
  let h := hqp.embedding
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec⟩

/-- The immersion `S°_{C, s} ⟶ Sp ℚ ⨯ ℙ(ι)`. -/
def k3Emb (C : ℕ) (s : ℤ) : k3Aff C s ⟶ Sp ℚ ⨯ PSpace (mkK3CompactData C s).ι :=
  Limits.prod.lift (k3AffPi C s) (mkK3CompactData C s).projMap

instance k3Emb_finite (C : ℕ) (s : ℤ) : Finite (mkK3CompactData C s).ι :=
  (mkK3CompactData C s).hfin

instance k3Emb_isImmersion (C : ℕ) (s : ℤ) : IsImmersion (k3Emb C s) :=
  (mkK3CompactData C s).hImm

instance k3Emb_quasiCompact (C : ℕ) (s : ℤ) : QuasiCompact (k3Emb C s) := by
  have : IsNoetherianRing (K3Ring ℚ C s) :=
    Algebra.FiniteType.isNoetherianRing ℚ (K3Ring ℚ C s)
  have : TopologicalSpace.NoetherianSpace (k3Aff C s) := inferInstance
  exact quasiCompact_of_noetherianSpace_source (k3Emb C s)

/-- Projective compactification `X_{C, s} := (k3Emb C s).image`. -/
def k3X (C : ℕ) (s : ℤ) : Scheme.{0} := (k3Emb C s).image

/-- Structure morphism `π : X_{C, s} ⟶ Sp ℚ`. -/
def k3Pi (C : ℕ) (s : ℤ) : k3X C s ⟶ Sp ℚ := (k3Emb C s).imageι ≫ Limits.prod.fst

/-- Open embedding `S°_{C, s} ↪ X_{C, s}`. -/
def k3Open (C : ℕ) (s : ℤ) : k3Aff C s ⟶ k3X C s := (k3Emb C s).toImage

/-- Closed boundary `D_{C, s} = (range k3Open)ᶜ ⊂ X_{C, s}`. -/
def k3D (C : ℕ) (s : ℤ) : Set (k3X C s) := (Set.range (k3Open C s))ᶜ

instance k3Open_isOpenImmersion (C : ℕ) (s : ℤ) : IsOpenImmersion (k3Open C s) := by
  unfold k3Open k3X; infer_instance

instance k3Open_isDominant (C : ℕ) (s : ℤ) : IsDominant (k3Open C s) := by
  unfold k3Open k3X; infer_instance

instance k3Open_isSchemeDominant (C : ℕ) (s : ℤ) : IsSchemeTheoreticallyDominant (k3Open C s) := by
  unfold k3Open k3X; infer_instance

instance k3Open_quasiCompact (C : ℕ) (s : ℤ) : QuasiCompact (k3Open C s) := by
  have : IsNoetherianRing (K3Ring ℚ C s) :=
    Algebra.FiniteType.isNoetherianRing ℚ (K3Ring ℚ C s)
  have : TopologicalSpace.NoetherianSpace (k3Aff C s) := inferInstance
  exact quasiCompact_of_noetherianSpace_source (k3Open C s)

lemma k3Open_comp_pi (C : ℕ) (s : ℤ) : k3Open C s ≫ k3Pi C s = k3AffPi C s := by
  unfold k3Open k3Pi k3X
  rw [← Category.assoc, (k3Emb C s).toImage_imageι, k3Emb, Limits.prod.lift_fst]

instance k3X_isIntegral (C : ℕ) (s : ℤ) : IsIntegral (k3X C s) :=
  OAI.NumberTheory.Vojta.Geometry.isIntegral_image (k3Emb C s)

instance k3Pi_isProjective (C : ℕ) (s : ℤ) : IsProjective (k3Pi C s) := by
  refine ⟨⟨(mkK3CompactData C s).ι, inferInstance, (k3Emb C s).imageι ≫ Limits.prod.snd, ?_⟩⟩
  unfold k3Pi k3X
  have h1 : Limits.prod.lift ((k3Emb C s).imageι ≫ Limits.prod.fst)
      ((k3Emb C s).imageι ≫ Limits.prod.snd) = (k3Emb C s).imageι := by
    rw [← Limits.prod.comp_lift, Limits.prod.lift_fst_snd, Category.comp_id]
  rw [h1]
  infer_instance

instance k3Pi_locallyOfFinitePresentation (C : ℕ) (s : ℤ) :
    LocallyOfFinitePresentation (k3Pi C s) := by
  have : IsProper (k3Pi C s) := IsProjective.isProper (k3Pi C s)
  exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance

lemma k3Pi_vojtaProjective (C : ℕ) (s : ℤ) : OAI.NumberTheory.Vojta.Projective (k3Pi C s) :=
  (Comparison.projective_iff (k3Pi C s)).mpr inferInstance

instance k3Pi_geometricallyIntegral (C : ℕ) (s : ℤ) : GeometricallyIntegral (k3Pi C s) :=
  OAI.NumberTheory.Vojta.Geometry.geomIntegral_of_schemeDominant (k3Open C s) (k3Pi C s)
    (by rw [k3Open_comp_pi]; exact k3AffPi_geometricallyIntegral C s)

lemma k3D_isClosed (C : ℕ) (s : ℤ) : IsClosed (k3D C s) :=
  (k3Open C s).isOpenEmbedding.isOpen_range.isClosed_compl

lemma k3D_ne_univ (C : ℕ) (s : ℤ) : k3D C s ≠ Set.univ := by
  intro h
  have hne : Nonempty (k3Aff C s) := inferInstance
  obtain ⟨x⟩ := hne
  have hx : k3Open C s x ∈ k3D C s := by rw [h]; trivial
  exact hx ⟨x, rfl⟩

/-- The affine open complement `W = X_{C, s} \ D_{C, s}`. -/
def k3W (C : ℕ) (s : ℤ) : (k3X C s).Opens := ⟨(k3D C s)ᶜ, (k3D_isClosed C s).isOpen_compl⟩

lemma k3W_eq_opensRange (C : ℕ) (s : ℤ) : k3W C s = (k3Open C s).opensRange := by
  ext x
  simp [k3W, k3D]

/-- Canonical isomorphism `Sp (K3Ring ℚ C s) ≅ k3W C s`. -/
def k3OpenIso (C : ℕ) (s : ℤ) : k3Aff C s ≅ (k3W C s : Scheme) :=
  (k3Open C s).isoOpensRange ≪≫ eqToIso (congrArg Scheme.Opens.toScheme (k3W_eq_opensRange C s).symm)

lemma k3OpenIso_hom_comp_ι (C : ℕ) (s : ℤ) :
    (k3OpenIso C s).hom ≫ (k3W C s).ι = k3Open C s := by
  unfold k3OpenIso
  rw [Iso.trans_hom, Category.assoc]
  have heq : ∀ {U V : (k3X C s).Opens} (h : U = V),
      (eqToIso (congrArg Scheme.Opens.toScheme h)).hom ≫ V.ι = U.ι := by
    rintro U _ rfl; simp
  rw [heq (k3W_eq_opensRange C s).symm]
  simp

lemma k3W_isAffineOpen (C : ℕ) (s : ℤ) : IsAffineOpen (k3W C s) := by
  rw [k3W_eq_opensRange]
  exact isAffineOpen_opensRange (k3Open C s)

lemma k3W_le_smoothLocus {C : ℕ} {s : ℤ} (hC : 1 ≤ C) (hs : s = 1 ∨ s = -1) :
    k3W C s ≤ (k3Pi C s).smoothLocus := by
  have hsW : Smooth ((k3W C s).ι ≫ k3Pi C s) := by
    have hcomp : (k3W C s).ι ≫ k3Pi C s = (k3OpenIso C s).inv ≫ k3AffPi C s := by
      rw [← k3Open_comp_pi, ← k3OpenIso_hom_comp_ι, Category.assoc, Iso.inv_hom_id_assoc]
    rw [hcomp]
    have : Smooth (k3AffPi C s) := k3AffPi_smooth hC hs
    infer_instance
  have htop : ((k3W C s).ι ≫ k3Pi C s).smoothLocus = ⊤ :=
    Scheme.Hom.smoothLocus_eq_top_iff.mpr hsW
  rw [← Scheme.Hom.preimage_smoothLocus_eq (k3W C s).ι (k3Pi C s)] at htop
  intro x hx
  have hmem : (⟨x, hx⟩ : k3W C s) ∈ (k3W C s).ι ⁻¹ᵁ (k3Pi C s).smoothLocus := by
    rw [htop]; trivial
  exact hmem

/-! ## Section 4 · Function Field Derivations, `SmoothN πV 2`, and the Rational 2-Form `ω₀` -/

section LogGeneralProof

/-- In a DVR `R` with fraction field `K` and uniformizer `ϖ`, if `ϖ * z² ∈ R` then `z ∈ R`. -/
private lemma dvr_mem_of_uniformizer_mul_sq {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {ϖ : R} (hϖ : Irreducible ϖ) {z : K}
    (hz : algebraMap R K ϖ * z ^ 2 ∈ (algebraMap R K).range) :
    z ∈ (algebraMap R K).range := by
  by_cases hz0 : z = 0
  · subst hz0; exact ⟨0, map_zero _⟩
  obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (R := R) hϖ hz0
  have hϖ_ne : algebraMap R K ϖ ≠ 0 := by
    intro h; exact hϖ.ne_zero (IsFractionRing.injective R K (by rw [h, map_zero]))
  obtain ⟨r, hr⟩ := hz
  by_cases hm : 0 ≤ m
  · refine ⟨(u : R) * ϖ ^ m.toNat, ?_⟩
    rw [Units.smul_def, Algebra.smul_def, map_mul, map_pow, ← zpow_natCast, Int.toNat_of_nonneg hm]
  · exfalso
    have hm_neg : m < 0 := lt_of_not_ge hm
    let k : ℕ := (-2 * m - 1).toNat
    have hk : 1 ≤ k := by omega
    have hpow : algebraMap R K ϖ * (u • algebraMap R K ϖ ^ m) ^ 2 =
        algebraMap R K ((u : R) ^ 2) * (algebraMap R K ϖ ^ k)⁻¹ := by
      rw [Units.smul_def, Algebra.smul_def, mul_pow,
        ← zpow_natCast ((algebraMap R K ϖ) ^ m) 2, ← zpow_mul,
        mul_comm (algebraMap R K ϖ), mul_assoc, ← zpow_add_one₀ hϖ_ne, map_pow]
      congr 1
      rw [← zpow_natCast, ← zpow_neg]
      congr 1
      omega
    rw [hpow] at hr
    have hmul : algebraMap R K (r * ϖ ^ k) = algebraMap R K ((u : R) ^ 2) := by
      rw [map_mul, map_pow, hr, mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hϖ_ne), mul_one]
    have hR : r * ϖ ^ k = (u : R) ^ 2 := IsFractionRing.injective R K hmul
    have hunit : IsUnit (r * ϖ ^ k) := hR ▸ (u.isUnit.pow 2)
    have hϖ_unit : IsUnit ϖ := by
      have hk_eq : k = (k - 1) + 1 := by omega
      rw [hk_eq, pow_succ, ← mul_assoc] at hunit
      exact isUnit_of_mul_isUnit_right hunit
    exact hϖ.not_isUnit hϖ_unit

/-- In a DVR `R` with uniformizer `ϖ`, if `a ≠ 0` (`a : ℤ`) and `u₀ : Rˣ`, then
`t^|a| * (t^a u₀ + (t^a u₀)⁻¹)` is the image of a unit of `R`. -/
private lemma dvr_unit_mul_zpow_add_inv {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {ϖ : R} (hϖ : Irreducible ϖ) {a : ℤ} (ha : a ≠ 0) (u₀ : Rˣ) :
    let t := algebraMap R K ϖ
    let u := u₀ • t ^ a
    ∃ w : Rˣ, t ^ a.natAbs * (u + u⁻¹) = algebraMap R K (w : R) := by
  intro t u
  have ht_ne : t ≠ 0 := by
    intro h; exact hϖ.ne_zero (IsFractionRing.injective R K (by change t = algebraMap R K 0; rw [h, map_zero]))
  have hmem_max : ϖ ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit
  have hpow_max (n : ℕ) (hn : 1 ≤ n) : ϖ ^ n ∈ IsLocalRing.maximalIdeal R := by
    have : n = (n - 1) + 1 := by omega
    rw [this, pow_succ]
    exact Ideal.mul_mem_left _ _ hmem_max
  have hunit_add_max {x y : R} (hx : IsUnit x) (hy : y ∈ IsLocalRing.maximalIdeal R) :
      IsUnit (x + y) := by
    by_contra hnu
    have hxy : x + y ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have hx_mem : x ∈ IsLocalRing.maximalIdeal R := by
      simpa only [add_sub_cancel_right] using sub_mem hxy hy
    exact (IsLocalRing.mem_maximalIdeal _).mp hx_mem hx
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · -- `a < 0`, `a.natAbs = (-a).toNat`, `t^|a| * (u + u⁻¹) = u₀ + t^(2|a|) u₀⁻¹`
    have h2pos : 1 ≤ 2 * a.natAbs := by omega
    have hw_unit : IsUnit ((u₀ : R) + ϖ ^ (2 * a.natAbs) * ((u₀⁻¹ : Rˣ) : R)) :=
      hunit_add_max u₀.isUnit (Ideal.mul_mem_right _ _ (hpow_max (2 * a.natAbs) h2pos))
    refine ⟨hw_unit.unit, ?_⟩
    change t ^ a.natAbs * (u₀ • t ^ a + (u₀ • t ^ a)⁻¹) =
      algebraMap R K ((u₀ : R) + ϖ ^ (2 * a.natAbs) * ((u₀⁻¹ : Rˣ) : R))
    rw [Units.smul_def, Algebra.smul_def, mul_inv, ← zpow_neg, map_add, map_mul, map_pow, mul_add]
    have h1 : t ^ a.natAbs * (algebraMap R K (u₀ : R) * t ^ a) = algebraMap R K (u₀ : R) := by
      rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ ht_ne, show (a.natAbs : ℤ) + a = 0 by omega,
        zpow_zero, mul_one]
    have h2 : t ^ a.natAbs * ((algebraMap R K (u₀ : R))⁻¹ * t ^ (-a)) =
        t ^ (2 * a.natAbs) * algebraMap R K ((u₀⁻¹ : Rˣ) : R) := by
      have hinv : (algebraMap R K (u₀ : R))⁻¹ = algebraMap R K ((u₀⁻¹ : Rˣ) : R) :=
        inv_eq_of_mul_eq_one_right (by rw [← map_mul, Units.mul_inv, map_one])
      rw [hinv, mul_left_comm, ← zpow_natCast, ← zpow_add₀ ht_ne,
        show (a.natAbs : ℤ) + -a = ((2 * a.natAbs : ℕ) : ℤ) by omega, zpow_natCast, mul_comm]
    rw [h1, h2]
  · -- `a > 0`, `t^a * (u + u⁻¹) = t^(2a) u₀ + u₀⁻¹`
    have h2pos : 1 ≤ 2 * a.natAbs := by omega
    have hw_unit : IsUnit (ϖ ^ (2 * a.natAbs) * (u₀ : R) + ((u₀⁻¹ : Rˣ) : R)) := by
      rw [add_comm]
      exact hunit_add_max u₀⁻¹.isUnit (Ideal.mul_mem_right _ _ (hpow_max (2 * a.natAbs) h2pos))
    refine ⟨hw_unit.unit, ?_⟩
    change t ^ a.natAbs * (u₀ • t ^ a + (u₀ • t ^ a)⁻¹) =
      algebraMap R K (ϖ ^ (2 * a.natAbs) * (u₀ : R) + ((u₀⁻¹ : Rˣ) : R))
    rw [Units.smul_def, Algebra.smul_def, mul_inv, ← zpow_neg, map_add, map_mul, map_pow, mul_add]
    have h1 : t ^ a.natAbs * (algebraMap R K (u₀ : R) * t ^ a) =
        t ^ (2 * a.natAbs) * algebraMap R K (u₀ : R) := by
      rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ ht_ne,
        show (a.natAbs : ℤ) + a = ((2 * a.natAbs : ℕ) : ℤ) by omega, zpow_natCast, mul_comm]
    have h2 : t ^ a.natAbs * ((algebraMap R K (u₀ : R))⁻¹ * t ^ (-a)) = algebraMap R K ((u₀⁻¹ : Rˣ) : R) := by
      have hinv : (algebraMap R K (u₀ : R))⁻¹ = algebraMap R K ((u₀⁻¹ : Rˣ) : R) :=
        inv_eq_of_mul_eq_one_right (by rw [← map_mul, Units.mul_inv, map_one])
      rw [hinv, mul_left_comm, ← zpow_natCast, ← zpow_add₀ ht_ne,
        show (a.natAbs : ℤ) + -a = 0 by omega, zpow_zero, mul_one]
    rw [h1, h2]

/-- Lift a `ℚ`-derivation from a domain `A` to its fraction field `F`. -/
private def liftDerivationToFrac {A F : Type*} [CommRing A] [IsDomain A] [Algebra ℚ A]
    [Field F] [Algebra ℚ F] [Algebra A F] [IsScalarTower ℚ A F] [IsFractionRing A F]
    (d : Derivation ℚ A F) : Derivation ℚ F F := by
  -- Define via `d(a / b) = (b * d a - a * d b) / b²`.
  let toFun : F → F := fun x =>
    let p := (IsFractionRing.div_surjective (A := A) x).choose
    let q := (IsFractionRing.div_surjective (A := A) x).choose_spec.choose
    (algebraMap A F q * d p - algebraMap A F p * d q) / (algebraMap A F q) ^ 2
  have hwell : ∀ (a₁ b₁ a₂ b₂ : A), b₁ ∈ nonZeroDivisors A → b₂ ∈ nonZeroDivisors A →
      algebraMap A F a₁ / algebraMap A F b₁ = algebraMap A F a₂ / algebraMap A F b₂ →
      (algebraMap A F b₁ * d a₁ - algebraMap A F a₁ * d b₁) / (algebraMap A F b₁) ^ 2 =
      (algebraMap A F b₂ * d a₂ - algebraMap A F a₂ * d b₂) / (algebraMap A F b₂) ^ 2 := by
    intro a₁ b₁ a₂ b₂ hb₁ hb₂ heq
    have hb₁_ne : algebraMap A F b₁ ≠ 0 := by
      intro h; exact mem_nonZeroDivisors_iff_ne_zero.mp hb₁ (IsFractionRing.injective A F (by rw [h, map_zero]))
    have hb₂_ne : algebraMap A F b₂ ≠ 0 := by
      intro h; exact mem_nonZeroDivisors_iff_ne_zero.mp hb₂ (IsFractionRing.injective A F (by rw [h, map_zero]))
    have hcross_F : algebraMap A F (a₁ * b₂) = algebraMap A F (a₂ * b₁) := by
      rw [map_mul, map_mul]
      have := (div_eq_div_iff hb₁_ne hb₂_ne).mp heq
      exact this
    have hcross : a₁ * b₂ = a₂ * b₁ := IsFractionRing.injective A F hcross_F
    have hcross_eq : algebraMap A F a₁ * algebraMap A F b₂ = algebraMap A F a₂ * algebraMap A F b₁ := by
      rw [← map_mul, ← map_mul, hcross]
    have hd := congrArg d hcross
    simp only [Derivation.leibniz, Algebra.smul_def] at hd
    rw [div_eq_div_iff (pow_ne_zero 2 hb₁_ne) (pow_ne_zero 2 hb₂_ne)]
    linear_combination
      algebraMap A F b₁ * algebraMap A F b₂ * hd -
      (algebraMap A F b₂ * d b₁ + algebraMap A F b₁ * d b₂) * hcross_eq
  have hval : ∀ (a b : A), b ∈ nonZeroDivisors A →
      toFun (algebraMap A F a / algebraMap A F b) =
        (algebraMap A F b * d a - algebraMap A F a * d b) / (algebraMap A F b) ^ 2 := by
    intro a b hb
    dsimp only [toFun]
    set x := algebraMap A F a / algebraMap A F b
    have hspec := (IsFractionRing.div_surjective (A := A) x).choose_spec.choose_spec
    exact hwell _ _ a b hspec.1 hb hspec.2
  have hadd : ∀ x y : F, toFun (x + y) = toFun x + toFun y := by
    intro x y
    obtain ⟨a₁, b₁, hb₁, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    obtain ⟨a₂, b₂, hb₂, rfl⟩ := IsFractionRing.div_surjective (A := A) y
    have hb₁_ne : algebraMap A F b₁ ≠ 0 := by
      intro h; exact mem_nonZeroDivisors_iff_ne_zero.mp hb₁ (IsFractionRing.injective A F (by rw [h, map_zero]))
    have hb₂_ne : algebraMap A F b₂ ≠ 0 := by
      intro h; exact mem_nonZeroDivisors_iff_ne_zero.mp hb₂ (IsFractionRing.injective A F (by rw [h, map_zero]))
    have hsum : algebraMap A F a₁ / algebraMap A F b₁ + algebraMap A F a₂ / algebraMap A F b₂ =
        algebraMap A F (a₁ * b₂ + a₂ * b₁) / algebraMap A F (b₁ * b₂) := by
      rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hb₁_ne hb₂_ne, mul_comm (algebraMap A F b₁)]
    rw [hsum, hval _ _ (Submonoid.mul_mem _ hb₁ hb₂), hval a₁ b₁ hb₁, hval a₂ b₂ hb₂]
    simp only [map_add, map_mul, Derivation.leibniz, Algebra.smul_def]
    rw [div_add_div _ _ (pow_ne_zero 2 hb₁_ne) (pow_ne_zero 2 hb₂_ne),
      div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero hb₁_ne hb₂_ne))
        (mul_ne_zero (pow_ne_zero 2 hb₁_ne) (pow_ne_zero 2 hb₂_ne))]
    ring
  have hmul : ∀ x y : F, toFun (x * y) = x • toFun y + y • toFun x := by
    intro x y
    obtain ⟨a₁, b₁, hb₁, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    obtain ⟨a₂, b₂, hb₂, rfl⟩ := IsFractionRing.div_surjective (A := A) y
    have hb₁_ne : algebraMap A F b₁ ≠ 0 := by
      intro h; exact mem_nonZeroDivisors_iff_ne_zero.mp hb₁ (IsFractionRing.injective A F (by rw [h, map_zero]))
    have hb₂_ne : algebraMap A F b₂ ≠ 0 := by
      intro h; exact mem_nonZeroDivisors_iff_ne_zero.mp hb₂ (IsFractionRing.injective A F (by rw [h, map_zero]))
    have hprod : (algebraMap A F a₁ / algebraMap A F b₁) * (algebraMap A F a₂ / algebraMap A F b₂) =
        algebraMap A F (a₁ * a₂) / algebraMap A F (b₁ * b₂) := by
      rw [map_mul, map_mul, div_mul_div_comm]
    rw [hprod, hval _ _ (Submonoid.mul_mem _ hb₁ hb₂), hval a₁ b₁ hb₁, hval a₂ b₂ hb₂]
    simp only [map_mul, Derivation.leibniz, Algebra.smul_def,
      show ∀ z : F, algebraMap F F z = z from fun _ => rfl]
    rw [div_mul_div_comm, div_mul_div_comm,
      div_add_div _ _ (mul_ne_zero hb₁_ne (pow_ne_zero 2 hb₂_ne)) (mul_ne_zero hb₂_ne (pow_ne_zero 2 hb₁_ne)),
      div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero hb₁_ne hb₂_ne))
        (mul_ne_zero (mul_ne_zero hb₁_ne (pow_ne_zero 2 hb₂_ne)) (mul_ne_zero hb₂_ne (pow_ne_zero 2 hb₁_ne)))]
    ring
  have hone : toFun 1 = 0 := by
    have h1 : (1 : F) = algebraMap A F 1 / algebraMap A F 1 := by simp
    rw [h1, hval 1 1 (Submonoid.one_mem _)]
    simp [Derivation.map_one_eq_zero]
  have hsmul : ∀ (r : ℚ) (x : F), toFun (r • x) = r • toFun x := by
    intro r x
    have hr : r • x = algebraMap ℚ F r * x := Algebra.smul_def r x
    rw [hr, hmul]
    have hrat : toFun (algebraMap ℚ F r) = 0 := by
      have hq : algebraMap ℚ F r = algebraMap A F (algebraMap ℚ A r) / algebraMap A F 1 := by
        rw [map_one, div_one, IsScalarTower.algebraMap_apply ℚ A F]
      rw [hq, hval _ _ (Submonoid.one_mem _)]
      simp [Derivation.map_algebraMap]
    rw [hrat, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]
  exact
    { toFun := toFun
      map_add' := hadd
      map_smul' := hsmul
      map_one_eq_zero' := hone
      leibniz' := hmul }

private lemma liftDerivationToFrac_apply {A F : Type*} [CommRing A] [IsDomain A] [Algebra ℚ A]
    [Field F] [Algebra ℚ F] [Algebra A F] [IsScalarTower ℚ A F] [IsFractionRing A F]
    (d : Derivation ℚ A F) (a : A) :
    liftDerivationToFrac d (algebraMap A F a) = d a := by
  let x := algebraMap A F a
  have hspec := (IsFractionRing.div_surjective (A := A) x).choose_spec.choose_spec
  let p := (IsFractionRing.div_surjective (A := A) x).choose
  let q := (IsFractionRing.div_surjective (A := A) x).choose_spec.choose
  have hq_ne : algebraMap A F q ≠ 0 := by
    intro h; exact mem_nonZeroDivisors_iff_ne_zero.mp hspec.1 (IsFractionRing.injective A F (by rw [h, map_zero]))
  have hcross : p = a * q := by
    apply IsFractionRing.injective A F
    rw [map_mul]
    exact (div_eq_iff hq_ne).mp hspec.2
  change (algebraMap A F q * d p - algebraMap A F p * d q) / (algebraMap A F q) ^ 2 = d a
  rw [hcross, Derivation.leibniz, Algebra.smul_def, Algebra.smul_def, map_mul,
    div_eq_iff (pow_ne_zero 2 hq_ne)]
  ring

/-- Build a `ℚ`-derivation `K3Ring ℚ C s → F` by prescribing the images of the 5 generators
`(dk, du, du', dv, dv')` subject to the 3 differentiated defining relations. -/
private def k3Derivation {C : ℕ} {s : ℤ} {F : Type*} [Field F] [Algebra ℚ F]
    [Algebra (K3Ring ℚ C s) F] [IsScalarTower ℚ (K3Ring ℚ C s) F]
    (dk du du' dv dv' : F)
    (hd1 : algebraMap (K3Ring ℚ C s) F uCoord * du' + algebraMap (K3Ring ℚ C s) F uInvCoord * du = 0)
    (hd2 : algebraMap (K3Ring ℚ C s) F vCoord * dv' + algebraMap (K3Ring ℚ C s) F vInvCoord * dv = 0)
    (hd3 : 10 * algebraMap (K3Ring ℚ C s) F kCoord * dk - du + du' + (s : F) * (dv - dv') = 0) :
    Derivation ℚ (K3Ring ℚ C s) F := by
  let mk : MvPolynomial (Fin 5) ℚ →ₐ[ℚ] K3Ring ℚ C s := Ideal.Quotient.mkₐ ℚ (k3Ideal ℚ C s)
  let : Algebra (MvPolynomial (Fin 5) ℚ) F :=
    ((algebraMap (K3Ring ℚ C s) F).comp mk.toRingHom).toAlgebra
  have : IsScalarTower ℚ (MvPolynomial (Fin 5) ℚ) F :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun q => by
      change algebraMap ℚ F q = algebraMap (K3Ring ℚ C s) F (mk (MvPolynomial.C q))
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← IsScalarTower.algebraMap_apply])
  let vals : Fin 5 → F := ![dk, du, du', dv, dv']
  let dPoly : Derivation ℚ (MvPolynomial (Fin 5) ℚ) F :=
    MvPolynomial.mkDerivation ℚ vals
  have hdPoly_X : ∀ i : Fin 5, dPoly (MvPolynomial.X i) = vals i := fun i =>
    MvPolynomial.mkDerivation_X ℚ vals i
  have halg_X : ∀ i : Fin 5,
      algebraMap (MvPolynomial (Fin 5) ℚ) F (MvPolynomial.X i) =
        algebraMap (K3Ring ℚ C s) F (Ideal.Quotient.mk (k3Ideal ℚ C s) (MvPolynomial.X i)) :=
    fun _ => rfl
  have hdPoly_ofNat : ∀ n : ℕ, dPoly (n : MvPolynomial (Fin 5) ℚ) = 0 := fun n => by
    have : (n : MvPolynomial (Fin 5) ℚ) = algebraMap ℚ _ (n : ℚ) := by simp
    rw [this]; exact Derivation.map_algebraMap dPoly _
  have hdPoly_int : ∀ m : ℤ, dPoly (m : MvPolynomial (Fin 5) ℚ) = 0 := fun m => by
    have : (m : MvPolynomial (Fin 5) ℚ) = algebraMap ℚ _ (m : ℚ) := by simp
    rw [this]; exact Derivation.map_algebraMap dPoly _
  have hvanish : ∀ p ∈ k3Ideal ℚ C s, dPoly p = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro q (rfl | rfl | rfl)
      · simp only [k3Poly1, map_sub, Derivation.leibniz, Derivation.map_one_eq_zero, sub_zero,
          Algebra.smul_def, halg_X, hdPoly_X, vals, Matrix.cons_val_one, Matrix.cons_val_two]
        exact hd1
      · simp only [k3Poly2, map_sub, Derivation.leibniz, Derivation.map_one_eq_zero, sub_zero,
          Algebra.smul_def, halg_X, hdPoly_X, vals]
        exact hd2
      · have h5 : dPoly (5 : MvPolynomial (Fin 5) ℚ) = 0 := hdPoly_ofNat 5
        have hs0 : dPoly (s : MvPolynomial (Fin 5) ℚ) = 0 := hdPoly_int s
        have hC0 : dPoly (C : MvPolynomial (Fin 5) ℚ) = 0 := hdPoly_ofNat C
        have h0 : vals 0 = dk := rfl
        have h1 : vals 1 = du := rfl
        have h2 : vals 2 = du' := rfl
        have h3 : vals 3 = dv := rfl
        have h4 : vals 4 = dv' := rfl
        have hkX : Ideal.Quotient.mk (k3Ideal ℚ C s) (MvPolynomial.X 0) = kCoord := rfl
        simp only [k3Poly3, map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
          h5, hs0, hC0, Algebra.smul_def, halg_X, hdPoly_X, h0, h1, h2, h3, h4, hkX,
          map_ofNat, map_intCast, map_natCast, map_sub, map_pow, mul_zero, add_zero]
        linear_combination hd3
    · exact map_zero dPoly
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro a x hx_mem hx
      rw [smul_eq_mul, Derivation.leibniz, hx, smul_zero, zero_add]
      have hx0 : algebraMap (MvPolynomial (Fin 5) ℚ) F x = 0 := by
        change algebraMap (K3Ring ℚ C s) F (Ideal.Quotient.mk (k3Ideal ℚ C s) x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show x ∈ k3Ideal ℚ C s from hx_mem), map_zero]
      rw [Algebra.smul_def, hx0, zero_mul]
  -- Descend `dPoly` to `K3Ring ℚ C s = MvPolynomial (Fin 5) ℚ ⧸ k3Ideal ℚ C s`
  let toFun : K3Ring ℚ C s → F :=
    Quotient.lift dPoly (fun a b hab => by
      have hmem : a - b ∈ k3Ideal ℚ C s := by
        have := (Submodule.quotientRel_def (k3Ideal ℚ C s)).mp hab
        simpa [sub_eq_add_neg] using this
      exact sub_eq_zero.mp (by rw [← map_sub]; exact hvanish _ hmem))
  have htoFun_mk : ∀ p, toFun (Ideal.Quotient.mk (k3Ideal ℚ C s) p) = dPoly p := fun _ => rfl
  have hleib : ∀ x y : K3Ring ℚ C s, toFun (x * y) = x • toFun y + y • toFun x := by
    intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, htoFun_mk, htoFun_mk, htoFun_mk, Derivation.leibniz]
    simp only [Algebra.smul_def]; rfl
  exact
    { toFun := toFun
      map_add' := fun x y => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [← map_add, htoFun_mk, htoFun_mk, htoFun_mk, map_add]
      map_smul' := fun r x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hsm : r • Ideal.Quotient.mk (k3Ideal ℚ C s) a =
            Ideal.Quotient.mk (k3Ideal ℚ C s) (r • a) := rfl
        rw [hsm, htoFun_mk, htoFun_mk, dPoly.map_smul]; rfl
      map_one_eq_zero' := by
        change toFun (Ideal.Quotient.mk (k3Ideal ℚ C s) 1) = 0
        rw [htoFun_mk, Derivation.map_one_eq_zero]
      leibniz' := hleib }

private lemma k3Derivation_u {C : ℕ} {s : ℤ} {F : Type*} [Field F] [Algebra ℚ F]
    [Algebra (K3Ring ℚ C s) F] [IsScalarTower ℚ (K3Ring ℚ C s) F]
    (dk du du' dv dv' : F) {hd1 hd2 hd3} :
    k3Derivation (C := C) (s := s) dk du du' dv dv' hd1 hd2 hd3 uCoord = du := by
  let mk : MvPolynomial (Fin 5) ℚ →ₐ[ℚ] K3Ring ℚ C s := Ideal.Quotient.mkₐ ℚ (k3Ideal ℚ C s)
  let : Algebra (MvPolynomial (Fin 5) ℚ) F :=
    ((algebraMap (K3Ring ℚ C s) F).comp mk.toRingHom).toAlgebra
  have : IsScalarTower ℚ (MvPolynomial (Fin 5) ℚ) F :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun q => by
      change algebraMap ℚ F q = algebraMap (K3Ring ℚ C s) F (mk (MvPolynomial.C q))
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← IsScalarTower.algebraMap_apply])
  change (MvPolynomial.mkDerivation ℚ ![dk, du, du', dv, dv']) (MvPolynomial.X 1) = du
  rw [MvPolynomial.mkDerivation_X]; rfl

private lemma k3Derivation_v {C : ℕ} {s : ℤ} {F : Type*} [Field F] [Algebra ℚ F]
    [Algebra (K3Ring ℚ C s) F] [IsScalarTower ℚ (K3Ring ℚ C s) F]
    (dk du du' dv dv' : F) {hd1 hd2 hd3} :
    k3Derivation (C := C) (s := s) dk du du' dv dv' hd1 hd2 hd3 vCoord = dv := by
  let mk : MvPolynomial (Fin 5) ℚ →ₐ[ℚ] K3Ring ℚ C s := Ideal.Quotient.mkₐ ℚ (k3Ideal ℚ C s)
  let : Algebra (MvPolynomial (Fin 5) ℚ) F :=
    ((algebraMap (K3Ring ℚ C s) F).comp mk.toRingHom).toAlgebra
  have : IsScalarTower ℚ (MvPolynomial (Fin 5) ℚ) F :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun q => by
      change algebraMap ℚ F q = algebraMap (K3Ring ℚ C s) F (mk (MvPolynomial.C q))
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← IsScalarTower.algebraMap_apply])
  change (MvPolynomial.mkDerivation ℚ ![dk, du, du', dv, dv']) (MvPolynomial.X 3) = dv
  rw [MvPolynomial.mkDerivation_X]; rfl

/-- `kCoord ≠ 0` in `K3Ring ℚ C s` (for any `C, s`). -/
lemma kCoord_ne_zero (C : ℕ) (s : ℤ) : (kCoord : K3Ring ℚ C s) ≠ 0 := by
  intro hk0
  -- If `kCoord = 0`, then `u - u⁻¹ - s (v - v⁻¹) - 5 C = 0` in `K3Ring ℚ C s`,
  -- contradicting the `(1, 1)` evaluation? Wait: use `k3Eval` into `ℚ` at `u = 1, v = 1`?
  -- Wait: `5 k² = 0 - 0 - 5 C = -5 C` has a root in `ℂ` with `k ≠ 0` (when `C ≥ 1`), or
  -- even simpler: `k = 1, u = 2, v = ...` — use `k3Ring_isDomain`? Even simpler:
  -- evaluate in `ℂ` at `u = 1, v = 1, k = √(-C)` (or `u = 2, v = 1, k = √((3/2 - 5 C)/5)`).
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.C (5 : ℂ) * Polynomial.X ^ 2 -
      Polynomial.C ((3 : ℂ) / 2 - 5 * (C : ℂ))) (by
    rw [Polynomial.degree_eq_natDegree (by
      intro h; have := congrArg (fun f : Polynomial ℂ => f.coeff 2) h; norm_num at this)]
    have hdeg : (Polynomial.C (5 : ℂ) * Polynomial.X ^ 2 -
        Polynomial.C ((3 : ℂ) / 2 - 5 * (C : ℂ))).natDegree = 2 := by compute_degree!
    rw [hdeg]; decide)
  have hz_eq : 5 * z ^ 2 - 2 + (2 : ℂ)⁻¹ + (s : ℂ) * (1 - 1) + 5 * (C : ℂ) = 0 := by
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at hz
    linear_combination hz
  let ev : K3Ring ℚ C s →ₐ[ℚ] ℂ :=
    k3Eval z (2 : ℂ) (2 : ℂ)⁻¹ (1 : ℂ) (1 : ℂ) (by norm_num) (by norm_num) hz_eq
  have hz0 : z = 0 := by
    have := congrArg ev hk0
    simpa [ev] using this
  rw [hz0] at hz_eq
  have h1 : (5 * (C : ℂ) - 3 / 2) = 0 := by linear_combination hz_eq
  have hC_rat : (5 * (C : ℚ) - 3 / 2 : ℚ) = 0 := by
    have h2 : ((5 * (C : ℚ) - 3 / 2 : ℚ) : ℂ) = 0 := by push_cast; exact h1
    exact_mod_cast h2
  have h10C : (10 * C : ℤ) = 3 := by
    have : (10 * (C : ℚ) : ℚ) = 3 := by linarith
    exact_mod_cast this
  omega

set_option maxHeartbeats 800000 in
/-- Over any resolution `f : V ⟶ k3X C s`, `V.Fn` is a fraction field of `K3Ring ℚ C s`
and `{D u, D v}` is a `V.Fn`-basis of `Ω[V.Fn⁄ℚ]`, so `f ≫ k3Pi C s` has relative dimension `2`. -/
private lemma resolution_fn_setup {C : ℕ} {s : ℤ}
    {V : Scheme.{0}} {f : V ⟶ k3X C s} (hf : Resolves (k3Pi C s) (k3D C s) f) :
    letI := hf.integral
    letI := (f ≫ k3Pi C s).spFn.toAlgebra
    ∃ (toVFn : K3Ring ℚ C s →+* V.Fn),
      (∀ q : ℚ, toVFn (algebraMap ℚ (K3Ring ℚ C s) q) = (f ≫ k3Pi C s).spFn q) ∧
      (letI := toVFn.toAlgebra; IsFractionRing (K3Ring ℚ C s) V.Fn) ∧
      SmoothN (f ≫ k3Pi C s) 2 ∧
      (let u := toVFn uCoord; let v := toVFn vCoord
       ∀ h2 : SmoothN (f ≫ k3Pi C s) 2, h2.genericVolume ![u, v] ≠ 0) := by
  let : IsIntegral V := hf.integral
  let : Smooth (f ≫ k3Pi C s) := hf.snc.smooth
  let : Algebra ℚ V.Fn := (f ≫ k3Pi C s).spFn.toAlgebra
  have : IsDomain (K3Ring ℚ C s) := k3Ring_isDomain (K := ℚ) C s
  have : IsDominant f := hf.birat.isDominant
  have hBirat_open : OAI.NumberTheory.Vojta.Geometry.Birat (k3Open C s) :=
    OAI.NumberTheory.Vojta.Geometry.Birat.of_isOpenImmersion (k3Open C s)
  let eOpen : (k3X C s).Fn ≃+* (k3Aff C s).Fn :=
    RingEquiv.ofBijective (k3Open C s).mapFn hBirat_open.bijective_mapFn
  let eF : (k3X C s).Fn ≃+* V.Fn :=
    RingEquiv.ofBijective f.mapFn hf.birat.bijective_mapFn
  let eFn : (k3Aff C s).Fn ≃+* V.Fn := eOpen.symm.trans eF
  let toAffFn : K3Ring ℚ C s →+* (k3Aff C s).Fn := Scheme.Hom.spFn (𝟙 (k3Aff C s))
  let toVFn : K3Ring ℚ C s →+* V.Fn := eFn.toRingHom.comp toAffFn
  have hcompat : ∀ q : ℚ, toVFn (algebraMap ℚ (K3Ring ℚ C s) q) = (f ≫ k3Pi C s).spFn q := by
    intro q
    have h1 : toAffFn (algebraMap ℚ (K3Ring ℚ C s) q) = (k3Open C s).mapFn ((k3Pi C s).spFn q) := by
      dsimp only [toAffFn]
      rw [← Scheme.Hom.spFn_comp_map (𝟙 (k3Aff C s)) (algebraMap ℚ (K3Ring ℚ C s)) q,
        Category.id_comp]
      change (k3AffPi C s).spFn q = _
      rw [← k3Open_comp_pi, Scheme.Hom.spFn_comp]
    change eF (eOpen.symm (toAffFn (algebraMap ℚ (K3Ring ℚ C s) q))) = _
    rw [h1]
    have h2 : eOpen.symm ((k3Open C s).mapFn ((k3Pi C s).spFn q)) = (k3Pi C s).spFn q :=
      eOpen.symm_apply_apply _
    rw [h2]
    exact (f.spFn_comp (k3Pi C s) q).symm
  -- Show `IsFractionRing (K3Ring ℚ C s) (k3Aff C s).Fn` via `functionField_isFractionRing_of_isAffineOpen`
  have hfracAff : letI := toAffFn.toAlgebra; IsFractionRing (K3Ring ℚ C s) (k3Aff C s).Fn := by
    have : Nonempty (⊤ : (k3Aff C s).Opens) := ⟨⟨genericPoint (k3Aff C s), trivial⟩⟩
    let : Algebra Γ(k3Aff C s, ⊤) (k3Aff C s).Fn :=
      inferInstanceAs (Algebra Γ(k3Aff C s, ⊤) (k3Aff C s).functionField)
    have : IsFractionRing Γ(k3Aff C s, ⊤) (k3Aff C s).Fn :=
      functionField_isFractionRing_of_isAffineOpen (k3Aff C s) ⊤ (isAffineOpen_top _)
    let : Algebra (K3Ring ℚ C s) (k3Aff C s).Fn := toAffFn.toAlgebra
    refine IsFractionRing.of_ringEquiv_left (Sp.global (R := K3Ring ℚ C s)) (fun r => ?_)
    change toAffFn r = ((k3Aff C s).germToFunctionField ⊤).hom (Sp.global r)
    have hx : genericPoint (k3Aff C s) ∈ (⊤ : (k3Aff C s).Opens) := trivial
    rw [← (k3Aff C s).algebraMap_germ_eq_germToFunctionField hx (Sp.global r)]
    let idAff : k3Aff C s ⟶ Sp (K3Ring ℚ C s) := 𝟙 (k3Aff C s)
    change idAff.spFn r =
      (k3Aff C s).toFn (genericPoint _) ((k3Aff C s).germOs ⊤ (genericPoint _) hx (Sp.global r))
    rw [← idAff.toFn_spOs (genericPoint _), Scheme.Hom.spOs_apply,
      Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply, Sp.raw_eq_germ]
    erw [Scheme.Hom.mapOs_germOs]
    congr 1
  have hfracV : letI := toVFn.toAlgebra; IsFractionRing (K3Ring ℚ C s) V.Fn := by
    let : Algebra (K3Ring ℚ C s) (k3Aff C s).Fn := toAffFn.toAlgebra
    let : Algebra (K3Ring ℚ C s) V.Fn := toVFn.toAlgebra
    have : IsFractionRing (K3Ring ℚ C s) (k3Aff C s).Fn := hfracAff
    let eAlg : (k3Aff C s).Fn ≃ₐ[K3Ring ℚ C s] V.Fn :=
      { eFn with commutes' := fun _ => rfl }
    exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors (K3Ring ℚ C s)) eAlg
  -- Build a `V.Fn`-basis `![D u, D v]` of `Ω[V.Fn⁄ℚ]`
  let : Algebra (K3Ring ℚ C s) V.Fn := toVFn.toAlgebra
  have : IsScalarTower ℚ (K3Ring ℚ C s) V.Fn :=
    ⟨fun q a x => by
      have hqa : q • a = algebraMap ℚ (K3Ring ℚ C s) q * a := Algebra.smul_def q a
      change toVFn (q • a) * x = (f ≫ k3Pi C s).spFn q * (toVFn a * x)
      rw [hqa, map_mul, hcompat q, mul_assoc]⟩
  have : IsFractionRing (K3Ring ℚ C s) V.Fn := hfracV
  have : CharZero V.Fn := charZero_of_injective_algebraMap (algebraMap ℚ V.Fn).injective
  let kF : V.Fn := toVFn kCoord
  let uF : V.Fn := toVFn uCoord
  let uF' : V.Fn := toVFn uInvCoord
  let vF : V.Fn := toVFn vCoord
  let vF' : V.Fn := toVFn vInvCoord
  have hk_ne : kF ≠ 0 := by
    intro h
    exact kCoord_ne_zero C s (IsFractionRing.injective (K3Ring ℚ C s) V.Fn
      (h.trans (map_zero (algebraMap (K3Ring ℚ C s) V.Fn)).symm))
  have hu_mul : uF * uF' = 1 := by rw [← map_mul, uCoord_mul_uInvCoord, map_one]
  have hv_mul : vF * vF' = 1 := by rw [← map_mul, vCoord_mul_vInvCoord, map_one]
  have hu_ne : uF ≠ 0 := fun h => zero_ne_one (by rw [h, zero_mul] at hu_mul; exact hu_mul)
  have hv_ne : vF ≠ 0 := fun h => zero_ne_one (by rw [h, zero_mul] at hv_mul; exact hv_mul)
  have h10k_ne : (10 : V.Fn) * kF ≠ 0 := mul_ne_zero (by norm_num) hk_ne
  -- Explicit `ℚ`-derivations `duF` and `dvF` on `V.Fn`
  let duA : Derivation ℚ (K3Ring ℚ C s) V.Fn :=
    k3Derivation ((1 + uF' ^ 2) / (10 * kF)) 1 (-uF' ^ 2) 0 0
      (by linear_combination -uF' * hu_mul)
      (by ring)
      (by change 10 * kF * ((1 + uF' ^ 2) / (10 * kF)) - 1 + -uF' ^ 2 + (s : V.Fn) * (0 - 0) = 0
          rw [mul_div_cancel₀ _ h10k_ne]; ring)
  let dvA : Derivation ℚ (K3Ring ℚ C s) V.Fn :=
    k3Derivation (-(s : V.Fn) * (1 + vF' ^ 2) / (10 * kF)) 0 0 1 (-vF' ^ 2)
      (by ring)
      (by linear_combination -vF' * hv_mul)
      (by change 10 * kF * (-(s : V.Fn) * (1 + vF' ^ 2) / (10 * kF)) - 0 + 0 + (s : V.Fn) * (1 - -vF' ^ 2) = 0
          rw [mul_div_cancel₀ _ h10k_ne]; ring)
  let duF : Derivation ℚ V.Fn V.Fn := liftDerivationToFrac duA
  let dvF : Derivation ℚ V.Fn V.Fn := liftDerivationToFrac dvA
  have hduF_u : duF uF = 1 := (liftDerivationToFrac_apply duA uCoord).trans (k3Derivation_u ..)
  have hduF_v : duF vF = 0 := (liftDerivationToFrac_apply duA vCoord).trans (k3Derivation_v ..)
  have hdvF_u : dvF uF = 0 := (liftDerivationToFrac_apply dvA uCoord).trans (k3Derivation_u ..)
  have hdvF_v : dvF vF = 1 := (liftDerivationToFrac_apply dvA vCoord).trans (k3Derivation_v ..)
  let Dq := KaehlerDifferential.D ℚ V.Fn
  have hli : LinearIndependent V.Fn ![Dq uF, Dq vF] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := congrArg duF.liftKaehlerDifferential hc
    have h2 := congrArg dvF.liftKaehlerDifferential hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      map_zero, Dq, Derivation.liftKaehlerDifferential_comp_D, hduF_u, hduF_v,
      hdvF_u, hdvF_v, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    fin_cases i
    · exact h1
    · exact h2
  have hspan : Submodule.span V.Fn (Set.range ![Dq uF, Dq vF]) = ⊤ := by
    let S : Submodule V.Fn Ω[V.Fn⁄ℚ] := Submodule.span V.Fn (Set.range ![Dq uF, Dq vF])
    have hu_mem : Dq uF ∈ S := Submodule.subset_span ⟨0, rfl⟩
    have hv_mem : Dq vF ∈ S := Submodule.subset_span ⟨1, rfl⟩
    have hu'_mem : Dq uF' ∈ S := by
      have h := congrArg Dq hu_mul
      rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h
      have h' : Dq uF' = (-uF' ^ 2) • Dq uF := by
        calc Dq uF' = uF' • (uF • Dq uF') := by rw [smul_smul, mul_comm uF', hu_mul, one_smul]
          _ = uF' • (-(uF' • Dq uF)) := by rw [eq_neg_of_add_eq_zero_left h]
          _ = (-uF' ^ 2) • Dq uF := by rw [smul_neg, smul_smul, neg_smul, sq]
      rw [h']; exact S.smul_mem _ hu_mem
    have hv'_mem : Dq vF' ∈ S := by
      have h := congrArg Dq hv_mul
      rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h
      have h' : Dq vF' = (-vF' ^ 2) • Dq vF := by
        calc Dq vF' = vF' • (vF • Dq vF') := by rw [smul_smul, mul_comm vF', hv_mul, one_smul]
          _ = vF' • (-(vF' • Dq vF)) := by rw [eq_neg_of_add_eq_zero_left h]
          _ = (-vF' ^ 2) • Dq vF := by rw [smul_neg, smul_smul, neg_smul, sq]
      rw [h']; exact S.smul_mem _ hv_mem
    have hk_mem : Dq kF ∈ S := by
      have hrel := congrArg toVFn (k3Ring_eq (B := ℚ) (C := C) (s := s))
      simp only [map_zero, map_add, map_sub, map_mul, map_pow, map_ofNat, map_intCast, map_natCast] at hrel
      have hD5 : Dq (5 : V.Fn) = 0 := by
        rw [← map_ofNat (algebraMap ℚ V.Fn) 5]; exact Derivation.map_algebraMap Dq 5
      have hDs : Dq (s : V.Fn) = 0 := by
        rw [← map_intCast (algebraMap ℚ V.Fn) s]; exact Derivation.map_algebraMap Dq (s : ℚ)
      have hDC : Dq (C : V.Fn) = 0 := by
        rw [← map_natCast (algebraMap ℚ V.Fn) C]; exact Derivation.map_algebraMap Dq (C : ℚ)
      have hd := congrArg Dq hrel
      simp only [map_zero, map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
        hD5, hDs, hDC, smul_zero, add_zero] at hd
      have h10 : (10 * kF) • Dq kF = Dq uF - Dq uF' - (s : V.Fn) • (Dq vF - Dq vF') := by
        have hcoeff : (5 : V.Fn) • ((2 : ℕ) • (kF • Dq kF)) = (10 * kF) • Dq kF := by
          rw [← Nat.cast_smul_eq_nsmul V.Fn, smul_smul, smul_smul]; congr 1; norm_num
        have hd' : (5 : V.Fn) • ((2 : ℕ) • (kF • Dq kF)) - Dq uF + Dq uF' +
            (s : V.Fn) • (Dq vF - Dq vF') = 0 := by
          simpa only [show toVFn kCoord = kF from rfl, show toVFn uCoord = uF from rfl,
            show toVFn uInvCoord = uF' from rfl, show toVFn vCoord = vF from rfl,
            show toVFn vInvCoord = vF' from rfl, Nat.reduceSub, pow_one] using hd
        rw [← hcoeff]
        exact eq_sub_of_add_eq (by
          rw [← sub_eq_zero]
          calc (5 : V.Fn) • ((2 : ℕ) • (kF • Dq kF)) + (s : V.Fn) • (Dq vF - Dq vF') - (Dq uF - Dq uF')
              = (5 : V.Fn) • ((2 : ℕ) • (kF • Dq kF)) - Dq uF + Dq uF' + (s : V.Fn) • (Dq vF - Dq vF') := by abel
            _ = 0 := hd')
      have hsol : Dq kF = (10 * kF)⁻¹ • (Dq uF - Dq uF' - (s : V.Fn) • (Dq vF - Dq vF')) := by
        rw [← h10, smul_smul, inv_mul_cancel₀ h10k_ne, one_smul]
      rw [hsol]
      exact S.smul_mem _ (S.sub_mem (S.sub_mem hu_mem hu'_mem) (S.smul_mem _ (S.sub_mem hv_mem hv'_mem)))
    have hA_mem : ∀ a : K3Ring ℚ C s, Dq (toVFn a) ∈ S := by
      intro a
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      induction p using MvPolynomial.induction_on with
      | C q =>
        have : toVFn (Ideal.Quotient.mk (k3Ideal ℚ C s) (MvPolynomial.C q)) = algebraMap ℚ V.Fn q :=
          hcompat q
        rw [this, Derivation.map_algebraMap]
        exact S.zero_mem
      | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add]; exact S.add_mem ih₁ ih₂
      | mul_X p idx ih =>
        rw [map_mul, map_mul, Derivation.leibniz]
        refine S.add_mem (S.smul_mem _ ?_) (S.smul_mem _ ih)
        match idx with
        | ⟨0, _⟩ => exact hk_mem
        | ⟨1, _⟩ => exact hu_mem
        | ⟨2, _⟩ => exact hu'_mem
        | ⟨3, _⟩ => exact hv_mem
        | ⟨4, _⟩ => exact hv'_mem
    have hF_mem : ∀ x : V.Fn, Dq x ∈ S := by
      intro x
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := K3Ring ℚ C s) x
      have hb_ne : algebraMap (K3Ring ℚ C s) V.Fn b ≠ 0 := by
        intro h; exact mem_nonZeroDivisors_iff_ne_zero.mp hb
          (IsFractionRing.injective (K3Ring ℚ C s) V.Fn (by rw [h, map_zero]))
      have hmul_eq : (algebraMap (K3Ring ℚ C s) V.Fn a / algebraMap (K3Ring ℚ C s) V.Fn b) *
          algebraMap (K3Ring ℚ C s) V.Fn b = algebraMap (K3Ring ℚ C s) V.Fn a :=
        div_mul_cancel₀ _ hb_ne
      have hd := congrArg Dq hmul_eq
      rw [Derivation.leibniz] at hd
      have hsol : Dq (algebraMap (K3Ring ℚ C s) V.Fn a / algebraMap (K3Ring ℚ C s) V.Fn b) =
          (algebraMap (K3Ring ℚ C s) V.Fn b)⁻¹ • (Dq (algebraMap (K3Ring ℚ C s) V.Fn a) -
            (algebraMap (K3Ring ℚ C s) V.Fn a / algebraMap (K3Ring ℚ C s) V.Fn b) •
              Dq (algebraMap (K3Ring ℚ C s) V.Fn b)) := by
        have h1 : (algebraMap (K3Ring ℚ C s) V.Fn b) •
            Dq (algebraMap (K3Ring ℚ C s) V.Fn a / algebraMap (K3Ring ℚ C s) V.Fn b) =
            Dq (algebraMap (K3Ring ℚ C s) V.Fn a) -
              (algebraMap (K3Ring ℚ C s) V.Fn a / algebraMap (K3Ring ℚ C s) V.Fn b) •
                Dq (algebraMap (K3Ring ℚ C s) V.Fn b) :=
          eq_sub_of_add_eq' hd
        rw [← h1, smul_smul, inv_mul_cancel₀ hb_ne, one_smul]
      rw [hsol]
      exact S.smul_mem _ (S.sub_mem (hA_mem a) (S.smul_mem _ (hA_mem b)))
    rw [eq_top_iff]
    intro ω _
    refine Submodule.span_induction ?_ S.zero_mem (fun _ _ _ _ => S.add_mem)
      (fun r _ _ h => S.smul_mem r h) (show ω ∈ Submodule.span V.Fn (Set.range Dq) by
        rw [KaehlerDifferential.span_range_derivation]; trivial)
    rintro _ ⟨x, rfl⟩
    exact hF_mem x
  let b0 : Module.Basis (Fin 2) V.Fn Ω[V.Fn⁄ℚ] := Module.Basis.mk hli hspan.ge
  obtain ⟨n, hn⟩ := constRdim (f ≫ k3Pi C s)
  have hSn : SmoothN (f ≫ k3Pi C s) n := ⟨inferInstance, hn⟩
  obtain ⟨b, _, _, _⟩ := hSn.genericVolume_det
  have hn2 : n = 2 := by
    have h1 := Module.finrank_eq_card_basis b
    have h2 := Module.finrank_eq_card_basis b0
    simp only [Fintype.card_fin] at h1 h2
    omega
  subst hn2
  refine ⟨toVFn, hcompat, hfracV, hSn, fun h2 => ?_⟩
  obtain ⟨b', c', hc', hdet⟩ := h2.genericVolume_det
  rw [hdet]
  have hcomp_eq : (KaehlerDifferential.D ℚ V.Fn ∘ ![uF, vF]) = ⇑b0 := by
    ext i; fin_cases i <;> simp [b0, Dq]
  rw [hcomp_eq]
  have hdet_ne : b'.det ⇑b0 ≠ 0 := by
    intro h0
    have hsmul := DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b' b0.det) ⇑b0
    rw [Module.Basis.det_self, AlternatingMap.smul_apply, h0, smul_zero] at hsmul
    exact one_ne_zero hsmul
  exact mul_ne_zero hc'.ne_zero hdet_ne

/-- The canonical bundle of any projective resolution `f : V ⟶ k3X C s` is effective:
the single rational 2-form `ω₀ = (k u v)⁻¹ du ∧ dv` is nonzero and regular at every DVR stalk. -/
theorem k3Resolution_canonical_eff {C : ℕ} {s : ℤ} (hC : 1 ≤ C) (hs : s = 1 ∨ s = -1)
    {V : Scheme.{0}} {f : V ⟶ k3X C s} (hf : Resolves (k3Pi C s) (k3D C s) f) :
    Eff (canonical (f ≫ k3Pi C s)) := by
  let : IsIntegral V := hf.integral
  let : Smooth (f ≫ k3Pi C s) := hf.snc.smooth
  let πV := f ≫ k3Pi C s
  let : Algebra ℚ V.Fn := πV.spFn.toAlgebra
  have : CharZero V.Fn := charZero_of_injective_algebraMap (algebraMap ℚ V.Fn).injective
  obtain ⟨toVFn, hcompat, hfracV, h2, hvol_ne⟩ := resolution_fn_setup hf
  obtain ⟨b, cVol, hcVol, hgen⟩ := h2.genericVolume_det
  let detFn : V.Fn → V.Fn → V.Fn := fun g₁ g₂ => h2.genericVolume ![g₁, g₂]
  have hdet_eq (g₁ g₂ : V.Fn) :
      detFn g₁ g₂ = cVol * b.det ![KaehlerDifferential.D ℚ V.Fn g₁, KaehlerDifferential.D ℚ V.Fn g₂] := by
    dsimp only [detFn]
    rw [hgen]
    congr 2
    ext i; fin_cases i <;> rfl
  have hupd0 (x y z : Ω[V.Fn⁄ℚ]) : Function.update ![x, y] 0 z = ![z, y] := by
    funext i; fin_cases i <;> rfl
  have hdet_self (g : V.Fn) : detFn g g = 0 := by
    rw [hdet_eq]
    have h0 : b.det ![KaehlerDifferential.D ℚ V.Fn g, KaehlerDifferential.D ℚ V.Fn g] = 0 :=
      b.det.map_eq_zero_of_eq (i := 0) (j := 1) _ rfl (by decide)
    rw [h0, mul_zero]
  have hdet_swap (g₁ g₂ : V.Fn) : detFn g₁ g₂ = -detFn g₂ g₁ := by
    rw [hdet_eq, hdet_eq]
    have hsw : b.det ![KaehlerDifferential.D ℚ V.Fn g₁, KaehlerDifferential.D ℚ V.Fn g₂] =
        -b.det ![KaehlerDifferential.D ℚ V.Fn g₂, KaehlerDifferential.D ℚ V.Fn g₁] := by
      have := b.det.map_swap (i := (0 : Fin 2)) (j := (1 : Fin 2))
        ![KaehlerDifferential.D ℚ V.Fn g₂, KaehlerDifferential.D ℚ V.Fn g₁] (by decide)
      convert this using 2
      funext i; fin_cases i <;> rfl
    rw [hsw, mul_neg]
  have hdet_add_left (g₁ g₂ h : V.Fn) : detFn (g₁ + g₂) h = detFn g₁ h + detFn g₂ h := by
    rw [hdet_eq, hdet_eq, hdet_eq, map_add, ← mul_add]
    congr 1
    have := b.det.map_update_add ![KaehlerDifferential.D ℚ V.Fn g₁, KaehlerDifferential.D ℚ V.Fn h]
      0 (KaehlerDifferential.D ℚ V.Fn g₁) (KaehlerDifferential.D ℚ V.Fn g₂)
    simpa only [hupd0] using this
  have hdet_sub_left (g₁ g₂ h : V.Fn) : detFn (g₁ - g₂) h = detFn g₁ h - detFn g₂ h := by
    rw [hdet_eq, hdet_eq, hdet_eq, map_sub, ← mul_sub]
    congr 1
    have := b.det.map_update_sub ![KaehlerDifferential.D ℚ V.Fn g₁, KaehlerDifferential.D ℚ V.Fn h]
      0 (KaehlerDifferential.D ℚ V.Fn g₁) (KaehlerDifferential.D ℚ V.Fn g₂)
    simpa only [hupd0] using this
  have hdet_smul_left (a : V.Fn) (g h : V.Fn) :
      cVol * b.det ![a • KaehlerDifferential.D ℚ V.Fn g, KaehlerDifferential.D ℚ V.Fn h] =
        a * detFn g h := by
    rw [hdet_eq]
    have := b.det.map_update_smul ![KaehlerDifferential.D ℚ V.Fn g, KaehlerDifferential.D ℚ V.Fn h]
      0 a (KaehlerDifferential.D ℚ V.Fn g)
    have h1 : b.det ![a • KaehlerDifferential.D ℚ V.Fn g, KaehlerDifferential.D ℚ V.Fn h] =
        a * b.det ![KaehlerDifferential.D ℚ V.Fn g, KaehlerDifferential.D ℚ V.Fn h] := by
      simpa only [hupd0, smul_eq_mul] using this
    rw [h1]; ring
  have hdet_mul_left (g₁ g₂ h : V.Fn) : detFn (g₁ * g₂) h = g₁ * detFn g₂ h + g₂ * detFn g₁ h := by
    rw [hdet_eq, Derivation.leibniz]
    have hadd := b.det.map_update_add ![KaehlerDifferential.D ℚ V.Fn g₁, KaehlerDifferential.D ℚ V.Fn h]
      0 (g₁ • KaehlerDifferential.D ℚ V.Fn g₂) (g₂ • KaehlerDifferential.D ℚ V.Fn g₁)
    have h1 : b.det ![g₁ • KaehlerDifferential.D ℚ V.Fn g₂ + g₂ • KaehlerDifferential.D ℚ V.Fn g₁,
        KaehlerDifferential.D ℚ V.Fn h] =
        b.det ![g₁ • KaehlerDifferential.D ℚ V.Fn g₂, KaehlerDifferential.D ℚ V.Fn h] +
        b.det ![g₂ • KaehlerDifferential.D ℚ V.Fn g₁, KaehlerDifferential.D ℚ V.Fn h] := by
      simpa only [hupd0] using hadd
    rw [h1, mul_add, hdet_smul_left, hdet_smul_left]
  have hdet_mul_right (g h₁ h₂ : V.Fn) : detFn g (h₁ * h₂) = h₁ * detFn g h₂ + h₂ * detFn g h₁ := by
    rw [hdet_swap, hdet_mul_left, hdet_swap h₂ g, hdet_swap h₁ g]; ring
  have hdet_const_left (q : ℚ) (h : V.Fn) : detFn (algebraMap ℚ V.Fn q) h = 0 := by
    rw [hdet_eq, Derivation.map_algebraMap]
    have h0 : b.det ![0, KaehlerDifferential.D ℚ V.Fn h] = 0 := by
      simpa only [hupd0] using
        b.det.map_update_zero ![KaehlerDifferential.D ℚ V.Fn h, KaehlerDifferential.D ℚ V.Fn h] 0
    rw [h0, mul_zero]
  have hdet_inv_left (g h : V.Fn) (hg : g ≠ 0) : detFn g⁻¹ h = -(g ^ 2)⁻¹ * detFn g h := by
    have h1 : detFn (g * g⁻¹) h = 0 := by
      rw [mul_inv_cancel₀ hg, ← map_one (algebraMap ℚ V.Fn)]; exact hdet_const_left 1 h
    rw [hdet_mul_left] at h1
    have h2 : g * detFn g⁻¹ h = -g⁻¹ * detFn g h := by linear_combination h1
    calc detFn g⁻¹ h = g⁻¹ * (g * detFn g⁻¹ h) := by rw [← mul_assoc, inv_mul_cancel₀ hg, one_mul]
      _ = g⁻¹ * (-g⁻¹ * detFn g h) := by rw [h2]
      _ = -(g ^ 2)⁻¹ * detFn g h := by rw [sq, mul_inv]; ring
  have hdet_pow_left (g h : V.Fn) : ∀ n : ℕ, detFn (g ^ n) h = (n : V.Fn) * g ^ (n - 1) * detFn g h := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, ← map_one (algebraMap ℚ V.Fn), hdet_const_left]; simp
    | succ n ih =>
      rw [pow_succ, hdet_mul_left, ih]
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        have : g ^ (m + 1) = g ^ m * g := pow_succ g m
        rw [this]; ring
  have hdet_zpow_left (g h : V.Fn) (hg : g ≠ 0) (m : ℤ) :
      detFn (g ^ m) h = (m : V.Fn) * g ^ (m - 1) * detFn g h := by
    cases m with
    | ofNat n =>
      change detFn (g ^ (n : ℤ)) h = ((n : ℤ) : V.Fn) * g ^ ((n : ℤ) - 1) * detFn g h
      rw [zpow_natCast, Int.cast_natCast, hdet_pow_left]
      cases n with
      | zero => simp
      | succ k =>
        rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, zpow_natCast]
        simp
    | negSucc n =>
      rw [zpow_negSucc, hdet_inv_left _ _ (pow_ne_zero _ hg), hdet_pow_left]
      have h1 : ((g ^ (n + 1)) ^ 2)⁻¹ * (g ^ n) = g ^ (Int.negSucc n - 1) := by
        rw [← pow_mul, ← zpow_natCast, ← zpow_neg, ← zpow_natCast, ← zpow_add₀ hg]
        congr 1; omega
      calc -((g ^ (n + 1)) ^ 2)⁻¹ * (((n + 1 : ℕ) : V.Fn) * g ^ n * detFn g h)
          = -(((n + 1 : ℕ) : V.Fn)) * (((g ^ (n + 1)) ^ 2)⁻¹ * g ^ n) * detFn g h := by ring
        _ = (Int.negSucc n : V.Fn) * g ^ (Int.negSucc n - 1) * detFn g h := by
            rw [h1, Int.cast_negSucc]
  have hdet_zpow_mul (t α β : V.Fn) (ht : t ≠ 0) (m n : ℤ) :
      detFn (t ^ m * α) (t ^ n * β) =
        t ^ (m + n - 1) * ((m : V.Fn) * α * detFn t β - (n : V.Fn) * β * detFn t α +
          t * detFn α β) := by
    have hA : detFn α (t ^ n) = -((n : V.Fn) * t ^ (n - 1) * detFn t α) := by
      rw [hdet_swap α (t ^ n), hdet_zpow_left t α ht n]
    have hB : detFn (t ^ m) (t ^ n) = 0 := by
      rw [hdet_zpow_left t (t ^ n) ht m, hdet_swap t (t ^ n), hdet_zpow_left t t ht n,
        hdet_self t, mul_zero, neg_zero, mul_zero]
    have hC' : detFn (t ^ m) β = (m : V.Fn) * t ^ (m - 1) * detFn t β :=
      hdet_zpow_left t β ht m
    rw [hdet_mul_left, hdet_mul_right, hdet_mul_right, hA, hB, hC']
    have hp1 : t ^ m * t ^ (n - 1) = t ^ (m + n - 1) := by
      rw [← zpow_add₀ ht]; congr 1; omega
    have hp2 : t ^ n * t ^ (m - 1) = t ^ (m + n - 1) := by
      rw [← zpow_add₀ ht]; congr 1; omega
    have hp3 : t ^ m * t ^ n = t ^ (m + n - 1) * t := by
      rw [← zpow_add₀ ht, ← zpow_add_one₀ ht]; congr 1; omega
    calc t ^ m * (t ^ n * detFn α β + β * -((n : V.Fn) * t ^ (n - 1) * detFn t α)) +
          α * (t ^ n * ((m : V.Fn) * t ^ (m - 1) * detFn t β) + β * 0)
        = (t ^ m * t ^ n) * detFn α β - (t ^ m * t ^ (n - 1)) * ((n : V.Fn) * β * detFn t α) +
          (t ^ n * t ^ (m - 1)) * ((m : V.Fn) * α * detFn t β) := by ring
      _ = t ^ (m + n - 1) * ((m : V.Fn) * α * detFn t β - (n : V.Fn) * β * detFn t α +
            t * detFn α β) := by rw [hp1, hp2, hp3]; ring
  -- Key regularity lemma: `detFn g₁ g₂` is regular at `x` whenever `g₁, g₂ ∈ V.fnLocal x`
  have hreg_det (x : V) {g₁ g₂ : V.Fn} (hg₁ : g₁ ∈ V.fnLocal x) (hg₂ : g₂ ∈ V.fnLocal x) :
      (canonical πV).Regular x (detFn g₁ g₂) := by
    obtain ⟨a₁, ha₁⟩ := hg₁
    obtain ⟨a₂, ha₂⟩ := hg₂
    obtain ⟨s₁, hs₁, he₁⟩ := V.exists_regAt a₁
    obtain ⟨s₂, hs₂, he₂⟩ := V.exists_regAt a₂
    let v : V.Raw := fun y => h2.volume y ![s₁ y, s₂ y]
    have hv : (canonical πV).RegAt x v := by
      refine h2.cot.regAt_volume (t := fun i y => cotangent.dx πV y ((![s₁, s₂] i) y)) (fun i => ?_)
      fin_cases i
      · exact cotangent.regAt_dx πV hs₁
      · exact cotangent.regAt_dx πV hs₂
    have hatGen : V.atGen v = detFn g₁ g₂ := by
      change h2.genericVolume ![V.atGen s₁, V.atGen s₂] = h2.genericVolume ![g₁, g₂]
      congr 1; funext i; fin_cases i
      · change V.atGen s₁ = g₁; rw [← hs₁.toFn, he₁, ha₁]
      · change V.atGen s₂ = g₂; rw [← hs₂.toFn, he₂, ha₂]
    rw [← hatGen]
    exact hv.regular
  -- Define `k, u, u', v, v'` and the rational 2-form `ω₀ = (k u v)⁻¹ detFn u v`
  let k : V.Fn := toVFn kCoord
  let u : V.Fn := toVFn uCoord
  let u' : V.Fn := toVFn uInvCoord
  let v : V.Fn := toVFn vCoord
  let v' : V.Fn := toVFn vInvCoord
  have hu_mul : u * u' = 1 := by rw [← map_mul, uCoord_mul_uInvCoord, map_one]
  have hv_mul : v * v' = 1 := by rw [← map_mul, vCoord_mul_vInvCoord, map_one]
  have hu_ne : u ≠ 0 := fun h => zero_ne_one (by rw [h, zero_mul] at hu_mul; exact hu_mul)
  have hv_ne : v ≠ 0 := fun h => zero_ne_one (by rw [h, zero_mul] at hv_mul; exact hv_mul)
  have hu'_eq : u' = u⁻¹ := inv_eq_of_mul_eq_one_right hu_mul |>.symm
  have hv'_eq : v' = v⁻¹ := inv_eq_of_mul_eq_one_right hv_mul |>.symm
  have hk_ne : k ≠ 0 := by
    let : Algebra (K3Ring ℚ C s) V.Fn := toVFn.toAlgebra
    have : IsFractionRing (K3Ring ℚ C s) V.Fn := hfracV
    intro h; exact kCoord_ne_zero C s (IsFractionRing.injective (K3Ring ℚ C s) V.Fn (by
      change toVFn kCoord = toVFn 0; rw [map_zero]; exact h))
  have hrel : 5 * k ^ 2 - u + u⁻¹ + (s : V.Fn) * (v - v⁻¹) + 5 * (C : V.Fn) = 0 := by
    have h := congrArg toVFn (k3Ring_eq (B := ℚ) (C := C) (s := s))
    simpa only [map_zero, map_add, map_sub, map_mul, map_pow, map_ofNat, map_intCast, map_natCast,
      show toVFn kCoord = k from rfl, show toVFn uCoord = u from rfl,
      show toVFn uInvCoord = u⁻¹ from hu'_eq, show toVFn vCoord = v from rfl,
      show toVFn vInvCoord = v⁻¹ from hv'_eq] using h
  -- Differentiate `hrel` with `detFn · u` and `detFn · v`
  have hform_v : (u + u⁻¹) * (k * u * v)⁻¹ * detFn u v = 10 * v⁻¹ * detFn k v := by
    have h0 := congrArg (fun g => detFn g v) hrel
    have h5k : detFn (5 * k ^ 2) v = 10 * k * detFn k v := by
      have h5 : (5 : V.Fn) = algebraMap ℚ V.Fn 5 := (map_ofNat _ 5).symm
      rw [h5, hdet_mul_left, hdet_const_left, mul_zero, add_zero, hdet_pow_left]
      simp only [Nat.cast_ofNat, ← h5]; ring
    have hs_v : detFn ((s : V.Fn) * (v - v⁻¹)) v = 0 := by
      have hs_q : (s : V.Fn) = algebraMap ℚ V.Fn (s : ℚ) := by simp
      rw [hs_q, hdet_mul_left, hdet_const_left, mul_zero, add_zero, hdet_sub_left,
        hdet_self v, hdet_inv_left v v hv_ne, hdet_self v, mul_zero, sub_self, mul_zero]
    have h5C : detFn (5 * (C : V.Fn)) v = 0 := by
      have h5C_q : (5 * (C : V.Fn)) = algebraMap ℚ V.Fn (5 * (C : ℚ)) := by simp
      rw [h5C_q]; exact hdet_const_left _ v
    have hzero : detFn 0 v = 0 := by simpa only [map_zero] using hdet_const_left 0 v
    rw [hdet_add_left, hdet_add_left, hdet_add_left, hdet_sub_left, h5k, hs_v, h5C, hzero,
      hdet_inv_left u v hu_ne] at h0
    have heq : 10 * k * detFn k v = (1 + (u ^ 2)⁻¹) * detFn u v := by linear_combination h0
    have hu_inv : (u + u⁻¹) * u⁻¹ = 1 + (u ^ 2)⁻¹ := by
      rw [add_mul, mul_inv_cancel₀ hu_ne, ← mul_inv, ← sq]
    calc (u + u⁻¹) * (k * u * v)⁻¹ * detFn u v
        = k⁻¹ * v⁻¹ * ((u + u⁻¹) * u⁻¹ * detFn u v) := by simp only [mul_inv]; ring
      _ = k⁻¹ * v⁻¹ * (10 * k * detFn k v) := by rw [hu_inv, ← heq]
      _ = 10 * v⁻¹ * detFn k v := by
          have hk1 : k⁻¹ * k = 1 := inv_mul_cancel₀ hk_ne
          linear_combination 10 * v⁻¹ * detFn k v * hk1
  have hform_u : (s : V.Fn) * (v + v⁻¹) * (k * u * v)⁻¹ * detFn u v = 10 * u⁻¹ * detFn k u := by
    have h0 := congrArg (fun g => detFn g u) hrel
    have h5k : detFn (5 * k ^ 2) u = 10 * k * detFn k u := by
      have h5 : (5 : V.Fn) = algebraMap ℚ V.Fn 5 := (map_ofNat _ 5).symm
      rw [h5, hdet_mul_left, hdet_const_left, mul_zero, add_zero, hdet_pow_left]
      simp only [Nat.cast_ofNat, ← h5]; ring
    have hu_u : detFn u u = 0 := hdet_self u
    have huinv_u : detFn u⁻¹ u = 0 := by rw [hdet_inv_left u u hu_ne, hdet_self u, mul_zero]
    have hs_v : detFn ((s : V.Fn) * (v - v⁻¹)) u = (s : V.Fn) * (1 + (v ^ 2)⁻¹) * detFn v u := by
      have hs_q : (s : V.Fn) = algebraMap ℚ V.Fn (s : ℚ) := by simp
      rw [hs_q, hdet_mul_left, hdet_const_left, mul_zero, add_zero, hdet_sub_left,
        hdet_inv_left v u hv_ne, ← hs_q]
      ring
    have h5C : detFn (5 * (C : V.Fn)) u = 0 := by
      have h5C_q : (5 * (C : V.Fn)) = algebraMap ℚ V.Fn (5 * (C : ℚ)) := by simp
      rw [h5C_q]; exact hdet_const_left _ u
    have hzero : detFn 0 u = 0 := by simpa only [map_zero] using hdet_const_left 0 u
    rw [hdet_add_left, hdet_add_left, hdet_add_left, hdet_sub_left, h5k, hu_u, huinv_u, hs_v, h5C,
      hzero, hdet_swap v u] at h0
    have heq : 10 * k * detFn k u = (s : V.Fn) * (1 + (v ^ 2)⁻¹) * detFn u v := by
      linear_combination h0
    have hv_inv : (v + v⁻¹) * v⁻¹ = 1 + (v ^ 2)⁻¹ := by
      rw [add_mul, mul_inv_cancel₀ hv_ne, ← mul_inv, ← sq]
    calc (s : V.Fn) * (v + v⁻¹) * (k * u * v)⁻¹ * detFn u v
        = k⁻¹ * u⁻¹ * ((s : V.Fn) * ((v + v⁻¹) * v⁻¹) * detFn u v) := by simp only [mul_inv]; ring
      _ = k⁻¹ * u⁻¹ * (10 * k * detFn k u) := by rw [hv_inv, ← heq]
      _ = 10 * u⁻¹ * detFn k u := by
          have hk1 : k⁻¹ * k = 1 := inv_mul_cancel₀ hk_ne
          linear_combination 10 * u⁻¹ * detFn k u * hk1
  -- Apply `eff_iff_dvr πV` to `ω₀ := (k * u * v)⁻¹ * detFn u v`
  let ω₀ : V.Fn := (k * u * v)⁻¹ * detFn u v
  have hω₀_ne : ω₀ ≠ 0 := mul_ne_zero (inv_ne_zero (mul_ne_zero (mul_ne_zero hk_ne hu_ne) hv_ne)) (hvol_ne h2)
  rw [eff_iff_dvr πV]
  refine ⟨ω₀, hω₀_ne, fun x hdvr => ?_⟩
  let R := V.Os x
  let L := canonical πV
  let z : V.Fn := L.coeff x * ω₀
  change z ∈ V.fnLocal x
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (R := V.Os x)
  let t : V.Fn := V.toFn x ϖ
  have ht_mem : t ∈ V.fnLocal x := ⟨ϖ, rfl⟩
  have ht_ne : t ≠ 0 := by
    intro h; exact hϖ.ne_zero (V.toFn_injective x (by change t = V.toFn x 0; rw [h, map_zero]))
  obtain ⟨a, u₀, hu_fac⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (R := V.Os x) hϖ hu_ne
  obtain ⟨b, v₀, hv_fac⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (R := V.Os x) hϖ hv_ne
  obtain ⟨c, k₀, hk_fac⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (R := V.Os x) hϖ hk_ne
  have hu₀_mem : V.toFn x (u₀ : V.Os x) ∈ V.fnLocal x := ⟨u₀, rfl⟩
  have hu₀inv_mem : (V.toFn x (u₀ : V.Os x))⁻¹ ∈ V.fnLocal x := V.toFn_inv_mem u₀.isUnit
  have hv₀_mem : V.toFn x (v₀ : V.Os x) ∈ V.fnLocal x := ⟨v₀, rfl⟩
  have hv₀inv_mem : (V.toFn x (v₀ : V.Os x))⁻¹ ∈ V.fnLocal x := V.toFn_inv_mem v₀.isUnit
  have hk₀_mem : V.toFn x (k₀ : V.Os x) ∈ V.fnLocal x := ⟨k₀, rfl⟩
  have hk₀inv_mem : (V.toFn x (k₀ : V.Os x))⁻¹ ∈ V.fnLocal x := V.toFn_inv_mem k₀.isUnit
  have hu_eq' : u = t ^ a * V.toFn x (u₀ : V.Os x) := by
    rw [hu_fac, Units.smul_def, Algebra.smul_def, mul_comm]; rfl
  have hv_eq' : v = t ^ b * V.toFn x (v₀ : V.Os x) := by
    rw [hv_fac, Units.smul_def, Algebra.smul_def, mul_comm]; rfl
  have hk_eq' : k = t ^ c * V.toFn x (k₀ : V.Os x) := by
    rw [hk_fac, Units.smul_def, Algebra.smul_def, mul_comm]; rfl
  have hrat_mem : ∀ q : ℚ, algebraMap ℚ V.Fn q ∈ V.fnLocal x := fun q => πV.spFn_mem x q
  have hint_mem : ∀ m : ℤ, (m : V.Fn) ∈ V.fnLocal x := fun m => by
    have : (m : V.Fn) = algebraMap ℚ V.Fn (m : ℚ) := by simp
    rw [this]; exact hrat_mem (m : ℚ)
  have h10_mem : (10 : V.Fn) ∈ V.fnLocal x := by
    rw [← Int.cast_ofNat]; exact hint_mem 10
  have h5_mem : (5 : V.Fn) ∈ V.fnLocal x := by
    rw [← Int.cast_ofNat]; exact hint_mem 5
  have hC_mem : (C : V.Fn) ∈ V.fnLocal x := by
    have := hint_mem (C : ℤ); norm_cast at this
  -- Helper: `L.coeff x * (α * g)` is in `V.fnLocal x` when `α ∈ V.fnLocal x` and `L.Regular x g`
  have hreg_mul {α g : V.Fn} (hα : α ∈ V.fnLocal x) (hg : L.Regular x g) :
      L.coeff x * (α * g) ∈ V.fnLocal x := by
    rw [mul_left_comm]; exact mul_mem hα hg
  -- Formula 1 bound: `t^(c + 1) * z ∈ V.fnLocal x` ALWAYS
  have hbound1 : t ^ (c + 1) * z ∈ V.fnLocal x := by
    let M : V.Fn := (a : V.Fn) * V.toFn x (u₀ : V.Os x) * detFn t (V.toFn x (v₀ : V.Os x)) -
        (b : V.Fn) * V.toFn x (v₀ : V.Os x) * detFn t (V.toFn x (u₀ : V.Os x)) +
        t * detFn (V.toFn x (u₀ : V.Os x)) (V.toFn x (v₀ : V.Os x))
    have hM : L.coeff x * M ∈ V.fnLocal x := by
      dsimp only [M]
      rw [mul_add, mul_sub]
      refine add_mem (sub_mem ?_ ?_) ?_
      · exact hreg_mul (mul_mem (hint_mem a) hu₀_mem) (hreg_det x ht_mem hv₀_mem)
      · exact hreg_mul (mul_mem (hint_mem b) hv₀_mem) (hreg_det x ht_mem hu₀_mem)
      · exact hreg_mul ht_mem (hreg_det x hu₀_mem hv₀_mem)
    have hcoeff_mem : (V.toFn x (k₀ : V.Os x))⁻¹ * (V.toFn x (u₀ : V.Os x))⁻¹ *
        (V.toFn x (v₀ : V.Os x))⁻¹ ∈ V.fnLocal x :=
      mul_mem (mul_mem hk₀inv_mem hu₀inv_mem) hv₀inv_mem
    have heq : t ^ (c + 1) * z =
        ((V.toFn x (k₀ : V.Os x))⁻¹ * (V.toFn x (u₀ : V.Os x))⁻¹ * (V.toFn x (v₀ : V.Os x))⁻¹) *
        (L.coeff x * M) := by
      dsimp only [z, ω₀]
      rw [hu_eq', hv_eq', hk_eq', hdet_zpow_mul t _ _ ht_ne a b]
      change t ^ (c + 1) * (L.coeff x * ((t ^ c * V.toFn x (k₀ : V.Os x) *
          (t ^ a * V.toFn x (u₀ : V.Os x)) * (t ^ b * V.toFn x (v₀ : V.Os x)))⁻¹ *
          (t ^ (a + b - 1) * M))) = _
      have hpow : t ^ (c + 1) * (t ^ c * V.toFn x (k₀ : V.Os x) * (t ^ a * V.toFn x (u₀ : V.Os x)) *
          (t ^ b * V.toFn x (v₀ : V.Os x)))⁻¹ * t ^ (a + b - 1) =
          (V.toFn x (k₀ : V.Os x))⁻¹ * (V.toFn x (u₀ : V.Os x))⁻¹ * (V.toFn x (v₀ : V.Os x))⁻¹ := by
        simp only [mul_inv, ← zpow_neg]
        have htp : t ^ (c + 1) * t ^ (-c) * t ^ (-a) * t ^ (-b) * t ^ (a + b - 1) = 1 := by
          rw [← zpow_add₀ ht_ne, ← zpow_add₀ ht_ne, ← zpow_add₀ ht_ne, ← zpow_add₀ ht_ne,
            show (c + 1) + -c + -a + -b + (a + b - 1) = 0 by omega, zpow_zero]
        linear_combination (V.toFn x (k₀ : V.Os x))⁻¹ * (V.toFn x (u₀ : V.Os x))⁻¹ *
          (V.toFn x (v₀ : V.Os x))⁻¹ * htp
      calc t ^ (c + 1) * (L.coeff x * ((t ^ c * V.toFn x (k₀ : V.Os x) *
              (t ^ a * V.toFn x (u₀ : V.Os x)) * (t ^ b * V.toFn x (v₀ : V.Os x)))⁻¹ *
              (t ^ (a + b - 1) * M)))
          = (t ^ (c + 1) * (t ^ c * V.toFn x (k₀ : V.Os x) * (t ^ a * V.toFn x (u₀ : V.Os x)) *
              (t ^ b * V.toFn x (v₀ : V.Os x)))⁻¹ * t ^ (a + b - 1)) * (L.coeff x * M) := by ring
        _ = ((V.toFn x (k₀ : V.Os x))⁻¹ * (V.toFn x (u₀ : V.Os x))⁻¹ *
              (V.toFn x (v₀ : V.Os x))⁻¹) * (L.coeff x * M) := by rw [hpow]
    rw [heq]
    exact mul_mem hcoeff_mem hM
  -- Split on `a ≠ 0`, `b ≠ 0`, or `a = 0 ∧ b = 0`
  by_cases ha0 : a ≠ 0
  · -- Case 1: `a ≠ 0`, use Formula 3 (`hform_v`) and cancel `c`!
    obtain ⟨w, hw⟩ := dvr_unit_mul_zpow_add_inv (R := V.Os x) (K := V.Fn) hϖ ha0 u₀
    have hw_eq : t ^ a.natAbs * (u + u⁻¹) = V.toFn x (w : V.Os x) := by
      rw [hu_fac]; exact hw
    have hw_ne : V.toFn x (w : V.Os x) ≠ 0 := (w.isUnit.map (V.toFn x)).ne_zero
    have hu_sum_ne : u + u⁻¹ ≠ 0 := fun h => hw_ne (by rw [h, mul_zero] at hw_eq; exact hw_eq.symm)
    have hM' : L.coeff x * ((c : V.Fn) * V.toFn x (k₀ : V.Os x) * detFn t (V.toFn x (v₀ : V.Os x)) -
        (b : V.Fn) * V.toFn x (v₀ : V.Os x) * detFn t (V.toFn x (k₀ : V.Os x)) +
        t * detFn (V.toFn x (k₀ : V.Os x)) (V.toFn x (v₀ : V.Os x))) ∈ V.fnLocal x := by
      rw [mul_add, mul_sub]
      refine add_mem (sub_mem ?_ ?_) ?_
      · exact hreg_mul (mul_mem (hint_mem c) hk₀_mem) (hreg_det x ht_mem hv₀_mem)
      · exact hreg_mul (mul_mem (hint_mem b) hv₀_mem) (hreg_det x ht_mem hk₀_mem)
      · exact hreg_mul ht_mem (hreg_det x hk₀_mem hv₀_mem)
    have hbound3 : t ^ (1 - c - (a.natAbs : ℤ)) * z ∈ V.fnLocal x := by
      have hω_eq : ω₀ = (u + u⁻¹)⁻¹ * (10 * v⁻¹ * detFn k v) := by
        dsimp only [ω₀]
        rw [← hform_v, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hu_sum_ne, one_mul]
      have hinv_u : (u + u⁻¹)⁻¹ = t ^ a.natAbs * (V.toFn x (w : V.Os x))⁻¹ := by
        apply inv_eq_of_mul_eq_one_right
        rw [← mul_assoc, mul_comm (u + u⁻¹), hw_eq, mul_inv_cancel₀ hw_ne]
      have hcoeff_mem : (10 : V.Fn) * (V.toFn x (w : V.Os x))⁻¹ * (V.toFn x (v₀ : V.Os x))⁻¹ ∈ V.fnLocal x :=
        mul_mem (mul_mem h10_mem (V.toFn_inv_mem w.isUnit)) hv₀inv_mem
      have heq : t ^ (1 - c - (a.natAbs : ℤ)) * z =
          ((10 : V.Fn) * (V.toFn x (w : V.Os x))⁻¹ * (V.toFn x (v₀ : V.Os x))⁻¹) *
          (L.coeff x * ((c : V.Fn) * V.toFn x (k₀ : V.Os x) * detFn t (V.toFn x (v₀ : V.Os x)) -
            (b : V.Fn) * V.toFn x (v₀ : V.Os x) * detFn t (V.toFn x (k₀ : V.Os x)) +
            t * detFn (V.toFn x (k₀ : V.Os x)) (V.toFn x (v₀ : V.Os x)))) := by
        dsimp only [z]
        rw [hω_eq, hinv_u, hk_eq', hv_eq', hdet_zpow_mul t _ _ ht_ne c b]
        simp only [mul_inv, ← zpow_neg]
        have htp : t ^ (1 - c - (a.natAbs : ℤ)) * t ^ a.natAbs * t ^ (-b) * t ^ (c + b - 1) = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ ht_ne, ← zpow_add₀ ht_ne, ← zpow_add₀ ht_ne,
            show (1 - c - (a.natAbs : ℤ)) + (a.natAbs : ℤ) + -b + (c + b - 1) = 0 by omega,
            zpow_zero]
        linear_combination (10 : V.Fn) * (V.toFn x (w : V.Os x))⁻¹ * (V.toFn x (v₀ : V.Os x))⁻¹ *
          (L.coeff x * ((c : V.Fn) * V.toFn x (k₀ : V.Os x) * detFn t (V.toFn x (v₀ : V.Os x)) -
            (b : V.Fn) * V.toFn x (v₀ : V.Os x) * detFn t (V.toFn x (k₀ : V.Os x)) +
            t * detFn (V.toFn x (k₀ : V.Os x)) (V.toFn x (v₀ : V.Os x)))) * htp
      rw [heq]; exact mul_mem hcoeff_mem hM'
    -- Multiply `hbound1`, `hbound3`, and `t^(|a| - 1)` to get `t * z² ∈ V.fnLocal x`!
    have hprod : t * z ^ 2 ∈ V.fnLocal x := by
      have ha_pos : 1 ≤ a.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha0)
      have hpow_mem : t ^ (a.natAbs - 1) ∈ V.fnLocal x := pow_mem ht_mem _
      have heq : t * z ^ 2 = t ^ (a.natAbs - 1) * (t ^ (c + 1) * z) * (t ^ (1 - c - (a.natAbs : ℤ)) * z) := by
        have htp : t ^ (a.natAbs - 1) * t ^ (c + 1) * t ^ (1 - c - (a.natAbs : ℤ)) = t := by
          rw [← zpow_natCast, ← zpow_add₀ ht_ne, ← zpow_add₀ ht_ne,
            show ((a.natAbs - 1 : ℕ) : ℤ) + (c + 1) + (1 - c - (a.natAbs : ℤ)) = 1 by omega,
            zpow_one]
        linear_combination -(z ^ 2) * htp
      rw [heq]; exact mul_mem (mul_mem hpow_mem hbound1) hbound3
    exact dvr_mem_of_uniformizer_mul_sq (R := V.Os x) (K := V.Fn) hϖ hprod
  · by_cases hb0 : b ≠ 0
    · -- Case 2: `b ≠ 0`, use Formula 2 (`hform_u`) and cancel `c`!
      obtain ⟨w, hw⟩ := dvr_unit_mul_zpow_add_inv (R := V.Os x) (K := V.Fn) hϖ hb0 v₀
      have hw_eq : t ^ b.natAbs * (v + v⁻¹) = V.toFn x (w : V.Os x) := by
        rw [hv_fac]; exact hw
      have hw_ne : V.toFn x (w : V.Os x) ≠ 0 := (w.isUnit.map (V.toFn x)).ne_zero
      have hv_sum_ne : v + v⁻¹ ≠ 0 := fun h => hw_ne (by rw [h, mul_zero] at hw_eq; exact hw_eq.symm)
      have hM' : L.coeff x * ((c : V.Fn) * V.toFn x (k₀ : V.Os x) * detFn t (V.toFn x (u₀ : V.Os x)) -
          (a : V.Fn) * V.toFn x (u₀ : V.Os x) * detFn t (V.toFn x (k₀ : V.Os x)) +
          t * detFn (V.toFn x (k₀ : V.Os x)) (V.toFn x (u₀ : V.Os x))) ∈ V.fnLocal x := by
        rw [mul_add, mul_sub]
        refine add_mem (sub_mem ?_ ?_) ?_
        · exact hreg_mul (mul_mem (hint_mem c) hk₀_mem) (hreg_det x ht_mem hu₀_mem)
        · exact hreg_mul (mul_mem (hint_mem a) hu₀_mem) (hreg_det x ht_mem hk₀_mem)
        · exact hreg_mul ht_mem (hreg_det x hk₀_mem hu₀_mem)
      have hbound2 : t ^ (1 - c - (b.natAbs : ℤ)) * z ∈ V.fnLocal x := by
        have hω_eq : ω₀ = (s : V.Fn) * (v + v⁻¹)⁻¹ * (10 * u⁻¹ * detFn k u) := by
          dsimp only [ω₀]
          have hs2 : (s : V.Fn) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
          have h := congrArg ((s : V.Fn) * (v + v⁻¹)⁻¹ * ·) hform_u
          have hlhs : (s : V.Fn) * (v + v⁻¹)⁻¹ * ((s : V.Fn) * (v + v⁻¹) * (k * u * v)⁻¹ * detFn u v) =
              (k * u * v)⁻¹ * detFn u v := by
            have h1 : (v + v⁻¹)⁻¹ * (v + v⁻¹) = 1 := inv_mul_cancel₀ hv_sum_ne
            linear_combination (k * u * v)⁻¹ * detFn u v * ((s : V.Fn) ^ 2 * h1 + hs2)
          rw [hlhs] at h
          exact h
        have hinv_v : (v + v⁻¹)⁻¹ = t ^ b.natAbs * (V.toFn x (w : V.Os x))⁻¹ := by
          apply inv_eq_of_mul_eq_one_right
          rw [← mul_assoc, mul_comm (v + v⁻¹), hw_eq, mul_inv_cancel₀ hw_ne]
        have hcoeff_mem : (10 : V.Fn) * (s : V.Fn) * (V.toFn x (w : V.Os x))⁻¹ *
            (V.toFn x (u₀ : V.Os x))⁻¹ ∈ V.fnLocal x :=
          mul_mem (mul_mem (mul_mem h10_mem (hint_mem s)) (V.toFn_inv_mem w.isUnit)) hu₀inv_mem
        have heq : t ^ (1 - c - (b.natAbs : ℤ)) * z =
            ((10 : V.Fn) * (s : V.Fn) * (V.toFn x (w : V.Os x))⁻¹ * (V.toFn x (u₀ : V.Os x))⁻¹) *
            (L.coeff x * ((c : V.Fn) * V.toFn x (k₀ : V.Os x) * detFn t (V.toFn x (u₀ : V.Os x)) -
              (a : V.Fn) * V.toFn x (u₀ : V.Os x) * detFn t (V.toFn x (k₀ : V.Os x)) +
              t * detFn (V.toFn x (k₀ : V.Os x)) (V.toFn x (u₀ : V.Os x)))) := by
          dsimp only [z]
          rw [hω_eq, hinv_v, hk_eq', hu_eq', hdet_zpow_mul t _ _ ht_ne c a]
          simp only [mul_inv, ← zpow_neg]
          have htp : t ^ (1 - c - (b.natAbs : ℤ)) * t ^ b.natAbs * t ^ (-a) * t ^ (c + a - 1) = 1 := by
            rw [← zpow_natCast, ← zpow_add₀ ht_ne, ← zpow_add₀ ht_ne, ← zpow_add₀ ht_ne,
              show (1 - c - (b.natAbs : ℤ)) + (b.natAbs : ℤ) + -a + (c + a - 1) = 0 by omega,
              zpow_zero]
          linear_combination (10 : V.Fn) * (s : V.Fn) * (V.toFn x (w : V.Os x))⁻¹ *
            (V.toFn x (u₀ : V.Os x))⁻¹ *
            (L.coeff x * ((c : V.Fn) * V.toFn x (k₀ : V.Os x) * detFn t (V.toFn x (u₀ : V.Os x)) -
              (a : V.Fn) * V.toFn x (u₀ : V.Os x) * detFn t (V.toFn x (k₀ : V.Os x)) +
              t * detFn (V.toFn x (k₀ : V.Os x)) (V.toFn x (u₀ : V.Os x)))) * htp
        rw [heq]; exact mul_mem hcoeff_mem hM'
      have hprod : t * z ^ 2 ∈ V.fnLocal x := by
        have hb_pos : 1 ≤ b.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hb0)
        have hpow_mem : t ^ (b.natAbs - 1) ∈ V.fnLocal x := pow_mem ht_mem _
        have heq : t * z ^ 2 = t ^ (b.natAbs - 1) * (t ^ (c + 1) * z) * (t ^ (1 - c - (b.natAbs : ℤ)) * z) := by
          have htp : t ^ (b.natAbs - 1) * t ^ (c + 1) * t ^ (1 - c - (b.natAbs : ℤ)) = t := by
            rw [← zpow_natCast, ← zpow_add₀ ht_ne, ← zpow_add₀ ht_ne,
              show ((b.natAbs - 1 : ℕ) : ℤ) + (c + 1) + (1 - c - (b.natAbs : ℤ)) = 1 by omega,
              zpow_one]
          linear_combination -(z ^ 2) * htp
        rw [heq]; exact mul_mem (mul_mem hpow_mem hbound1) hbound2
      exact dvr_mem_of_uniformizer_mul_sq (R := V.Os x) (K := V.Fn) hϖ hprod
    · -- Case 3: `a = 0` and `b = 0`, so `u, u⁻¹, v, v⁻¹ ∈ Rˣ`
      push Not at ha0 hb0
      subst ha0 hb0
      let u₀inv : V.Os x := ((u₀⁻¹ : (V.Os x)ˣ) : V.Os x)
      let v₀inv : V.Os x := ((v₀⁻¹ : (V.Os x)ˣ) : V.Os x)
      have hu_R : u = V.toFn x (u₀ : V.Os x) := by rw [hu_eq', zpow_zero, one_mul]
      have hv_R : v = V.toFn x (v₀ : V.Os x) := by rw [hv_eq', zpow_zero, one_mul]
      have huinv_R : u⁻¹ = V.toFn x u₀inv :=
        inv_eq_of_mul_eq_one_right (by rw [hu_R, ← map_mul]; change V.toFn x ((u₀ * u₀⁻¹ : (V.Os x)ˣ) : V.Os x) = 1; rw [mul_inv_cancel, Units.val_one, map_one])
      have hvinv_R : v⁻¹ = V.toFn x v₀inv :=
        inv_eq_of_mul_eq_one_right (by rw [hv_R, ← map_mul]; change V.toFn x ((v₀ * v₀⁻¹ : (V.Os x)ˣ) : V.Os x) = 1; rw [mul_inv_cancel, Units.val_one, map_one])
      -- Show `k ∈ V.fnLocal x` from `5 k² = u - u⁻¹ - s (v - v⁻¹) - 5 C ∈ V.fnLocal x`
      have hk_mem : k ∈ V.fnLocal x := by
        have hk2 : k ^ 2 ∈ V.fnLocal x := by
          have h5k2 : 5 * k ^ 2 = u - u⁻¹ - (s : V.Fn) * (v - v⁻¹) - 5 * (C : V.Fn) := by
            linear_combination hrel
          have hk2_eq : k ^ 2 = algebraMap ℚ V.Fn (5 : ℚ)⁻¹ *
              (u - u⁻¹ - (s : V.Fn) * (v - v⁻¹) - 5 * (C : V.Fn)) := by
            rw [← h5k2]; simp only [map_inv₀, map_ofNat]; field_simp
          rw [hk2_eq]
          exact mul_mem (hrat_mem _) (sub_mem (sub_mem (sub_mem (hu_R ▸ hu₀_mem)
            (huinv_R ▸ ⟨u₀inv, rfl⟩)) (mul_mem (hint_mem s) (sub_mem (hv_R ▸ hv₀_mem)
              (hvinv_R ▸ ⟨v₀inv, rfl⟩)))) (mul_mem h5_mem hC_mem))
        exact dvr_mem_of_uniformizer_mul_sq (R := V.Os x) (K := V.Fn) hϖ (mul_mem ht_mem hk2)
      obtain ⟨kR, hkR⟩ := hk_mem
      -- Apply `smooth_cover_identity` in the local ring `V.Os x`
      have hrel_R : 5 * kR ^ 2 - (u₀ : V.Os x) + u₀inv +
          (s : V.Os x) * ((v₀ : V.Os x) - v₀inv) + 5 * (C : V.Os x) = 0 := by
        apply V.toFn_injective x
        simp only [map_zero, map_add, map_sub, map_mul, map_pow, map_ofNat, map_intCast, map_natCast,
          hkR, ← hu_R, ← huinv_R, ← hv_R, ← hvinv_R]
        exact hrel
      have hcov := smooth_cover_identity hs (u₀.mul_inv) (v₀.mul_inv) hrel_R
      -- `25 C² (25 C² + 16)` is a unit in `V.Os x` (since `ℚ ↪ V.Os x` via `πV.spOs x`!)
      have hconst_unit : IsUnit (((25 * C ^ 2 * (25 * C ^ 2 + 16) : ℕ) : V.Os x)) := by
        have hpos : (((25 * C ^ 2 * (25 * C ^ 2 + 16) : ℕ) : ℚ)) ≠ 0 := by positivity
        have hq : (((25 * C ^ 2 * (25 * C ^ 2 + 16) : ℕ) : V.Os x)) =
            πV.spOs x ((25 * C ^ 2 * (25 * C ^ 2 + 16) : ℕ) : ℚ) := (map_natCast (πV.spOs x) _).symm
        rw [hq]
        exact (isUnit_iff_ne_zero.mpr hpos).map (πV.spOs x)
      -- Since `V.Os x` is local, at least one of `kR`, `u₀ + u₀inv`, `v₀ + v₀inv` is a unit!
      have hor : IsUnit kR ∨ IsUnit ((u₀ : V.Os x) + u₀inv) ∨
          IsUnit ((v₀ : V.Os x) + v₀inv) := by
        by_contra hnone
        push Not at hnone
        obtain ⟨hk_nu, hu_nu, hv_nu⟩ := hnone
        have hle : Ideal.span ({kR, (u₀ : V.Os x) + u₀inv,
            (v₀ : V.Os x) + v₀inv} : Set (V.Os x)) ≤ IsLocalRing.maximalIdeal (V.Os x) := by
          rw [Ideal.span_le]
          rintro y (rfl | rfl | rfl)
          · exact (IsLocalRing.mem_maximalIdeal _).mpr hk_nu
          · exact (IsLocalRing.mem_maximalIdeal _).mpr hu_nu
          · exact (IsLocalRing.mem_maximalIdeal _).mpr hv_nu
        exact ((IsLocalRing.mem_maximalIdeal _).mp (hle hcov)) hconst_unit
      rcases hor with hk_u | hu_u | hv_u
      · -- `kR` is a unit: Formula 1 directly!
        have hk_inv : k⁻¹ ∈ V.fnLocal x := hkR ▸ V.toFn_inv_mem hk_u
        have hcoeff : (k * u * v)⁻¹ ∈ V.fnLocal x := by
          simp only [mul_inv]
          exact mul_mem (mul_mem hk_inv (hu_R ▸ hu₀inv_mem)) (hv_R ▸ hv₀inv_mem)
        exact hreg_mul hcoeff (hreg_det x (hu_R ▸ hu₀_mem) (hv_R ▸ hv₀_mem))
      · -- `u₀ + u₀inv` is a unit: Formula 3 directly!
        have hu_sum_eq : u + u⁻¹ = V.toFn x ((u₀ : V.Os x) + u₀inv) := by
          rw [map_add, ← hu_R, ← huinv_R]
        have hu_sum_ne : u + u⁻¹ ≠ 0 := by rw [hu_sum_eq]; exact (hu_u.map (V.toFn x)).ne_zero
        have hω_eq : ω₀ = (10 * (u + u⁻¹)⁻¹ * v⁻¹) * detFn k v := by
          dsimp only [ω₀]
          have h := congrArg ((u + u⁻¹)⁻¹ * ·) hform_v
          rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hu_sum_ne, one_mul] at h
          rw [h]; ring
        have hcoeff : 10 * (u + u⁻¹)⁻¹ * v⁻¹ ∈ V.fnLocal x :=
          mul_mem (mul_mem h10_mem (hu_sum_eq ▸ V.toFn_inv_mem hu_u)) (hv_R ▸ hv₀inv_mem)
        dsimp only [z]; rw [hω_eq]
        exact hreg_mul hcoeff (hreg_det x ⟨kR, hkR⟩ (hv_R ▸ hv₀_mem))
      · -- `v₀ + v₀inv` is a unit: Formula 2 directly!
        have hv_sum_eq : v + v⁻¹ = V.toFn x ((v₀ : V.Os x) + v₀inv) := by
          rw [map_add, ← hv_R, ← hvinv_R]
        have hv_sum_ne : v + v⁻¹ ≠ 0 := by rw [hv_sum_eq]; exact (hv_u.map (V.toFn x)).ne_zero
        have hs2 : (s : V.Fn) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
        have hω_eq : ω₀ = (10 * (s : V.Fn) * (v + v⁻¹)⁻¹ * u⁻¹) * detFn k u := by
          dsimp only [ω₀]
          have h := congrArg ((s : V.Fn) * (v + v⁻¹)⁻¹ * ·) hform_u
          have hlhs : (s : V.Fn) * (v + v⁻¹)⁻¹ * ((s : V.Fn) * (v + v⁻¹) * (k * u * v)⁻¹ * detFn u v) =
              (k * u * v)⁻¹ * detFn u v := by
            have h1 : (v + v⁻¹)⁻¹ * (v + v⁻¹) = 1 := inv_mul_cancel₀ hv_sum_ne
            linear_combination (k * u * v)⁻¹ * detFn u v * ((s : V.Fn) ^ 2 * h1 + hs2)
          rw [hlhs] at h
          rw [h]; ring
        have hcoeff : 10 * (s : V.Fn) * (v + v⁻¹)⁻¹ * u⁻¹ ∈ V.fnLocal x :=
          mul_mem (mul_mem (mul_mem h10_mem (hint_mem s))
            (hv_sum_eq ▸ V.toFn_inv_mem hv_u)) (hu_R ▸ hu₀inv_mem)
        dsimp only [z]; rw [hω_eq]
        exact hreg_mul hcoeff (hreg_det x ⟨kR, hkR⟩ (hu_R ▸ hu₀_mem))

/-- Main Theorem of Module 2: `(k3X C s, k3D C s)` is of log general type over `ℚ`
(and hence geometrically, satisfying `OAI.NumberTheory.Vojta.Pair (k3Pi C s) (k3D C s)`). -/
theorem k3Pair_logGeneral {C : ℕ} {s : ℤ} (hC : 1 ≤ C) (hs : s = 1 ∨ s = -1) :
    LogGeneral (k3Pi C s) (k3D C s) := by
  obtain ⟨V, f, hf, hiso⟩ :=
    exists_resolves_projective (k3Pi C s) (k3D_isClosed C s) (k3D_ne_univ C s)
  let : IsIntegral V := hf.integral
  have hW_eq : (k3Pi C s).smoothLocus ⊓ ⟨(k3D C s)ᶜ, (k3D_isClosed C s).isOpen_compl⟩ = k3W C s :=
    inf_eq_right.mpr (k3W_le_smoothLocus hC hs)
  rw [hW_eq] at hiso
  -- Step 1: `Big (boundaryLine (f ⁻¹' k3D C s))` via `big_of_section`!
  have hbig_bdry : Big (boundaryLine (f ⁻¹' k3D C s)) := by
    let sB := boundarySection (f ⁻¹' k3D C s)
    have hD'_closed : IsClosed (f ⁻¹' k3D C s) := (k3D_isClosed C s).preimage f.continuous
    have hcart : (boundaryIdeal (f ⁻¹' k3D C s)).IsCartier := hf.snc.nc.isCartier
    have hreg : (boundaryLine (f ⁻¹' k3D C s)).Reg sB := (cuts_boundary hcart).reg
    have hunit_open : V.unitOpen sB = f ⁻¹ᵁ k3W C s := by
      ext y
      change y ∈ V.unitOpen sB ↔ f y ∉ k3D C s
      rw [hreg.mem_unitOpen]
      exact isUnit_boundarySection hD'_closed hcart
    have hne_pre : Nonempty (f ⁻¹ᵁ k3W C s : Scheme) := by
      have hne_W : Nonempty (k3W C s : Scheme) :=
        ⟨(k3OpenIso C s).hom (Classical.arbitrary (k3Aff C s))⟩
      exact ⟨(asIso (f ∣_ k3W C s)).inv (Classical.choice hne_W)⟩
    have hx_unit : ∃ y : V, IsUnit (sB y) := by
      obtain ⟨⟨y, hy⟩⟩ := hne_pre
      exact ⟨y, (isUnit_boundarySection hD'_closed hcart).mpr hy⟩
    have haff : IsAffineOpen (V.unitOpen sB) := by
      rw [hunit_open]
      have : IsAffine (k3W C s : Scheme) := k3W_isAffineOpen C s
      exact IsAffine.of_isIso (f ∣_ k3W C s)
    exact big_of_section hreg hx_unit haff
  -- Step 2: `Eff (canonical (f ≫ k3Pi C s))`
  have heff_can : Eff (canonical (f ≫ k3Pi C s)) := k3Resolution_canonical_eff hC hs hf
  -- Step 3: `Big (logCanonical (f ≫ k3Pi C s) (f ⁻¹' k3D C s))` via `Big.mul_eff`!
  refine ⟨V, f, hf, ?_⟩
  rw [logCanonical, mul_comm]
  exact hbig_bdry.mul_eff heff_can

theorem k3Pair_geomLogGeneral {C : ℕ} {s : ℤ} (hC : 1 ≤ C) (hs : s = 1 ∨ s = -1) :
    GeomLogGeneral (k3Pi C s) (k3D C s) := by
  have : IsProper (k3Pi C s) := IsProjective.isProper (k3Pi C s)
  exact (canonicalSpec.geom_iff (k3D_isClosed C s) (k3D_ne_univ C s)).mpr (k3Pair_logGeneral hC hs)

theorem k3Pair_pair {C : ℕ} {s : ℤ} (hC : 1 ≤ C) (hs : s = 1 ∨ s = -1) :
    OAI.NumberTheory.Vojta.Pair (k3Pi C s) (k3D C s) :=
  (Comparison.logGeneralTypePair_iff (k3Pi C s) (k3D_isClosed C s)).mpr
    (k3Pair_geomLogGeneral hC hs)

end LogGeneralProof

end TwoBand.A245046.K3
