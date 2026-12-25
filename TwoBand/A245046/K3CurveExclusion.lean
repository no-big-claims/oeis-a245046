import TwoBand.A245046.K3Scheme
import TwoBand.A245046.K3Laurent
import TwoBand.A245046.K3Abhyankar
import OAI.NumberTheory.Vojta.Geometry.Numerical.RationalEffectivity
import OAI.NumberTheory.Vojta.Geometry.Numerical.CurveDegree
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula
import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionFieldExtension
import OAI.NumberTheory.Vojta.Geometry.Exceptional.Locus
import OAI.NumberTheory.Vojta.Geometry.Lang.CurveDegree
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Volume
import OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve.Extension
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Kaehler.Basic

/-!
# A245046 · Curve Exclusion in the Geometric Exceptional Locus of `(X_{C,s}, D_{C,s})`

Proves that no `ℚ(√5)`-point of `S°_{C, s} = Spec (K3Ring ℚ C s)` lies in the geometric
exceptional locus `Geometry.exceptional (k3Pi C s) (k3D C s)` for any `C ≥ 1` and `s ∈ {1, -1}`:

1. **Section 1 (`no_zeros_of_not_big`):** On a smooth projective integral curve over an
   algebraically closed field, any nonzero regular section of a non-big line bundle is a unit
   at every point (via `Numerical.separator`).
2. **Section 2 (`exists_gm_cover_of_not_big`):** If `(V, B)` is a smooth projective SNC curve
   with `¬ Big (logCanonical πV B)` and `g ∈ V.Fn \ k` is a unit off `B`, then the logarithmic
   differential `dg/g` yields a nowhere-vanishing section of `logCanonical πV B`, forcing
   `g` to have nonzero order at every `x ∈ B` and be unramified everywhere off `B`, so
   `K3Abhyankar.abhyankar_gm_cover` yields `ι : V.Fn →ₐ[k] RatFunc k` with `ι g = X ^ m` (`m ≥ 1`).
3. **Section 3 (`exists_laurent_of_bad_curve`):** Any non-log-general-type integral closed curve
   `Y ↪ geom (k3Pi C s)` passing through a `k`-point `w ∉ D_k` admits a Laurent parametrization
   centered at `w` (using the automorphism `(k, u, v) ↦ (k, -s v, -s u)`).
4. **Section 4 (`point_not_mem_exceptional`):** Embedding `k = AlgebraicClosure ℚ ↪ ℂ`
   compatibly with `σ : K' →+* ℝ` (`im σ ⊆ ℚ + ℚ√5`) and applying
   `K3Laurent.no_laurent_parametrization` + `K3Laurent.no_bad_gamma_in_Qsqrt5` yields `False`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open Polynomial
open scoped Polynomial TensorProduct

namespace TwoBand.A245046.K3CurveExclusion

/-! ## Section 1 · Non-Big Line Bundles on Smooth Projective Curves Have No Vanishing Sections -/

section NoZeros

private lemma module_length_quotient_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (a : R) :
    Module.length S (S ⧸ Ideal.span {e a}) = Module.length R (R ⧸ Ideal.span {a}) := by
  let : Module R (S ⧸ Ideal.span {e a}) := Module.compHom (S ⧸ Ideal.span {e a}) e.toRingHom
  have h1 : Module.length S (S ⧸ Ideal.span {e a}) = Module.length R (S ⧸ Ideal.span {e a}) := by
    let iso : Submodule S (S ⧸ Ideal.span {e a}) ≃o Submodule R (S ⧸ Ideal.span {e a}) :=
      { toFun := fun N =>
          { carrier := N
            add_mem' := N.add_mem'
            zero_mem' := N.zero_mem'
            smul_mem' := fun r x hx => N.smul_mem (e r) hx }
        invFun := fun N =>
          { carrier := N
            add_mem' := N.add_mem'
            zero_mem' := N.zero_mem'
            smul_mem' := fun s x hx => by
              have hmem : e.symm s • x ∈ N := N.smul_mem (e.symm s) hx
              have heq : (e.symm s : R) • x = s • x := by
                change e (e.symm s) • x = s • x
                rw [e.apply_symm_apply]
              rwa [heq] at hmem }
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    apply WithBot.coe_injective
    unfold Module.length
    rw [WithBot.coe_unbot, WithBot.coe_unbot]
    exact Order.krullDim_eq_of_orderIso iso
  rw [h1]
  let f : R →+* S ⧸ Ideal.span {e a} := (Ideal.Quotient.mk (Ideal.span {e a})).comp e.toRingHom
  have hf_ker : RingHom.ker f = Ideal.span {a} := by
    ext r
    simp only [RingHom.mem_ker, f, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨e.symm s, ?_⟩
      apply e.injective
      rw [map_mul, e.apply_symm_apply]
      exact hs
    · rintro ⟨t, ht⟩
      refine ⟨e t, ?_⟩
      change e r = e a * e t
      rw [ht, map_mul]
  let qEquiv : (R ⧸ Ideal.span {a}) ≃ₗ[R] (S ⧸ Ideal.span {e a}) :=
    LinearEquiv.ofBijective
      { toFun := Ideal.Quotient.lift (Ideal.span {a}) f (fun r hr => by rw [← hf_ker] at hr; exact hr)
        map_add' := fun x y => by
          induction x using Quotient.inductionOn' with | h x =>
          induction y using Quotient.inductionOn' with | h y =>
          exact map_add f x y
        map_smul' := fun r x => by
          induction x using Quotient.inductionOn' with | h x =>
          exact map_mul f r x }
      ⟨by
        intro x y hxy
        induction x using Quotient.inductionOn' with | h x =>
        induction y using Quotient.inductionOn' with | h y =>
        change f x = f y at hxy
        have hsub : x - y ∈ RingHom.ker f := by rw [RingHom.mem_ker, map_sub, hxy, sub_self]
        rw [hf_ker] at hsub
        exact Ideal.Quotient.eq.mpr hsub,
       by
        intro y
        induction y using Quotient.inductionOn' with | h s =>
        refine ⟨Ideal.Quotient.mk _ (e.symm s), ?_⟩
        change Ideal.Quotient.mk _ (e (e.symm s)) = Ideal.Quotient.mk _ s
        rw [e.apply_symm_apply]⟩
  exact qEquiv.symm.length_eq

private lemma zeros_rawMap_of_isIso {C V : Scheme.{0}} (f : C ⟶ V) [IsIso f] (s : V.Raw) :
    Numerical.zeros (f.rawMap s) = Numerical.zeros s := by
  let eTop : C ≃ V := (Scheme.Hom.homeomorph f).toEquiv
  unfold Numerical.zeros
  rw [← finsum_comp_equiv eTop.symm]
  refine finsum_congr fun y => ?_
  have hfy : f (eTop.symm y) = y := eTop.apply_symm_apply y
  have hbij : Function.Bijective (f.mapOs (eTop.symm y)) :=
    ConcreteCategory.bijective_of_isIso (f.stalkMap (eTop.symm y))
  let stalkIso : V.Os (f (eTop.symm y)) ≃+* C.Os (eTop.symm y) :=
    RingEquiv.ofBijective (f.mapOs (eTop.symm y)) hbij
  have hst : ∀ a, stalkIso a = f.mapOs (eTop.symm y) a := fun _ => rfl
  have hlen : Module.length (C.Os (eTop.symm y))
      (C.Os (eTop.symm y) ⧸ Ideal.span {f.rawMap s (eTop.symm y)}) =
      Module.length (V.Os (f (eTop.symm y)))
      (V.Os (f (eTop.symm y)) ⧸ Ideal.span {s (f (eTop.symm y))}) := by
    rw [f.rawMap_apply, ← hst]
    exact module_length_quotient_of_ringEquiv stalkIso (s (f (eTop.symm y)))
  rw [hlen, hfy]

private lemma degree_lineMap_of_isIso {k : Type} [Field k] [IsAlgClosed k]
    {C V : Scheme.{0}} [IsIntegral C] [IsIntegral V]
    (πV : V ⟶ Sp k) [IsProjective πV] (hdimC : topologicalKrullDim C = 1)
    (f : C ⟶ V) [IsIso f] (L : V.Line) :
    Numerical.degree (f.lineMap L) = Numerical.degree L := by
  have : IsClosedImmersion f := inferInstance
  have : IsProjective (f ≫ πV) := IsProjective.comp_isClosedImmersion f πV
  obtain ⟨M, s, t, hs, hsne, ht, htne, hdeg⟩ := Numerical.degree_spec πV L
  have hisDeg : Numerical.IsDegree (f.lineMap L) (Numerical.degree L) := by
    refine ⟨f.lineMap M, f.rawMap s, f.rawMap t, ?_, ?_, ht.pull f, ?_, ?_⟩
    · rw [← map_mul]; exact hs.pull f
    · intro x h0
      rw [f.rawMap_apply] at h0
      have hinj : Function.Injective (f.mapOs x) :=
        (ConcreteCategory.bijective_of_isIso (f.stalkMap x)).1
      exact hsne (f x) (hinj (h0.trans (map_zero (f.mapOs x)).symm))
    · intro x h0
      rw [f.rawMap_apply] at h0
      have hinj : Function.Injective (f.mapOs x) :=
        (ConcreteCategory.bijective_of_isIso (f.stalkMap x)).1
      exact htne (f x) (hinj (h0.trans (map_zero (f.mapOs x)).symm))
    · rw [zeros_rawMap_of_isIso f s, zeros_rawMap_of_isIso f t]
      exact hdeg
  exact (Numerical.isDegree_iff (f ≫ πV) hdimC).mp hisDeg

private lemma isIso_of_closedImmersion_dim_one {V C : Scheme.{0}} [IsIntegral V] [IsIntegral C]
    (hdimV : topologicalKrullDim V = 1) (hdimC : topologicalKrullDim C = 1)
    (i : C ⟶ V) [IsClosedImmersion i] : IsIso i := by
  have hhtV : Order.height (genericPoint V) = 1 := by
    have h := Scheme.dim_eq_height (x := genericPoint V)
      (fun y => (genericPoint_spec V).specializes trivial)
    rw [hdimV] at h
    exact_mod_cast h.symm
  have hhtC : Order.height (genericPoint C) = 1 := by
    have h := Scheme.dim_eq_height (x := genericPoint C)
      (fun y => (genericPoint_spec C).specializes trivial)
    rw [hdimC] at h
    exact_mod_cast h.symm
  have hgen : i (genericPoint C) = genericPoint V := by
    by_contra hne
    have hle : i (genericPoint C) ≤ genericPoint V := (genericPoint_spec V).specializes trivial
    have hlt : i (genericPoint C) < genericPoint V :=
      lt_iff_le_not_ge.mpr ⟨hle, fun hge => hne (Specializes.antisymm hge hle).eq⟩
    have hlt_ht := Order.height_strictMono hlt
      (by rw [i.height_of_isClosedImmersion, hhtC]; exact ENat.one_lt_top)
    rw [i.height_of_isClosedImmersion, hhtC, hhtV] at hlt_ht
    exact lt_irrefl _ hlt_ht
  have hdom : IsDominant i := by
    rw [isDominant_iff, DenseRange]
    intro x
    exact ((genericPoint_spec V).specializes trivial).mem_closed isClosed_closure
      (subset_closure ⟨genericPoint C, hgen⟩)
  have : IsSchemeTheoreticallyDominant i := IsSchemeTheoreticallyDominant.of_isDominant i
  exact IsSchemeTheoreticallyDominant.isIso i

/-- On a smooth projective integral curve over an algebraically closed field, any nonzero
regular section of a non-big line bundle is nowhere vanishing. -/
theorem no_zeros_of_not_big {k : Type} [Field k] [IsAlgClosed k]
    {V : Scheme.{0}} [IsIntegral V] (πV : V ⟶ Sp k) [IsProjective πV] [Smooth πV]
    (hdim : topologicalKrullDim V = 1) {M : V.Line} (hnb : ¬ Big M)
    {s : V.Raw} (hs : M.Reg s) (hne : s ≠ 0) (x : V) :
    IsUnit (s x) := by
  have : Nontrivial V := Numerical.nontrivial_of_dim (by rw [hdim]; exact zero_lt_one)
  by_contra hnu
  have hM_pos : (0 : ℝ) < (Numerical.degree M : ℝ) := by
    have hfz := Numerical.finiteZeros πV hdim.le hs hne
    have hz : 0 < Numerical.zeros s := hfz.pos x hnu
    rw [Numerical.degree_eq_zeros πV hdim hs hne]
    exact_mod_cast hz
  obtain ⟨H, hH⟩ := IsProjective.exists_isVeryAmple πV
  have hH_big : Big H := (Numerical.ample_of_very hH).big
  have hH_pos : (0 : ℝ) < (Numerical.degree H : ℝ) := by
    exact_mod_cast Numerical.degree_pos πV hdim hH
  obtain ⟨F, hFH, hFM, _⟩ := Numerical.separator πV hH_big hnb
  let r : ℝ := (Numerical.degree M : ℝ) / (Numerical.degree H : ℝ)
  have hnum : numClass M = r • numClass H := by
    refine Subtype.ext (funext fun t => ?_)
    have : IsIntegral t.C := t.integral
    have : IsClosedImmersion t.i := t.closed
    have : IsIso t.i := isIso_of_closedImmersion_dim_one hdim t.dim t.i
    change (Numerical.degree (t.i.lineMap M) : ℝ) = r * (Numerical.degree (t.i.lineMap H) : ℝ)
    rw [degree_lineMap_of_isIso πV t.dim t.i M, degree_lineMap_of_isIso πV t.dim t.i H]
    exact (div_mul_cancel₀ _ hH_pos.ne').symm
  have hF_pos : 0 < F (numClass M) := by
    rw [hnum, map_smul, hFH, smul_eq_mul, mul_one]
    exact div_pos hM_pos hH_pos
  linarith

end NoZeros

/-! ## Section 2 · Logarithmic Differentials, Unramifiedness off `B`, and Abhyankar Cover -/

section CurveAbhyankar

private lemma smoothN_one_of_dim_one {k : Type} [Field k]
    {V : Scheme.{0}} [IsIntegral V] (πV : V ⟶ Sp k) [Smooth πV]
    (hdim : topologicalKrullDim V = 1) :
    SmoothN πV 1 := by
  obtain ⟨n, hn⟩ := constRdim πV
  have hdim_n : topologicalKrullDim V = (n : WithBot ℕ∞) := by
    simpa using Numerical.Pure.dim (show Numerical.Pure πV n from hn)
  rw [hdim] at hdim_n
  have hn1 : n = 1 := by exact_mod_cast hdim_n.symm
  subst hn1
  exact ⟨inferInstance, hn⟩

private lemma smoothOfRelativeDimension_one_of_smoothN {k : Type} [Field k]
    {V : Scheme.{0}} (πV : V ⟶ Sp k) (h1 : SmoothN πV 1) :
    SmoothOfRelativeDimension 1 πV :=
  Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨h1.smooth, h1.rdim⟩

private lemma not_isField_os_of_ne_genericPoint {V : Scheme.{0}} [IsIntegral V]
    {x : V} (hx : x ≠ genericPoint V) : ¬ IsField (V.Os x) := by
  intro hf
  let : Field (V.Os x) := hf.toField
  have eq := Scheme.pt.support_map (V.ptOs x) (V.toFn x)
  rw [Scheme.map_toFn, Scheme.support_ptFn, Scheme.pt.support_ptOs] at eq
  exact hx eq.symm

private lemma dvr_of_ne_genericPoint {k : Type} [Field k]
    {V : Scheme.{0}} [IsIntegral V] (πV : V ⟶ Sp k) (h1 : SmoothN πV 1)
    {x : V} (hx : x ≠ genericPoint V) :
    IsDiscreteValuationRing (V.Os x) := by
  have : Smooth πV := h1.smooth
  have : SmoothOfRelativeDimension 1 πV := smoothOfRelativeDimension_one_of_smoothN πV h1
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian πV
  have : IsNoetherianRing (V.Os x) := inferInstanceAs (IsNoetherianRing (V.presheaf.stalk x))
  have : IsDomain (V.Os x) := inferInstanceAs (IsDomain (V.presheaf.stalk x))
  have hval : ValuationRing (V.Os x) :=
    OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve.valuation_stalk πV x
  exact ((IsDiscreteValuationRing.TFAE (V.Os x) (not_isField_os_of_ne_genericPoint hx)).out 2 1).mp hval

private lemma exists_residue_const_of_ne_genericPoint {k : Type} [Field k] [IsAlgClosed k]
    {V : Scheme.{0}} [IsIntegral V] (πV : V ⟶ Sp k) [LocallyOfFiniteType πV]
    (hdim : topologicalKrullDim V = 1) {x : V} (hx : x ≠ genericPoint V) (a : V.Os x) :
    ∃ c : k, a - πV.spOs x c ∈ IsLocalRing.maximalIdeal (V.Os x) := by
  let : Algebra k (V.Os x) := (πV.spOs x).toAlgebra
  let R := IsLocalRing.ResidueField (V.Os x)
  have hhtV : Order.height (genericPoint V) = 1 := by
    have h := Scheme.dim_eq_height (x := genericPoint V)
      (fun y => (genericPoint_spec V).specializes trivial)
    rw [hdim] at h
    exact_mod_cast h.symm
  have hle : x ≤ genericPoint V := (genericPoint_spec V).specializes trivial
  have hlt_x : x < genericPoint V :=
    lt_iff_le_not_ge.mpr ⟨hle, fun hge => hx (Specializes.antisymm hge hle).eq⟩
  have hht_lt : Order.height x < 1 := by
    rw [← hhtV]
    exact Order.height_strictMono hlt_x
      (lt_of_le_of_lt (Order.height_mono hle) (by rw [hhtV]; exact ENat.one_lt_top))
  have hht0 : Order.height x = 0 := (Order.lt_one_iff).mp hht_lt
  rw [πV.height_eq_trdeg, Scheme.ptRes_def, Scheme.pt.pt_map,
    πV.pt_ptOs_sp, Sp.toRingHom_map, Sp.toRingHom_pt] at hht0
  change (algebraMap k R).trdegENat = 0 at hht0
  rw [RingHom.trdegENat_algebraMap, Cardinal.toENat_eq_zero] at hht0
  have : Algebra.IsAlgebraic k R := trdeg_eq_zero_iff.mp hht0
  have hsurj : Function.Surjective (algebraMap k R) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  obtain ⟨c, hc⟩ := hsurj (IsLocalRing.residue (V.Os x) a)
  refine ⟨c, ?_⟩
  rw [← IsLocalRing.ker_residue, RingHom.mem_ker, map_sub]
  change IsLocalRing.residue (V.Os x) a - algebraMap k R c = 0
  rw [hc, sub_self]

/-- In a DVR `R` with 1-dimensional `Ω[R/k]`, any `y ∈ m_R` whose derivative is a unit
multiple of the basis vector is a uniformizer (`Irreducible y`). -/
private lemma isUniformizer_of_deriv_isUnit {k R : Type*} [Field k] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra k R]
    (b : Module.Basis (Fin 1) R (KaehlerDifferential k R))
    {y : R} (hy_m : y ∈ IsLocalRing.maximalIdeal R)
    (hy_u : IsUnit (b.repr (KaehlerDifferential.D k R y) 0)) :
    Irreducible y := by
  have hy_ne : y ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hy_u
    exact not_isUnit_zero hy_u
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hy_ne hϖ
  obtain ⟨u, hu⟩ := hn.symm
  have hϖ_m : ϖ ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hu
    exact ((IsLocalRing.mem_maximalIdeal y).mp hy_m) (hu ▸ u.isUnit)
  by_cases hn1 : n = 1
  · subst hn1
    rw [pow_one] at hu
    refine ⟨fun hyu => hϖ.not_isUnit (isUnit_of_mul_isUnit_left (hu.symm ▸ hyu)), fun a b hab => ?_⟩
    have hmul : ϖ = a * (b * u.inv) := by
      have h1 : ϖ * (u : R) = a * b := hu.trans hab
      calc ϖ = ϖ * ((u : R) * u.inv) := by rw [u.val_inv, mul_one]
        _ = (ϖ * (u : R)) * u.inv := by rw [mul_assoc]
        _ = a * (b * u.inv) := by rw [h1, mul_assoc]
    rcases hϖ.isUnit_or_isUnit hmul with ha | hbu
    · exact Or.inl ha
    · exact Or.inr (isUnit_of_mul_isUnit_left hbu)
  · exfalso
    have hn2 : 2 ≤ n := by omega
    set a : R := ϖ ^ (n - 2) * (u : R)
    have hy_fac : y = ϖ * (ϖ * a) := by
      rw [← hu]; dsimp only [a]
      rw [← mul_assoc, ← mul_assoc, ← sq, ← pow_add, Nat.add_sub_cancel' hn2]
    have hD : KaehlerDifferential.D k R y =
        ϖ • (a • KaehlerDifferential.D k R ϖ + KaehlerDifferential.D k R (ϖ * a)) := by
      rw [hy_fac, Derivation.leibniz, smul_add, smul_smul, mul_comm ϖ a, add_comm]
    have hrepr : b.repr (KaehlerDifferential.D k R y) 0 =
        ϖ * b.repr (a • KaehlerDifferential.D k R ϖ + KaehlerDifferential.D k R (ϖ * a)) 0 := by
      rw [hD, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hmem : b.repr (KaehlerDifferential.D k R y) 0 ∈ IsLocalRing.maximalIdeal R := by
      rw [hrepr]
      exact Ideal.mul_mem_right _ _ hϖ_m
    exact ((IsLocalRing.mem_maximalIdeal _).mp hmem) hy_u

/-- A DVR subring of its fraction field is maximal among proper subrings. -/
private lemma dvr_subring_eq_of_le {F R₀ : Type*} [Field F] [CommRing R₀] [IsDomain R₀]
    [IsDiscreteValuationRing R₀]
    (R₁ : Subring F) (e₀ : R₀ ≃+* R₁)
    (R₂ : Subring F) (hle : R₁ ≤ R₂) (hne : R₂ ≠ ⊤)
    (hfrac : ∀ z : F, z ∈ R₁ ∨ z⁻¹ ∈ R₁) :
    R₁ = R₂ := by
  refine le_antisymm hle ?_
  intro y hy2
  by_contra hy1
  have hy_ne : y ≠ 0 := fun h0 => hy1 (h0 ▸ R₁.zero_mem)
  have hyinv1 : y⁻¹ ∈ R₁ := (hfrac y).resolve_left hy1
  have hyinv_nu : ¬ IsUnit (e₀.symm ⟨y⁻¹, hyinv1⟩) := by
    intro hu
    obtain ⟨w, hw⟩ := hu
    have hw_val : ((e₀ w.inv : R₁) : F) = y := by
      have h1 : ((e₀ w.val : R₁) : F) * ((e₀ w.inv : R₁) : F) = 1 := by
        have := congrArg (fun a : R₁ => (a : F)) (show e₀ w.val * e₀ w.inv = 1 by
          rw [← map_mul, w.val_inv, map_one])
        exact this
      have h2 : ((e₀ w.val : R₁) : F) = y⁻¹ := by
        have := congrArg (fun a : R₁ => (a : F)) (show e₀ w.val = ⟨y⁻¹, hyinv1⟩ by
          rw [hw, e₀.apply_symm_apply])
        exact this
      rw [h2] at h1
      calc ((e₀ w.inv : R₁) : F) = y * (y⁻¹ * ((e₀ w.inv : R₁) : F)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hy_ne, one_mul]
        _ = y * 1 := by rw [h1]
        _ = y := mul_one y
    exact hy1 (hw_val ▸ (e₀ w.inv).2)
  obtain ⟨ϖ₀, hϖ₀⟩ := IsDiscreteValuationRing.exists_irreducible R₀
  let ϖ : R₁ := e₀ ϖ₀
  have hϖ_ne : (ϖ : F) ≠ 0 := fun h0 => hϖ₀.ne_zero (e₀.injective (by rw [map_zero]; exact Subtype.ext h0))
  have hyinv_ne : e₀.symm ⟨y⁻¹, hyinv1⟩ ≠ 0 := fun h0 =>
    inv_ne_zero hy_ne (congrArg Subtype.val (show (⟨y⁻¹, hyinv1⟩ : R₁) = 0 by
      simpa only [e₀.apply_symm_apply, map_zero] using congrArg e₀ h0))
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hyinv_ne hϖ₀
  obtain ⟨u₀, hu₀⟩ := hn.symm
  have hu : (ϖ : F) ^ n * ((e₀ u₀.val : R₁) : F) = y⁻¹ := by
    have h1 := congrArg (fun a : R₀ => ((e₀ a : R₁) : F)) hu₀
    simpa only [map_mul, map_pow, e₀.apply_symm_apply, Subring.coe_mul, Subring.coe_pow] using h1
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    rw [pow_zero, one_mul] at hu₀
    exact hyinv_nu (hu₀ ▸ u₀.isUnit)
  have hϖ_inv2 : (ϖ : F)⁻¹ ∈ R₂ := by
    have hcalc : (ϖ : F)⁻¹ = (ϖ : F) ^ (n - 1) * ((e₀ u₀.val : R₁) : F) * y := by
      have hmul : (ϖ : F) * ((ϖ : F) ^ (n - 1) * ((e₀ u₀.val : R₁) : F) * y) = 1 := by
        calc (ϖ : F) * ((ϖ : F) ^ (n - 1) * ((e₀ u₀.val : R₁) : F) * y)
            = ((ϖ : F) ^ n * ((e₀ u₀.val : R₁) : F)) * y := by
                rw [← mul_assoc, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn1]
          _ = y⁻¹ * y := by rw [hu]
          _ = 1 := inv_mul_cancel₀ hy_ne
      exact inv_eq_of_mul_eq_one_right hmul
    rw [hcalc]
    exact R₂.mul_mem (R₂.mul_mem (R₂.pow_mem (hle ϖ.2) _) (hle (e₀ u₀.val).2)) hy2
  apply hne
  rw [eq_top_iff]
  intro z _
  by_cases hz1 : z ∈ R₁
  · exact hle hz1
  · have hz_ne : z ≠ 0 := fun h0 => hz1 (h0 ▸ R₁.zero_mem)
    have hzinv1 : z⁻¹ ∈ R₁ := (hfrac z).resolve_left hz1
    have hzinv_ne : e₀.symm ⟨z⁻¹, hzinv1⟩ ≠ 0 := fun h0 =>
      inv_ne_zero hz_ne (congrArg Subtype.val (show (⟨z⁻¹, hzinv1⟩ : R₁) = 0 by
        simpa only [e₀.apply_symm_apply, map_zero] using congrArg e₀ h0))
    obtain ⟨m, hm⟩ := IsDiscreteValuationRing.associated_pow_irreducible hzinv_ne hϖ₀
    obtain ⟨v₀, hv₀⟩ := hm.symm
    have hval : (ϖ : F) ^ m * ((e₀ v₀.val : R₁) : F) = z⁻¹ := by
      have h1 := congrArg (fun a : R₀ => ((e₀ a : R₁) : F)) hv₀
      simpa only [map_mul, map_pow, e₀.apply_symm_apply, Subring.coe_mul, Subring.coe_pow] using h1
    have hv_inv_eq : ((e₀ v₀.val : R₁) : F) * ((e₀ v₀.inv : R₁) : F) = 1 := by
      have := congrArg (fun a : R₁ => (a : F)) (show e₀ v₀.val * e₀ v₀.inv = 1 by
        rw [← map_mul, v₀.val_inv, map_one])
      exact this
    have hz_eq : z = ((e₀ v₀.inv : R₁) : F) * ((ϖ : F)⁻¹) ^ m := by
      have hmul : z⁻¹ * (((e₀ v₀.inv : R₁) : F) * ((ϖ : F)⁻¹) ^ m) = 1 := by
        rw [← hval, inv_pow]
        calc (ϖ : F) ^ m * ((e₀ v₀.val : R₁) : F) * (((e₀ v₀.inv : R₁) : F) * ((ϖ : F) ^ m)⁻¹)
            = ((ϖ : F) ^ m * ((ϖ : F) ^ m)⁻¹) * (((e₀ v₀.val : R₁) : F) * ((e₀ v₀.inv : R₁) : F)) := by ring
          _ = 1 * 1 := by rw [mul_inv_cancel₀ (pow_ne_zero m hϖ_ne), hv_inv_eq]
          _ = 1 := one_mul 1
      have := congrArg (z * ·) hmul
      rw [← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul, mul_one] at this
      exact this.symm
    rw [hz_eq]
    exact R₂.mul_mem (hle (e₀ v₀.inv).2) (R₂.pow_mem hϖ_inv2 m)

/-- Over an algebraically closed field `k`, any algebraic element of an extension field `F`
lies in the image of `algebraMap k F`. -/
private lemma exists_eq_algebraMap_of_isAlgebraic {k F : Type*} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] {g : F} (hg : IsAlgebraic k g) :
    ∃ c : k, algebraMap k F c = g := by
  have : FiniteDimensional k (IntermediateField.adjoin k ({g} : Set F)) :=
    IntermediateField.adjoin.finiteDimensional hg.isIntegral
  have : Algebra.IsIntegral k (IntermediateField.adjoin k ({g} : Set F)) :=
    Algebra.IsIntegral.of_finite k _
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
    (K := IntermediateField.adjoin k ({g} : Set F))).2
    ⟨g, IntermediateField.subset_adjoin k _ (Set.mem_singleton g)⟩
  exact ⟨c, congrArg Subtype.val hc⟩

/-- A nonconstant rational function on a proper integral variety over an algebraically closed
char-0 field has at least one pole. -/
private lemma exists_pole_of_nonconst {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {V : Scheme.{0}} [IsIntegral V] (πV : V ⟶ Sp k) [IsProjective πV]
    {g : V.Fn} (hg : ∀ c : k, g ≠ πV.spFn c) :
    ∃ x : V, g ∉ V.fnLocal x := by
  have : IsProper πV := IsProjective.isProper πV
  let : Algebra k V.Fn := πV.spFn.toAlgebra
  by_contra hall
  push Not at hall
  let R : Subalgebra k V.Fn :=
    { carrier := {f : V.Fn | ∀ x : V, f ∈ V.fnLocal x}
      mul_mem' := fun ha hb x => mul_mem (ha x) (hb x)
      one_mem' := fun x => one_mem (V.fnLocal x)
      add_mem' := fun ha hb x => add_mem (ha x) (hb x)
      zero_mem' := fun x => zero_mem (V.fnLocal x)
      algebraMap_mem' := fun c x => πV.spFn_mem x c }
  have hle : R.toSubmodule ≤ Volume.sections πV (1 : V.Line) := by
    intro f hf
    exact regular_everywhere_iff.mp fun x => regular_one.mpr (hf x)
  have hfin_sec : Module.Finite k (Volume.sections πV (1 : V.Line)) :=
    Volume.finite_sections πV (1 : V.Line)
  have hfin_R : Module.Finite k R := Submodule.finiteDimensional_of_le hle
  have hint_R : Algebra.IsIntegral k R := Algebra.IsIntegral.of_finite k R
  have hg_int : IsIntegral k (⟨g, hall⟩ : R) := hint_R.isIntegral ⟨g, hall⟩
  have hg_alg : IsAlgebraic k g := (by simpa using hg_int.map R.val : IsIntegral k g).isAlgebraic
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_isAlgebraic hg_alg
  exact hg c hc.symm

/-- Derivation of integer powers in a field. -/
private lemma kaehler_D_zpow {k F : Type*} [Field k] [Field F] [Algebra k F]
    {y : F} (hy : y ≠ 0) (n : ℤ) :
    KaehlerDifferential.D k F (y ^ n) = ((n : F) * y ^ (n - 1)) • KaehlerDifferential.D k F y := by
  have hnat : ∀ m : ℕ,
      KaehlerDifferential.D k F (y ^ m) = ((m : F) * y ^ ((m : ℤ) - 1)) • KaehlerDifferential.D k F y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Derivation.leibniz, ih, smul_smul]
      have h1 : y * ((m : F) * y ^ ((m : ℤ) - 1)) = (m : F) * y ^ (m : ℤ) := by
        calc y * ((m : F) * y ^ ((m : ℤ) - 1))
            = (m : F) * (y ^ (1 : ℤ) * y ^ ((m : ℤ) - 1)) := by rw [zpow_one]; ring
          _ = (m : F) * y ^ (m : ℤ) := by rw [← zpow_add₀ hy]; ring_nf
      rw [h1, ← add_smul]
      congr 1
      push_cast
      rw [add_sub_cancel_right, zpow_natCast]
      ring
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    exact hnat m
  | negSucc m =>
    set k' : ℕ := m + 1
    have hmul : y ^ k' * y ^ (-(k' : ℤ)) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hy, add_neg_cancel, zpow_zero]
    have hD := congrArg (KaehlerDifferential.D k F) hmul
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, hnat k', smul_smul] at hD
    have h2 : y ^ k' • KaehlerDifferential.D k F (y ^ (-(k' : ℤ))) =
        -((y ^ (-(k' : ℤ)) * ((k' : F) * y ^ ((k' : ℤ) - 1))) • KaehlerDifferential.D k F y) :=
      eq_neg_of_add_eq_zero_left hD
    have h3 := congrArg ((y ^ k')⁻¹ • ·) h2
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero k' hy), one_smul, smul_neg, smul_smul] at h3
    rw [Int.negSucc_eq, show -((m : ℤ) + 1) = -(k' : ℤ) by rfl, h3, ← neg_smul]
    congr 1
    rw [← zpow_natCast, ← zpow_neg]
    push_cast [k']
    have he1 : y ^ (-((m : ℤ) + 1)) * (y ^ (-((m : ℤ) + 1)) * (((m : F) + 1) * y ^ ((m : ℤ) + 1 - 1))) =
        ((m : F) + 1) * (y ^ (-((m : ℤ) + 1)) * (y ^ (-((m : ℤ) + 1)) * y ^ ((m : ℤ) + 1 - 1))) := by ring
    rw [he1, ← zpow_add₀ hy, ← zpow_add₀ hy]
    have hexp : -((m : ℤ) + 1) + (-((m : ℤ) + 1) + ((m : ℤ) + 1 - 1)) = -((m : ℤ) + 1) - 1 := by omega
    rw [hexp]; ring

/-- Local coordinate formula for `f_g = g⁻¹ * genericVolume ![g] * atGen (boundarySection B)`
at any point `x : V` of a smooth SNC curve. -/
private lemma dlog_local_formula {k : Type} [Field k]
    {V : Scheme.{0}} [IsIntegral V] (πV : V ⟶ Sp k)
    {B : Set V} (hSNC : SNC πV B) (h1 : SmoothN πV 1) (g : V.Fn) (x : V) :
    letI := πV.spFn.toAlgebra
    letI := (πV.spOs x).toAlgebra
    ∃ (t : V.Os x) (_ : IsLogChart πV B x ![t]) (u : V.Rawˣ)
      (b_os : Module.Basis (Fin 1) (V.Os x) (KaehlerDifferential k (V.Os x))),
      b_os 0 = KaehlerDifferential.D k (V.Os x) t ∧
      ∀ (lam : V.Fn),
        KaehlerDifferential.D k V.Fn g = lam • KaehlerDifferential.D k V.Fn (V.toFn x t) →
        (logCanonical πV B).coeff x * (g⁻¹ * h1.genericVolume ![g] * V.atGen (boundarySection B)) =
          V.toFn x (u.val x) * (V.toFn x t * lam * g⁻¹) := by
  let : Algebra k V.Fn := πV.spFn.toAlgebra
  let : Algebra k (V.Os x) := (πV.spOs x).toAlgebra
  obtain ⟨z, hz⟩ := hSNC.exists_logChart x (h1.rdim x)
  have hz_eq : z = ![z 0] := funext fun i => by fin_cases i; rfl
  rw [hz_eq] at hz
  obtain ⟨u, hu_reg, hu_eq⟩ := h1.frame_atGen hSNC.nc.isCartier hz
  have hprod_eq : (∏ i : Fin 1, V.toFn x (![z 0] i)) = V.toFn x (z 0) := by simp
  rw [hprod_eq] at hu_eq
  have hfc := (Sp.chart_iff.mp hz.chart).2
  rw [πV.pt_ptOs_sp, Sp.toRingHom_pt] at hfc
  have hfc' : (algebraMap k (V.Os x)).FormalChart ![z 0] := hfc
  refine ⟨z 0, hz, u, hfc'.basis, hfc'.basis_apply 0, ?_⟩
  intro lam hlam
  obtain ⟨bF, cF, _, hbF⟩ := h1.genericVolume_det
  have hvol_eq : h1.genericVolume ![g] = lam * h1.genericVolume (V.toFn x ∘ ![z 0]) := by
    rw [hbF ![g], hbF (V.toFn x ∘ ![z 0])]
    have hcomp : KaehlerDifferential.D k V.Fn ∘ ![g] =
        fun i : Fin 1 => lam • (KaehlerDifferential.D k V.Fn ∘ (V.toFn x ∘ ![z 0])) i := by
      funext i; fin_cases i; exact hlam
    rw [hcomp, bF.det.map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, smul_eq_mul]
    ring
  have hfg_eq : g⁻¹ * h1.genericVolume ![g] * V.atGen (boundarySection B) =
      g⁻¹ * lam * (V.toFn x (z 0) * V.atGen u.val) := by
    rw [hvol_eq]
    calc g⁻¹ * (lam * h1.genericVolume (V.toFn x ∘ ![z 0])) * V.atGen (boundarySection B)
        = g⁻¹ * lam * (h1.genericVolume (V.toFn x ∘ ![z 0]) * V.atGen (boundarySection B)) := by ring
      _ = g⁻¹ * lam * (V.toFn x (z 0) * V.atGen u.val) := by rw [hu_eq]
  rw [hu_reg.coeff_eq, hfg_eq]
  have hu_gen_ne : V.atGen u.val ≠ 0 := V.atGen_unit_ne_zero u
  field_simp [hu_gen_ne]

private lemma kaehler_D_toFn_smul {k : Type} [Field k]
    {V : Scheme.{0}} [IsIntegral V] (πV : V ⟶ Sp k) (x : V) (t a a' : V.Os x) :
    letI := πV.spFn.toAlgebra
    letI := (πV.spOs x).toAlgebra
    KaehlerDifferential.D k (V.Os x) a = a' • KaehlerDifferential.D k (V.Os x) t →
    KaehlerDifferential.D k V.Fn (V.toFn x a) =
      (V.toFn x a') • KaehlerDifferential.D k V.Fn (V.toFn x t) := by
  let : Algebra k V.Fn := πV.spFn.toAlgebra
  let : Algebra k (V.Os x) := (πV.spOs x).toAlgebra
  have : IsScalarTower k (V.Os x) V.Fn := IsScalarTower.of_algebraMap_eq fun c =>
    (πV.toFn_spOs x c).symm
  intro hda
  have hmap := congrArg (KaehlerDifferential.map k k (V.Os x) V.Fn) hda
  rw [KaehlerDifferential.map_D, LinearMap.map_smul, KaehlerDifferential.map_D] at hmap
  exact hmap

/-- Local expansion of `f_g` at a boundary point `x ∈ B`. -/
private lemma dlog_case_B {k : Type} [Field k]
    {V : Scheme.{0}} [IsIntegral V] (πV : V ⟶ Sp k)
    {B : Set V} (hB_closed : IsClosed B) (hB_ne : B ≠ Set.univ) (hSNC : SNC πV B)
    (h1 : SmoothN πV 1) {g : V.Fn} (hg_ne : g ≠ 0) {x : V} (hxB : x ∈ B) :
    ∃ (t : V.Os x) (w : (V.Os x)ˣ) (n : ℤ) (u : V.Rawˣ) (w' : V.Os x),
      Irreducible t ∧
      g = V.toFn x w.val * (V.toFn x t) ^ n ∧
      (logCanonical πV B).coeff x * (g⁻¹ * h1.genericVolume ![g] * V.atGen (boundarySection B)) =
        V.toFn x (u.val x * (t * w' * w.inv + (n : V.Os x))) := by
  let : Algebra k V.Fn := πV.spFn.toAlgebra
  let : Algebra k (V.Os x) := (πV.spOs x).toAlgebra
  have hx_ne : x ≠ genericPoint V := by
    intro heq
    apply hB_ne
    exact Set.eq_univ_iff_forall.mpr fun y =>
      ((genericPoint_spec V).specializes trivial).mem_closed hB_closed (heq ▸ hxB)
  have : IsDiscreteValuationRing (V.Os x) := dvr_of_ne_genericPoint πV h1 hx_ne
  obtain ⟨t, hz, u, b_os, hb0, hcoeff⟩ := dlog_local_formula πV hSNC h1 g x
  have ht_nu : ¬ IsUnit t := by
    intro hu
    have hass : Associated (boundarySection B x) t := by
      simpa using hz.associated hSNC.nc.isCartier
    have hbu : IsUnit (boundarySection B x) := by
      obtain ⟨v, hv⟩ := hass
      exact isUnit_of_mul_isUnit_left (hv.symm ▸ hu)
    exact ((isUnit_boundarySection hB_closed hSNC.nc.isCartier).mp hbu) hxB
  have ht_irr : Irreducible t := by
    refine isUniformizer_of_deriv_isUnit b_os ((IsLocalRing.mem_maximalIdeal t).mpr ht_nu) ?_
    rw [← hb0, b_os.repr_self, Finsupp.single_eq_same]
    exact isUnit_one
  have ht_fn_ne : V.toFn x t ≠ 0 := hz.toFn_ne_zero 0
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (V.Os x)) g
  have hb_ne : (b : V.Os x) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, map_zero] at hab
    exact mul_ne_zero hg_ne ((map_ne_zero_iff _ (V.toFn_injective x)).mpr hb_ne) hab
  obtain ⟨na, hna⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha_ne ht_irr
  obtain ⟨nb, hnb'⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb_ne ht_irr
  obtain ⟨ua, hua⟩ := hna.symm
  obtain ⟨ub, hub⟩ := hnb'.symm
  let w : (V.Os x)ˣ := ua * ub⁻¹
  let n : ℤ := (na : ℤ) - (nb : ℤ)
  have hg_eq : g = V.toFn x w.val * (V.toFn x t) ^ n := by
    have hab' : g * V.toFn x b = V.toFn x a := hab
    rw [← hua, ← hub, map_mul, map_mul, map_pow, map_pow] at hab'
    have hub_ne : V.toFn x ub.val ≠ 0 := (ub.isUnit.map (V.toFn x)).ne_zero
    have hbu_inv : V.toFn x ub.inv = (V.toFn x ub.val)⁻¹ :=
      (inv_eq_of_mul_eq_one_right (by rw [← map_mul (V.toFn x), ub.val_inv, map_one])).symm
    have hw_val : V.toFn x w.val = V.toFn x ua.val * (V.toFn x ub.val)⁻¹ := by
      change V.toFn x (ua.val * ub.inv) = _
      rw [map_mul, hbu_inv]
    rw [hw_val]
    have hpow_ne : (V.toFn x t) ^ nb ≠ 0 := pow_ne_zero nb ht_fn_ne
    apply mul_right_cancel₀ (mul_ne_zero hpow_ne hub_ne)
    rw [hab']
    symm
    calc V.toFn x ua.val * (V.toFn x ub.val)⁻¹ * (V.toFn x t) ^ n *
            ((V.toFn x t) ^ nb * V.toFn x ub.val)
        = V.toFn x ua.val * ((V.toFn x ub.val)⁻¹ * V.toFn x ub.val) *
            ((V.toFn x t) ^ n * (V.toFn x t) ^ (nb : ℤ)) := by rw [zpow_natCast]; ring
      _ = V.toFn x ua.val * 1 * (V.toFn x t) ^ (n + (nb : ℤ)) := by
            rw [inv_mul_cancel₀ hub_ne, ← zpow_add₀ ht_fn_ne]
      _ = (V.toFn x t) ^ na * V.toFn x ua.val := by
            have hnn : n + (nb : ℤ) = (na : ℤ) := by dsimp only [n]; omega
            rw [hnn, zpow_natCast]; ring
  let w' : V.Os x := b_os.repr (KaehlerDifferential.D k (V.Os x) w.val) 0
  have hDw_os : KaehlerDifferential.D k (V.Os x) w.val = w' • KaehlerDifferential.D k (V.Os x) t := by
    have hsum := b_os.sum_repr (KaehlerDifferential.D k (V.Os x) w.val)
    simp only [Fin.sum_univ_one, hb0] at hsum
    exact hsum.symm
  have hDw_fn : KaehlerDifferential.D k V.Fn (V.toFn x w.val) =
      (V.toFn x w') • KaehlerDifferential.D k V.Fn (V.toFn x t) :=
    kaehler_D_toFn_smul πV x t w.val w' hDw_os
  have hDg : KaehlerDifferential.D k V.Fn g =
      ((V.toFn x t) ^ n * V.toFn x w' +
        V.toFn x w.val * ((n : V.Fn) * (V.toFn x t) ^ (n - 1))) •
      KaehlerDifferential.D k V.Fn (V.toFn x t) := by
    rw [hg_eq, Derivation.leibniz, hDw_fn, kaehler_D_zpow ht_fn_ne n, smul_smul, smul_smul,
      ← add_smul, add_comm]
  have hcf := hcoeff _ hDg
  refine ⟨t, w, n, u, w', ht_irr, hg_eq, ?_⟩
  rw [hcf, map_mul, map_add, map_mul, map_mul, map_intCast]
  congr 1
  have hw_ne : V.toFn x w.val ≠ 0 := (w.isUnit.map (V.toFn x)).ne_zero
  have hw_inv : V.toFn x w.inv = (V.toFn x w.val)⁻¹ :=
    (inv_eq_of_mul_eq_one_right (by rw [← map_mul (V.toFn x), w.val_inv, map_one])).symm
  rw [hw_inv, hg_eq, mul_inv, ← zpow_neg]
  have ht_cancel1 : V.toFn x t * (V.toFn x t) ^ n * (V.toFn x t) ^ (-n) = V.toFn x t := by
    rw [mul_assoc, ← zpow_add₀ ht_fn_ne, add_neg_cancel, zpow_zero, mul_one]
  have ht_cancel2 : V.toFn x t * (V.toFn x t) ^ (n - 1) * (V.toFn x t) ^ (-n) = 1 := by
    calc V.toFn x t * (V.toFn x t) ^ (n - 1) * (V.toFn x t) ^ (-n)
        = (V.toFn x t) ^ (1 : ℤ) * (V.toFn x t) ^ (n - 1) * (V.toFn x t) ^ (-n) := by rw [zpow_one]
      _ = (V.toFn x t) ^ ((1 : ℤ) + (n - 1) + -n) := by rw [← zpow_add₀ ht_fn_ne, ← zpow_add₀ ht_fn_ne]
      _ = 1 := by rw [show (1 : ℤ) + (n - 1) + -n = 0 by omega, zpow_zero]
  calc V.toFn x t * ((V.toFn x t) ^ n * V.toFn x w' +
          V.toFn x w.val * ((n : V.Fn) * (V.toFn x t) ^ (n - 1))) *
          ((V.toFn x w.val)⁻¹ * (V.toFn x t) ^ (-n))
      = (V.toFn x t * (V.toFn x t) ^ n * (V.toFn x t) ^ (-n)) * V.toFn x w' * (V.toFn x w.val)⁻¹ +
        (V.toFn x w.val * (V.toFn x w.val)⁻¹) * (n : V.Fn) *
          (V.toFn x t * (V.toFn x t) ^ (n - 1) * (V.toFn x t) ^ (-n)) := by ring
    _ = V.toFn x t * V.toFn x w' * (V.toFn x w.val)⁻¹ + (n : V.Fn) := by
          rw [ht_cancel1, ht_cancel2, mul_inv_cancel₀ hw_ne]; ring

/-- Local expansion of `f_g` at an interior point `x ∉ B`. -/
private lemma dlog_case_off {k : Type} [Field k]
    {V : Scheme.{0}} [IsIntegral V] (πV : V ⟶ Sp k)
    {B : Set V} (hB_closed : IsClosed B) (hSNC : SNC πV B)
    (h1 : SmoothN πV 1) {g : V.Fn} (hg_ne : g ≠ 0) {x : V} (hx : x ∉ B)
    (hg_reg : g ∈ V.fnLocal x) (hg_inv : g⁻¹ ∈ V.fnLocal x) :
    letI := (πV.spOs x).toAlgebra
    ∃ (t g_x g_x' g_inv : V.Os x) (u : V.Rawˣ)
      (b_os : Module.Basis (Fin 1) (V.Os x) (KaehlerDifferential k (V.Os x))),
      IsUnit t ∧ V.toFn x g_x = g ∧ IsUnit g_x ∧ g_x * g_inv = 1 ∧
      b_os.repr (KaehlerDifferential.D k (V.Os x) g_x) 0 = g_x' ∧
      (logCanonical πV B).coeff x * (g⁻¹ * h1.genericVolume ![g] * V.atGen (boundarySection B)) =
        V.toFn x (u.val x * (t * g_x' * g_inv)) := by
  let : Algebra k V.Fn := πV.spFn.toAlgebra
  let : Algebra k (V.Os x) := (πV.spOs x).toAlgebra
  obtain ⟨t, hz, u, b_os, hb0, hcoeff⟩ := dlog_local_formula πV hSNC h1 g x
  have ht_u : IsUnit t := hz.isUnit_off hB_closed hx 0
  obtain ⟨g_x, hgx⟩ := hg_reg
  obtain ⟨g_inv, hginv⟩ := hg_inv
  have hmul1 : g_x * g_inv = 1 := by
    apply V.toFn_injective x
    rw [map_mul, map_one, hgx, hginv, mul_inv_cancel₀ hg_ne]
  have hgx_u : IsUnit g_x := isUnit_iff_exists_inv.mpr ⟨g_inv, hmul1⟩
  let g_x' : V.Os x := b_os.repr (KaehlerDifferential.D k (V.Os x) g_x) 0
  have hDg_os : KaehlerDifferential.D k (V.Os x) g_x = g_x' • KaehlerDifferential.D k (V.Os x) t := by
    have hsum := b_os.sum_repr (KaehlerDifferential.D k (V.Os x) g_x)
    simp only [Fin.sum_univ_one, hb0] at hsum
    exact hsum.symm
  have hDg_fn : KaehlerDifferential.D k V.Fn g =
      (V.toFn x g_x') • KaehlerDifferential.D k V.Fn (V.toFn x t) := by
    rw [← hgx]
    exact kaehler_D_toFn_smul πV x t g_x g_x' hDg_os
  have hcf := hcoeff _ hDg_fn
  refine ⟨t, g_x, g_x', g_inv, u, b_os, ht_u, hgx, hgx_u, hmul1, rfl, ?_⟩
  rw [hcf, map_mul, map_mul, map_mul, hginv]

/-- Core dlog-section theorem on a smooth projective SNC curve `(V, B)` with
`¬ Big (logCanonical πV B)`: any nonconstant `g ∈ V.Fn \ k` that is a unit off `B` has
nonzero order at every `x ∈ B` and has a uniformizer `g - c` (`c ∈ kˣ`) at every closed `x ∉ B`. -/
theorem dlog_properties_of_not_big {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {V : Scheme.{0}} [IsIntegral V] (πV : V ⟶ Sp k) [IsProjective πV]
    {B : Set V} (hB_closed : IsClosed B) (hB_ne : B ≠ Set.univ) (hSNC : SNC πV B)
    (hdim : topologicalKrullDim V = 1) (hnb : ¬ Big (logCanonical πV B))
    {g : V.Fn} (hg_nonconst : ∀ c : k, g ≠ πV.spFn c)
    (hg_reg : ∀ x : V, x ∉ B → g ∈ V.fnLocal x)
    (hg_inv : ∀ x : V, x ∉ B → g⁻¹ ∈ V.fnLocal x) :
    (∀ x ∈ B, g ∉ V.fnLocal x ∨ g⁻¹ ∉ V.fnLocal x) ∧
    (∀ x : V, x ∉ B → x ≠ genericPoint V →
      ∃ (g_x : V.Os x) (c : k), V.toFn x g_x = g ∧ c ≠ 0 ∧
        Irreducible (g_x - πV.spOs x c)) := by
  have : Smooth πV := hSNC.smooth
  have : IsProper πV := IsProjective.isProper πV
  have h1 : SmoothN πV 1 := smoothN_one_of_dim_one πV hdim
  have hg_ne : g ≠ 0 := by simpa only [map_zero] using hg_nonconst 0
  set f_g : V.Fn := g⁻¹ * h1.genericVolume ![g] * V.atGen (boundarySection B)
  -- Step 1: `f_g` is regular everywhere
  have hreg_all : ∀ x : V, (logCanonical πV B).Regular x f_g := by
    intro x
    by_cases hxB : x ∈ B
    · obtain ⟨t, w, n, u, w', _, _, heq⟩ := dlog_case_B πV hB_closed hB_ne hSNC h1 hg_ne hxB
      exact ⟨u.val x * (t * w' * w.inv + (n : V.Os x)), heq.symm⟩
    · obtain ⟨t, g_x, g_x', g_inv, u, _, _, _, _, _, _, heq⟩ :=
        dlog_case_off πV hB_closed hSNC h1 hg_ne hxB (hg_reg x hxB) (hg_inv x hxB)
      exact ⟨u.val x * (t * g_x' * g_inv), heq.symm⟩
  -- Step 2: `f_g ≠ 0` (via existence of a pole `x₀ ∈ B` of `g`)
  have hfg_ne : f_g ≠ 0 := by
    obtain ⟨x₀, hx₀_pole⟩ := exists_pole_of_nonconst πV hg_nonconst
    have hx₀B : x₀ ∈ B := by
      by_contra hnotB
      exact hx₀_pole (hg_reg x₀ hnotB)
    obtain ⟨t, w, n, u, w', ht_irr, hg_eq, heq⟩ := dlog_case_B πV hB_closed hB_ne hSNC h1 hg_ne hx₀B
    have hn_ne : n ≠ 0 := by
      intro hn0
      apply hx₀_pole
      rw [hg_eq, hn0, zpow_zero, mul_one]
      exact V.toFn_mem x₀ w.val
    have hn_unit : IsUnit (n : V.Os x₀) := by
      have hnk : (n : k) ≠ 0 := Int.cast_ne_zero.mpr hn_ne
      have hcast : (n : V.Os x₀) = πV.spOs x₀ (n : k) := (map_intCast (πV.spOs x₀) n).symm
      rw [hcast]
      exact (isUnit_iff_ne_zero.mpr hnk).map (πV.spOs x₀)
    have hsum_unit : IsUnit (t * w' * w.inv + (n : V.Os x₀)) := by
      by_contra hnu
      have h1' : t * w' * w.inv + (n : V.Os x₀) ∈ IsLocalRing.maximalIdeal (V.Os x₀) :=
        (IsLocalRing.mem_maximalIdeal _).mpr hnu
      have h2 : t * w' * w.inv ∈ IsLocalRing.maximalIdeal (V.Os x₀) :=
        Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
          ((IsLocalRing.mem_maximalIdeal t).mpr ht_irr.not_isUnit))
      have h3 : (n : V.Os x₀) ∈ IsLocalRing.maximalIdeal (V.Os x₀) := by
        simpa using Ideal.sub_mem _ h1' h2
      exact ((IsLocalRing.mem_maximalIdeal _).mp h3) hn_unit
    have hprod_unit : IsUnit (u.val x₀ * (t * w' * w.inv + (n : V.Os x₀))) :=
      (Pi.isUnit_iff.mp u.isUnit x₀).mul hsum_unit
    intro hf0
    change (logCanonical πV B).coeff x₀ * f_g = _ at heq
    rw [hf0, mul_zero] at heq
    exact (hprod_unit.map (V.toFn x₀)).ne_zero heq.symm
  -- Step 3: Apply `no_zeros_of_not_big` to `s := (logCanonical πV B).extendFn f_g`
  set s : V.Raw := (logCanonical πV B).extendFn f_g
  have hs_reg : (logCanonical πV B).Reg s := fun x => (hreg_all x).regAt_extendFn
  have hs_ne : s ≠ 0 := by
    intro hs0
    apply hfg_ne
    rw [← atGen_extendFn (logCanonical πV B) f_g]
    change s (genericPoint V) = 0
    rw [hs0]; rfl
  have hs_unit : ∀ x : V, IsUnit (s x) := no_zeros_of_not_big πV hdim hnb hs_reg hs_ne
  refine ⟨?_, ?_⟩
  · -- Part (a)
    intro x hxB
    obtain ⟨t, w, n, u, w', ht_irr, hg_eq, heq⟩ := dlog_case_B πV hB_closed hB_ne hSNC h1 hg_ne hxB
    have hsx_eq : s x = u.val x * (t * w' * w.inv + (n : V.Os x)) := by
      apply V.toFn_injective x
      rw [(hreg_all x).toFn_extendFn, heq]
    have hsum_unit : IsUnit (t * w' * w.inv + (n : V.Os x)) :=
      isUnit_of_mul_isUnit_right (hsx_eq ▸ hs_unit x)
    have hn_ne : n ≠ 0 := by
      intro hn0
      rw [hn0, Int.cast_zero, add_zero] at hsum_unit
      have hmem : t * w' * w.inv ∈ IsLocalRing.maximalIdeal (V.Os x) :=
        Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
          ((IsLocalRing.mem_maximalIdeal t).mpr ht_irr.not_isUnit))
      exact ((IsLocalRing.mem_maximalIdeal _).mp hmem) hsum_unit
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ := hboth
    have hw_inv : V.toFn x w.inv = (V.toFn x w.val)⁻¹ :=
      (inv_eq_of_mul_eq_one_right (by rw [← map_mul (V.toFn x), w.val_inv, map_one])).symm
    have ht_fn_ne : V.toFn x t ≠ 0 := fun h0 => ht_irr.ne_zero (V.toFn_injective x (by rw [h0, map_zero]))
    rcases lt_or_gt_of_ne hn_ne with hlt | hgt
    · set m : ℕ := (-n).toNat
      have hmn : (m : ℤ) = -n := by omega
      have hwt : w.val = a₁ * t ^ m := by
        apply V.toFn_injective x
        rw [map_mul, map_pow, ha₁, hg_eq, mul_assoc, ← zpow_natCast, hmn,
          ← zpow_add₀ ht_fn_ne, add_neg_cancel, zpow_zero, mul_one]
      have hdvd : t ∣ w.val := by
        rw [hwt]; exact dvd_mul_of_dvd_right (dvd_pow_self t (by omega)) a₁
      exact ht_irr.not_isUnit (isUnit_of_dvd_unit hdvd w.isUnit)
    · set m : ℕ := n.toNat
      have hmn : (m : ℤ) = n := by omega
      have hwt : w.inv = a₂ * t ^ m := by
        apply V.toFn_injective x
        rw [map_mul, map_pow, ha₂, hg_eq, mul_inv, ← hw_inv, mul_assoc, ← zpow_natCast, hmn,
          ← zpow_neg, ← zpow_add₀ ht_fn_ne, neg_add_cancel, zpow_zero, mul_one]
      have hdvd : t ∣ w.inv := by
        rw [hwt]; exact dvd_mul_of_dvd_right (dvd_pow_self t (by omega)) a₂
      exact ht_irr.not_isUnit (isUnit_of_dvd_unit hdvd (w⁻¹).isUnit)
  · -- Part (b)
    intro x hxB hx_ne
    have : IsDiscreteValuationRing (V.Os x) := dvr_of_ne_genericPoint πV h1 hx_ne
    obtain ⟨t, g_x, g_x', g_inv, u, b_os, _, hgx, hgx_u, _, hgx'_eq, heq⟩ :=
      dlog_case_off πV hB_closed hSNC h1 hg_ne hxB (hg_reg x hxB) (hg_inv x hxB)
    have hsx_eq : s x = u.val x * (t * g_x' * g_inv) := by
      apply V.toFn_injective x
      rw [(hreg_all x).toFn_extendFn, heq]
    have hgx'_u : IsUnit g_x' :=
      isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right (hsx_eq ▸ hs_unit x)))
    obtain ⟨c, hc_m⟩ := exists_residue_const_of_ne_genericPoint πV hdim hx_ne g_x
    have hc_ne : c ≠ 0 := by
      rintro rfl
      rw [map_zero, sub_zero] at hc_m
      exact ((IsLocalRing.mem_maximalIdeal g_x).mp hc_m) hgx_u
    let : Algebra k (V.Os x) := (πV.spOs x).toAlgebra
    have hD_sub : KaehlerDifferential.D k (V.Os x) (g_x - πV.spOs x c) =
        KaehlerDifferential.D k (V.Os x) g_x := by
      rw [map_sub]
      change _ - KaehlerDifferential.D k (V.Os x) (algebraMap k (V.Os x) c) = _
      rw [Derivation.map_algebraMap, sub_zero]
    refine ⟨g_x, c, hgx, hc_ne, isUniformizer_of_deriv_isUnit b_os hc_m ?_⟩
    rw [hD_sub, hgx'_eq]
    exact hgx'_u

/-- Generic helper: embed `Localization.AtPrime P` of a Dedekind domain `O` into its fraction field `F`
as a proper `ValuationSubring F`. -/
private lemma localizationAtPrime_valuationSubring {O F : Type*} [CommRing O]
    [IsDedekindDomain O] [Field F] [Algebra O F] [IsFractionRing O F]
    (P : Ideal O) [hP : P.IsMaximal] (hP_ne : P ≠ ⊥) :
    ∃ (jP : Localization.AtPrime P →+* F) (W_P : ValuationSubring F),
      Function.Injective jP ∧
      (∀ a : O, jP (algebraMap O (Localization.AtPrime P) a) = algebraMap O F a) ∧
      W_P.toSubring = jP.range ∧
      jP.range ≠ ⊤ := by
  have : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O hP_ne _
  have hO_inj : Function.Injective (algebraMap O F) := IsFractionRing.injective O F
  let jP : Localization.AtPrime P →+* F :=
    IsLocalization.lift (M := P.primeCompl) (g := algebraMap O F)
      (fun s => isUnit_iff_ne_zero.mpr (fun h0 => s.2 (by
        have hs0 : (s : O) = 0 := hO_inj (h0.trans (map_zero _).symm)
        rw [hs0]; exact P.zero_mem)))
  have hjP_alg : ∀ a : O, jP (algebraMap O (Localization.AtPrime P) a) = algebraMap O F a :=
    fun a => IsLocalization.lift_eq _ a
  have hjP_inj : Function.Injective jP := by
    intro a b hab
    obtain ⟨⟨x₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl a
    obtain ⟨⟨x₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl b
    have h1 : algebraMap O F x₁ =
        algebraMap O F s₁ * jP (IsLocalization.mk' (Localization.AtPrime P) x₁ s₁) :=
      (IsLocalization.lift_mk'_spec _ _ _ _).mp rfl
    have h2 : algebraMap O F x₂ =
        algebraMap O F s₂ * jP (IsLocalization.mk' (Localization.AtPrime P) x₂ s₂) :=
      (IsLocalization.lift_mk'_spec _ _ _ _).mp rfl
    have hcross : algebraMap O F ((s₂ : O) * x₁) = algebraMap O F ((s₁ : O) * x₂) := by
      rw [map_mul, map_mul, h1, h2, hab]; ring
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap O (Localization.AtPrime P)) (hO_inj hcross)
  let : Algebra (Localization.AtPrime P) F := jP.toAlgebra
  have : IsFractionRing (Localization.AtPrime P) F :=
    { map_units := fun s => isUnit_iff_ne_zero.mpr (fun h0 =>
        nonZeroDivisors.ne_zero s.2 (hjP_inj (h0.trans (map_zero jP).symm)))
      surj := fun y => by
        obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors O) y
        refine ⟨⟨algebraMap O _ a, ⟨algebraMap O _ b, mem_nonZeroDivisors_of_ne_zero (fun h0 => ?_)⟩⟩, ?_⟩
        · have := congrArg jP h0
          rw [hjP_alg, map_zero] at this
          exact nonZeroDivisors.ne_zero b.2 (hO_inj (this.trans (map_zero _).symm))
        · change y * jP (algebraMap O _ b) = jP (algebraMap O _ a)
          rw [hjP_alg, hjP_alg]; exact hab
      exists_of_eq := fun {a b} hab => ⟨1, by simp [hjP_inj hab]⟩ }
  have hW_val : ∀ z : F, z ∈ jP.range ∨ z⁻¹ ∈ jP.range := fun z => by
    rcases ValuationRing.isInteger_or_isInteger (Localization.AtPrime P) z with ⟨a, ha⟩ | ⟨a, ha⟩
    · left; exact ⟨a, ha⟩
    · right; exact ⟨a, ha⟩
  let eLoc : Localization.AtPrime P ≃+* jP.range :=
    RingEquiv.ofBijective jP.rangeRestrict
      ⟨fun _ _ h => hjP_inj (congrArg Subtype.val h), jP.rangeRestrict_surjective⟩
  have hW_ne_top : jP.range ≠ ⊤ := by
    intro htop
    have hfield : IsField (Localization.AtPrime P) := by
      refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx => ?_⟩
      have hx0 : jP x ≠ 0 := fun h => hx (hjP_inj (h.trans (map_zero jP).symm))
      have hinv : (jP x)⁻¹ ∈ jP.range := htop.symm ▸ trivial
      obtain ⟨y, hy⟩ := hinv
      refine ⟨y, hjP_inj ?_⟩
      rw [map_mul, map_one, hy, mul_inv_cancel₀ hx0]
    exact IsDiscreteValuationRing.not_isField (Localization.AtPrime P) hfield
  exact ⟨jP, ⟨jP.range, hW_val⟩, hjP_inj, hjP_alg, rfl, hW_ne_top⟩

/-- Generic helper: if `P.under R = Ideal.span {p₀}` and the image of `p₀` in `Localization.AtPrime P`
is irreducible (a uniformizer), then `P.ramificationIdx R = 1`. -/
private lemma ramificationIdx_eq_one_of_uniformizer {R O : Type*} [CommRing R] [CommRing O]
    [IsDedekindDomain O] [Algebra R O]
    (P : Ideal O) [hP : P.IsMaximal] (hP_ne : P ≠ ⊥) (p₀ : R)
    (hp_eq : P.under R = Ideal.span {p₀})
    (hα_irr : Irreducible (algebraMap O (Localization.AtPrime P) (algebraMap R O p₀))) :
    P.ramificationIdx R = 1 := by
  have : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O hP_ne _
  set α : O := algebraMap R O p₀
  have hmap_eq : Ideal.map (algebraMap R O) (P.under R) = Ideal.span {α} := by
    rw [hp_eq, Ideal.map_span, Set.image_singleton]
  have hmap_ne_bot : Ideal.map (algebraMap R O) (P.under R) ≠ ⊥ := by
    rw [hmap_eq, ne_eq, Ideal.span_singleton_eq_bot]
    intro h0
    have := congrArg (algebraMap O (Localization.AtPrime P)) h0
    rw [map_zero] at this
    exact hα_irr.ne_zero this
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (P.under R) P hmap_ne_bot, hmap_eq]
  refine multiplicity_eq_of_dvd_of_not_dvd ?_ ?_
  · rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    change p₀ ∈ P.under R
    rw [hp_eq]; exact Ideal.mem_span_singleton_self _
  · intro hdvd2
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hdvd2
    have hmem_m2 : algebraMap O (Localization.AtPrime P) α ∈
        (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ 2 := by
      have hle_m : Ideal.map (algebraMap O (Localization.AtPrime P)) (P ^ 2) ≤
          (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ 2 := by
        rw [Ideal.map_pow]
        have hP_le : Ideal.map (algebraMap O (Localization.AtPrime P)) P ≤
            IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
          rw [Ideal.map_le_iff_le_comap]
          intro r hr
          change r ∈ Ideal.under O (IsLocalRing.maximalIdeal (Localization.AtPrime P))
          rw [IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime P) P]
          exact hr
        rw [sq, sq]
        exact Ideal.mul_mono hP_le hP_le
      exact hle_m (Ideal.mem_map_of_mem _ hdvd2)
    have hm_eq : IsLocalRing.maximalIdeal (Localization.AtPrime P) =
        Ideal.span {algebraMap O (Localization.AtPrime P) α} :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hα_irr
    rw [hm_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem_m2
    obtain ⟨r, hr⟩ := hmem_m2
    have h1 : algebraMap O (Localization.AtPrime P) α *
        (algebraMap O (Localization.AtPrime P) α * r - 1) = 0 := by
      linear_combination -hr
    have h2 : algebraMap O (Localization.AtPrime P) α * r = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hα_irr.ne_zero)
    exact hα_irr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨r, h2⟩)

/-- **Curve Abhyankar Theorem:** On a smooth projective SNC curve `(V, B)` over an algebraically
closed char-0 field with `¬ Big (logCanonical πV B)`, any nonconstant `g ∈ V.Fn \ k` that is a
unit off `B` admits `m ≥ 1` and a `k`-algebra embedding `ι : V.Fn →ₐ[k] RatFunc k` sending
`g ↦ RatFunc.X ^ m`. -/
theorem exists_gm_cover_of_not_big {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {V : Scheme.{0}} [IsIntegral V] (πV : V ⟶ Sp k) [IsProjective πV]
    {B : Set V} (hB_closed : IsClosed B) (hB_ne : B ≠ Set.univ) (hSNC : SNC πV B)
    (hdim : topologicalKrullDim V = 1) (hnb : ¬ Big (logCanonical πV B))
    {g : V.Fn} (hg_nonconst : ∀ c : k, g ≠ πV.spFn c)
    (hg_reg : ∀ x : V, x ∉ B → g ∈ V.fnLocal x)
    (hg_inv : ∀ x : V, x ∉ B → g⁻¹ ∈ V.fnLocal x) :
    letI := πV.spFn.toAlgebra
    (∀ x ∈ B, g ∉ V.fnLocal x ∨ g⁻¹ ∉ V.fnLocal x) ∧
    ∃ (m : ℕ) (ι : V.Fn →ₐ[k] RatFunc k),
      1 ≤ m ∧ ι g = (RatFunc.X (K := k)) ^ m := by
  have : Smooth πV := hSNC.smooth
  have : IsProper πV := IsProjective.isProper πV
  have h1 : SmoothN πV 1 := smoothN_one_of_dim_one πV hdim
  let : Algebra k V.Fn := πV.spFn.toAlgebra
  obtain ⟨hB_ord, hoff_unif⟩ :=
    dlog_properties_of_not_big πV hB_closed hB_ne hSNC hdim hnb hg_nonconst hg_reg hg_inv
  refine ⟨hB_ord, ?_⟩
  -- Step 1: `g` is transcendental over `k`, giving `φ : RatFunc k →ₐ[k] V.Fn` with `φ X = g`
  have hg_trans : Transcendental k g := by
    intro halg
    obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_isAlgebraic halg
    exact hg_nonconst c hc.symm
  have haeval_inj : Function.Injective (Polynomial.aeval (R := k) g) :=
    transcendental_iff_injective.mp hg_trans
  let φ : RatFunc k →ₐ[k] V.Fn :=
    IsFractionRing.liftAlgHom (K := RatFunc k) haeval_inj
  have hφ_poly : ∀ p : k[X], φ (algebraMap k[X] (RatFunc k) p) = Polynomial.aeval g p := fun p =>
    IsLocalization.lift_eq _ p
  have hφ_X : φ (RatFunc.X (K := k)) = g := by
    rw [RatFunc.X, hφ_poly, Polynomial.aeval_X]
  let : Algebra (RatFunc k) V.Fn := φ.toRingHom.toAlgebra
  have : IsScalarTower k (RatFunc k) V.Fn := IsScalarTower.of_algebraMap_eq fun c => by
    change πV.spFn c = φ (algebraMap k (RatFunc k) c)
    rw [AlgHom.commutes]; rfl
  let : Algebra k[X] V.Fn := (Polynomial.aeval (R := k) g).toRingHom.toAlgebra
  have : IsScalarTower k[X] (RatFunc k) V.Fn := IsScalarTower.of_algebraMap_eq fun p => by
    change Polynomial.aeval g p = φ (algebraMap k[X] (RatFunc k) p)
    exact (hφ_poly p).symm
  -- Step 2: `FiniteDimensional (RatFunc k) V.Fn`
  have htrdeg_V : πV.spFn.trdegENat = 1 := by
    let x := genericPoint V
    let r : V.Fn →+* V.residueField x := IsLocalRing.residue (V.Os x)
    have hht : Order.height x = 1 := by
      have h := Scheme.dim_eq_height (x := x) (fun _ => (genericPoint_spec V).specializes trivial)
      rw [hdim] at h
      exact_mod_cast h.symm
    have eq : V.ptRes x = V.ptFn.map r := rfl
    rw [πV.height_eq_trdeg, eq, Scheme.pt.pt_map, πV.pt_ptFn_sp,
      Sp.pt_map, Sp.toRingHom_pt, RingHom.trdegENat_comp_field,
      RingHom.trdegENat_of_surjective (f := r) (IsLocalRing.residue_surjective (R := V.Os x)),
      add_zero] at hht
    exact hht
  have htrdeg_rf : (1 : ℕ∞) ≤ (algebraMap k (RatFunc k)).trdegENat := by
    refine Order.one_le_iff_ne_zero.mpr fun h0 => ?_
    rw [RingHom.trdegENat_algebraMap, Cardinal.toENat_eq_zero] at h0
    have halg_rf : Algebra.IsAlgebraic k (RatFunc k) := trdeg_eq_zero_iff.mp h0
    obtain ⟨p, hp0, hp⟩ := halg_rf.isAlgebraic (RatFunc.X (K := k))
    exact hg_trans ⟨p, hp0, by rw [← hφ_X, Polynomial.aeval_algHom_apply, hp, map_zero]⟩
  have htrdeg_ext : φ.toRingHom.trdegENat = 0 := by
    have hcomp : φ.toRingHom.comp (algebraMap k (RatFunc k)) = πV.spFn := by
      ext c; exact φ.commutes c
    have hadd := RingHom.trdegENat_comp_field (algebraMap k (RatFunc k)) φ.toRingHom
    rw [hcomp, htrdeg_V] at hadd
    by_contra hne0
    have hpos : (1 : ℕ∞) ≤ φ.toRingHom.trdegENat := Order.one_le_iff_ne_zero.mpr hne0
    have h2 : (2 : ℕ∞) ≤ (algebraMap k (RatFunc k)).trdegENat + φ.toRingHom.trdegENat :=
      add_le_add htrdeg_rf hpos
    rw [← hadd] at h2
    exact (by decide : ¬ ((2 : ℕ∞) ≤ 1)) h2
  have halg_ext : Algebra.IsAlgebraic (RatFunc k) V.Fn := by
    change (algebraMap (RatFunc k) V.Fn).trdegENat = 0 at htrdeg_ext
    rw [RingHom.trdegENat_algebraMap, Cardinal.toENat_eq_zero] at htrdeg_ext
    exact trdeg_eq_zero_iff.mp htrdeg_ext
  have : FiniteDimensional (RatFunc k) V.Fn := by
    have : LocallyOfFinitePresentation πV := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
    have : Algebra.EssFiniteType k V.Fn := πV.essFiniteType_spFn
    obtain ⟨S, hS⟩ : (⊤ : IntermediateField k V.Fn).FG := IntermediateField.fg_top ..
    have htop_rf : IntermediateField.adjoin (RatFunc k) (S : Set V.Fn) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hy : y ∈ IntermediateField.adjoin k (S : Set V.Fn) := by rw [hS]; trivial
      have hle : IntermediateField.adjoin k (S : Set V.Fn) ≤
          (IntermediateField.adjoin (RatFunc k) (S : Set V.Fn)).restrictScalars k := by
        rw [IntermediateField.adjoin_le_iff]
        intro s hs
        exact IntermediateField.subset_adjoin (RatFunc k) (S : Set V.Fn) hs
      exact hle hy
    have hfd_adj : FiniteDimensional (RatFunc k) (IntermediateField.adjoin (RatFunc k) (S : Set V.Fn)) :=
      IntermediateField.finiteDimensional_adjoin (fun s _ => (halg_ext.isAlgebraic s).isIntegral)
    rw [htop_rf] at hfd_adj
    exact Module.Finite.equiv (IntermediateField.topEquiv (F := RatFunc k) (E := V.Fn)).toLinearEquiv
  -- Step 3: Unramified away from `(X)` in `O := integralClosure k[X] V.Fn`
  let O := integralClosure k[X] V.Fn
  have : IsIntegralClosure O k[X] V.Fn := integralClosure.isIntegralClosure k[X] V.Fn
  have : IsFractionRing O V.Fn := IsIntegralClosure.isFractionRing_of_finite_extension k[X] (RatFunc k) V.Fn O
  have : IsDedekindDomain O := IsIntegralClosure.isDedekindDomain k[X] (RatFunc k) V.Fn O
  have hunr : ∀ (P : Ideal O) [P.IsMaximal],
      P.under k[X] ≠ Ideal.span {Polynomial.X} → P.ramificationIdx k[X] = 1 := by
    intro P hP hP_neX
    have hp_max : (P.under k[X]).IsMaximal :=
      Ideal.isMaximal_under_of_isIntegral_of_isMaximal P
    have hp_ne_bot : P.under k[X] ≠ ⊥ := by
      intro hbot
      have hlt : (⊥ : Ideal k[X]) < Ideal.span {Polynomial.X} :=
        lt_of_le_of_ne bot_le fun h =>
          Polynomial.X_ne_zero (Ideal.mem_bot.mp (h ▸ Ideal.mem_span_singleton_self _))
      have hne_top : Ideal.span {Polynomial.X} ≠ (⊤ : Ideal k[X]) := by
        rw [ne_eq, Ideal.span_singleton_eq_top]; exact Polynomial.not_isUnit_X
      have heq_bot := (hbot ▸ hp_max).eq_of_le hne_top hlt.le
      exact hlt.ne heq_bot
    have hP_ne_bot : P ≠ ⊥ := by
      intro hbot
      apply hp_ne_bot
      rw [Ideal.under_def, hbot, Ideal.comap_bot_of_injective]
      intro a b hab
      exact haeval_inj (congrArg (algebraMap O V.Fn) hab)
    obtain ⟨q, hq⟩ := IsPrincipalIdealRing.principal (P.under k[X])
    have hq_span : P.under k[X] = Ideal.span {q} := hq
    have hq_ne : q ≠ 0 := by
      intro h0; apply hp_ne_bot; rw [hq_span, h0, Ideal.span_singleton_eq_bot]
    have hq_prime : (Ideal.span {q}).IsPrime := by rw [← hq_span]; exact hp_max.isPrime
    have hq_irr : Irreducible q :=
      irreducible_iff_prime.mpr ((Ideal.span_singleton_prime hq_ne).mp hq_prime)
    have hq_deg : q.degree ≠ 0 := fun hd0 =>
      hq_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr hd0)
    obtain ⟨c, hc_root⟩ := IsAlgClosed.exists_root q hq_deg
    have hXc_dvd : Polynomial.X - Polynomial.C c ∣ q := Polynomial.dvd_iff_isRoot.mpr hc_root
    have hXc_assoc : Associated (Polynomial.X - Polynomial.C c) q :=
      (Polynomial.irreducible_X_sub_C c).associated_of_dvd hq_irr hXc_dvd
    have hp_eq : P.under k[X] = Ideal.span {Polynomial.X - Polynomial.C c} := by
      rw [hq]; exact (Ideal.span_singleton_eq_span_singleton.mpr hXc_assoc).symm
    have hc_ne : c ≠ 0 := by
      rintro rfl; rw [map_zero, sub_zero] at hp_eq; exact hP_neX hp_eq
    obtain ⟨jP, W_P, hjP_inj, hjP_alg, hWP_eq, hW_ne_top⟩ :=
      localizationAtPrime_valuationSubring (O := O) (F := V.Fn) P hP_ne_bot
    let eLoc : Localization.AtPrime P ≃+* jP.range :=
      RingEquiv.ofBijective jP.rangeRestrict
        ⟨fun _ _ h => hjP_inj (congrArg Subtype.val h), jP.rangeRestrict_surjective⟩
    have hW_const : ∀ a : k, πV.spFn a ∈ W_P := by
      intro a
      change πV.spFn a ∈ W_P.toSubring
      rw [hWP_eq]
      refine ⟨algebraMap O _ (algebraMap k[X] O (Polynomial.C a)), ?_⟩
      rw [hjP_alg]
      exact Polynomial.aeval_C g a
    obtain ⟨zP, hzP⟩ := πV.extends_ptFn W_P hW_const
    let x : V := zP.support
    have hle_W : V.fnLocal x ≤ jP.range := by
      have heq : (algebraMap W_P V.Fn).comp zP.evalOs = V.toFn x := by
        apply V.ptOs_map_injective
        rw [← Scheme.pt.map_map, zP.ptOs_map_evalOs, hzP, V.map_toFn]
      rintro _ ⟨a, rfl⟩
      rw [← hWP_eq, ← heq]
      exact (zP.evalOs a).property
    have hx_ne : x ≠ genericPoint V := by
      intro heq
      apply hW_ne_top
      rw [eq_top_iff]
      intro z _
      apply hle_W
      rw [heq]
      exact ⟨z, V.toFn_genericPoint z⟩
    have : IsDiscreteValuationRing (V.Os x) := dvr_of_ne_genericPoint πV h1 hx_ne
    have hfn_val : ∀ z : V.Fn, z ∈ V.fnLocal x ∨ z⁻¹ ∈ V.fnLocal x :=
      fun z => ValuationRing.isInteger_or_isInteger (V.Os x) z
    have hloc_eq : V.fnLocal x = jP.range :=
      dvr_subring_eq_of_le (V.fnLocal x) (V.toFnEquiv x) jP.range hle_W hW_ne_top hfn_val
    have hg_in_W : g ∈ V.fnLocal x := by
      rw [hloc_eq]
      refine ⟨algebraMap O _ (algebraMap k[X] O Polynomial.X), ?_⟩
      rw [hjP_alg]
      exact Polynomial.aeval_X g
    have hX_not_P : algebraMap k[X] O Polynomial.X ∉ P := by
      intro hmem
      have h1' : (Polynomial.X : k[X]) ∈ P.under k[X] := hmem
      rw [hp_eq, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot,
        Polynomial.eval_X] at h1'
      exact hc_ne h1'
    have hginv_in_W : g⁻¹ ∈ V.fnLocal x := by
      rw [hloc_eq]
      let sX : P.primeCompl := ⟨algebraMap k[X] O Polynomial.X, hX_not_P⟩
      refine ⟨IsLocalization.mk' (Localization.AtPrime P) 1 sX, ?_⟩
      have hmul : jP (IsLocalization.mk' (Localization.AtPrime P) 1 sX) * g = 1 := by
        have h1' := congrArg jP (IsLocalization.mk'_spec' (Localization.AtPrime P) 1 sX)
        rw [map_mul, hjP_alg, map_one, map_one] at h1'
        have hsX_val : algebraMap O V.Fn sX = g := Polynomial.aeval_X g
        rw [hsX_val, mul_comm] at h1'
        exact h1'
      exact (inv_eq_of_mul_eq_one_left hmul).symm
    have hx_not_B : x ∉ B := by
      intro hxB
      rcases hB_ord x hxB with h1' | h2
      · exact h1' hg_in_W
      · exact h2 hginv_in_W
    obtain ⟨g_x, c', hgx, _, hirr_c'⟩ := hoff_unif x hx_not_B hx_ne
    let eOsLoc : V.Os x ≃+* Localization.AtPrime P :=
      (V.toFnEquiv x).trans ((RingEquiv.subringCongr hloc_eq).trans eLoc.symm)
    have heOsLoc_spec : ∀ a : V.Os x, jP (eOsLoc a) = V.toFn x a := fun a => by
      dsimp only [eOsLoc, RingEquiv.trans_apply]
      change ((eLoc (eLoc.symm ⟨V.toFn x a, hloc_eq ▸ V.toFn_mem x a⟩) : jP.range) : V.Fn) = _
      rw [eLoc.apply_symm_apply]
    have hXc_map : eOsLoc (g_x - πV.spOs x c) =
        algebraMap O (Localization.AtPrime P) (algebraMap k[X] O (Polynomial.X - Polynomial.C c)) := by
      apply hjP_inj
      rw [heOsLoc_spec, hjP_alg, map_sub, hgx, πV.toFn_spOs]
      change g - πV.spFn c = Polynomial.aeval g (Polynomial.X - Polynomial.C c)
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; rfl
    have hXc_mem_m : g_x - πV.spOs x c ∈ IsLocalRing.maximalIdeal (V.Os x) := by
      rw [IsLocalRing.mem_maximalIdeal]
      intro hu
      have hu' : IsUnit (algebraMap O (Localization.AtPrime P)
          (algebraMap k[X] O (Polynomial.X - Polynomial.C c))) := hXc_map ▸ hu.map eOsLoc
      have hmemP : algebraMap k[X] O (Polynomial.X - Polynomial.C c) ∈ P := by
        change Polynomial.X - Polynomial.C c ∈ P.under k[X]
        rw [hp_eq]; exact Ideal.mem_span_singleton_self _
      have hmem_mP : algebraMap O (Localization.AtPrime P)
          (algebraMap k[X] O (Polynomial.X - Polynomial.C c)) ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
        rw [← IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime P) P] at hmemP
        exact hmemP
      exact ((IsLocalRing.mem_maximalIdeal _).mp hmem_mP) hu'
    have hcc' : c = c' := by
      by_contra hne
      have hdiff_m : πV.spOs x (c' - c) ∈ IsLocalRing.maximalIdeal (V.Os x) := by
        have h1' : g_x - πV.spOs x c' ∈ IsLocalRing.maximalIdeal (V.Os x) :=
          (IsLocalRing.mem_maximalIdeal _).mpr hirr_c'.not_isUnit
        have h2 : (g_x - πV.spOs x c) - (g_x - πV.spOs x c') = πV.spOs x (c' - c) := by
          rw [map_sub]; ring
        rw [← h2]
        exact Ideal.sub_mem _ hXc_mem_m h1'
      have hdiff_u : IsUnit (πV.spOs x (c' - c)) :=
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))).map (πV.spOs x)
      exact ((IsLocalRing.mem_maximalIdeal _).mp hdiff_m) hdiff_u
    have hα_irr : Irreducible (algebraMap O (Localization.AtPrime P)
        (algebraMap k[X] O (Polynomial.X - Polynomial.C c))) := by
      rw [← hXc_map, hcc']
      exact (MulEquiv.irreducible_iff eOsLoc.toMulEquiv).mpr hirr_c'
    exact ramificationIdx_eq_one_of_uniformizer P hP_ne_bot (Polynomial.X - Polynomial.C c) hp_eq hα_irr
  obtain ⟨m, ι, hm, hι⟩ := K3Abhyankar.abhyankar_gm_cover (k := k) (F := V.Fn) hunr
  refine ⟨m, ι, hm, ?_⟩
  simpa only [show algebraMap (RatFunc k) V.Fn (RatFunc.X (K := k)) = g from hφ_X] using hι

end CurveAbhyankar

/-! ## Section 3 · Laurent Parametrization & Point Evaluation on Non-Log-General-Type Curves -/

section LaurentExtraction

open TwoBand.A245046.K3

/-- Over an algebraically closed field, a nonzero polynomial with no nonzero roots has the form
`C d * X ^ r` with `d ≠ 0`. -/
private lemma eq_C_mul_X_pow_of_roots_zero_aux {k : Type*} [Field k] [IsAlgClosed k] :
    ∀ (n : ℕ) (p : k[X]), p ≠ 0 → p.natDegree ≤ n →
      (∀ c : k, c ≠ 0 → p.eval c ≠ 0) →
      ∃ (d : k) (r : ℕ), d ≠ 0 ∧ p = Polynomial.C d * Polynomial.X ^ r
  | 0, p, hp, hdeg, _ => by
      have h0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
      refine ⟨p.coeff 0, 0, ?_, ?_⟩
      · intro hc0
        exact hp (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc0, map_zero])
      · rw [pow_zero, mul_one]
        exact Polynomial.eq_C_of_natDegree_eq_zero h0
  | n + 1, p, hp, hdeg, hroots => by
      by_cases hd0 : p.natDegree = 0
      · exact eq_C_mul_X_pow_of_roots_zero_aux 0 p hp hd0.le hroots
      · have hp_deg_ne : p.degree ≠ 0 := by
          rw [Polynomial.degree_eq_natDegree hp]
          exact_mod_cast hd0
        obtain ⟨α, hα⟩ := IsAlgClosed.exists_root p hp_deg_ne
        have hα0 : α = 0 := by
          by_contra hne
          exact hroots α hne hα
        subst hα0
        have hXdvd : Polynomial.X ∣ p := by
          simpa using Polynomial.dvd_iff_isRoot.mpr hα
        obtain ⟨q, hq⟩ := hXdvd
        have hq_ne : q ≠ 0 := fun h0 => hp (by rw [hq, h0, mul_zero])
        have hq_deg : q.natDegree ≤ n := by
          have := Polynomial.natDegree_X_mul hq_ne
          rw [← hq] at this; omega
        have hq_roots : ∀ c : k, c ≠ 0 → q.eval c ≠ 0 := by
          intro c hc hqc
          exact hroots c hc (by rw [hq, Polynomial.eval_mul, hqc, mul_zero])
        obtain ⟨d, r, hd, hq_eq⟩ := eq_C_mul_X_pow_of_roots_zero_aux n q hq_ne hq_deg hq_roots
        refine ⟨d, r + 1, hd, ?_⟩
        rw [hq, hq_eq, pow_succ']; ring

private lemma eq_C_mul_X_pow_of_roots_zero {k : Type*} [Field k] [IsAlgClosed k]
    {p : k[X]} (hp : p ≠ 0) (hroots : ∀ c : k, c ≠ 0 → p.eval c ≠ 0) :
    ∃ (d : k) (r : ℕ), d ≠ 0 ∧ p = Polynomial.C d * Polynomial.X ^ r :=
  eq_C_mul_X_pow_of_roots_zero_aux p.natDegree p hp le_rfl hroots

/-- If `ι : V.Fn →ₐ[k] RatFunc k` sends `g ↦ X ^ m` (`m ≥ 1`), and `g` has nonzero valuation at
every point of `B`, then every `z ∈ V.Fn` regular off `B` maps under `ι` to a Laurent polynomial
`Q(X) / X ^ r`. -/
private lemma mem_laurent_of_reg_off_B {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {V : Scheme.{0}} [IsIntegral V] (πV : V ⟶ Sp k) [IsProjective πV]
    {B : Set V} (hSNC : SNC πV B) (hdim : topologicalKrullDim V = 1)
    {g : V.Fn} {m : ℕ} (hm : 1 ≤ m)
    (ι : @AlgHom k V.Fn (RatFunc k) _ _ _ πV.spFn.toAlgebra _)
    (hιg : ι g = (RatFunc.X (K := k)) ^ m)
    (hB_ord : ∀ x ∈ B, g ∉ V.fnLocal x ∨ g⁻¹ ∉ V.fnLocal x)
    {z : V.Fn} (hz_reg : ∀ x : V, x ∉ B → z ∈ V.fnLocal x) :
    ∃ (Q : k[X]) (r : ℕ),
      ι z = algebraMap k[X] (RatFunc k) Q / (RatFunc.X (K := k)) ^ r := by
  have : Smooth πV := hSNC.smooth
  have : IsProper πV := IsProjective.isProper πV
  have h1 : SmoothN πV 1 := smoothN_one_of_dim_one πV hdim
  let : Algebra k V.Fn := πV.spFn.toAlgebra
  set num : k[X] := (ι z).num
  set den : k[X] := (ι z).denom
  have hden_ne : den ≠ 0 := RatFunc.denom_ne_zero (ι z)
  have hcop : IsCoprime num den := RatFunc.isCoprime_num_denom (ι z)
  have hdiv : ι z = algebraMap k[X] (RatFunc k) num / algebraMap k[X] (RatFunc k) den :=
    (RatFunc.num_div_denom (ι z)).symm
  -- Show `den` has no nonzero root `c : k`
  have hden_roots : ∀ c : k, c ≠ 0 → den.eval c ≠ 0 := by
    intro c hc hden_c
    have hXc_dvd_den : Polynomial.X - Polynomial.C c ∣ den := Polynomial.dvd_iff_isRoot.mpr hden_c
    let P_c : Ideal k[X] := Ideal.span {Polynomial.X - Polynomial.C c}
    have hXc_irr : Irreducible (Polynomial.X - Polynomial.C c) := Polynomial.irreducible_X_sub_C c
    have hPc_max : P_c.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hXc_irr
    have hPc_ne : P_c ≠ ⊥ := by
      intro h0
      have hmem : Polynomial.X - Polynomial.C c ∈ (⊥ : Ideal k[X]) :=
        h0 ▸ Ideal.mem_span_singleton_self _
      exact hXc_irr.ne_zero (Ideal.mem_bot.mp hmem)
    obtain ⟨j_c, L_c, hjc_inj, hjc_alg, hLc_eq, _⟩ :=
      localizationAtPrime_valuationSubring (O := k[X]) (F := RatFunc k) P_c hPc_ne
    -- Pull `L_c` back along `ι` to a `ValuationSubring V.Fn`
    let W_sub : Subring V.Fn := L_c.toSubring.comap ι.toRingHom
    have hW_val : ∀ y : V.Fn, y ∈ W_sub ∨ y⁻¹ ∈ W_sub := fun y => by
      rcases L_c.mem_or_inv_mem (ι y) with h | h
      · exact Or.inl h
      · exact Or.inr (by change ι (y⁻¹) ∈ L_c; rwa [map_inv₀])
    let W : ValuationSubring V.Fn := ⟨W_sub, hW_val⟩
    -- Prove `W_sub ≠ ⊤`: otherwise `ι(V.Fn) ⊆ L_c`, forcing `(X - c)⁻¹ ∈ L_c` by integrality!
    have hW_ne_top : W_sub ≠ ⊤ := by
      intro htop
      have hι_in_Lc : ∀ y : V.Fn, ι y ∈ L_c := fun y =>
        show y ∈ W_sub by rw [htop]; trivial
      -- `RatFunc k` is algebraic over `E := ι.range` since `X ^ m = ι g ∈ E`
      let E : Subfield (RatFunc k) := ι.toRingHom.fieldRange
      have hX_alg : IsAlgebraic E (RatFunc.X (K := k)) := by
        refine ⟨Polynomial.X ^ m - Polynomial.C ⟨ι g, g, rfl⟩,
          (Polynomial.monic_X_pow_sub_C _ (by omega)).ne_zero, ?_⟩
        simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        change (RatFunc.X (K := k)) ^ m - ι g = 0
        rw [hιg, sub_self]
      have htop_E : IntermediateField.adjoin E ({RatFunc.X (K := k)} : Set (RatFunc k)) = ⊤ := by
        rw [eq_top_iff]
        intro y _
        have hpoly_mem : ∀ p : k[X], algebraMap k[X] (RatFunc k) p ∈
            IntermediateField.adjoin E ({RatFunc.X (K := k)} : Set (RatFunc k)) := by
          intro p
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact add_mem hp₁ hp₂
          | monomial d a =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
              have hCa : algebraMap k[X] (RatFunc k) (Polynomial.C a) ∈ E :=
                ⟨πV.spFn a, by
                  change ι (algebraMap k V.Fn a) = algebraMap k (RatFunc k) a
                  exact ι.commutes a⟩
              let cE : E := ⟨algebraMap k[X] (RatFunc k) (Polynomial.C a), hCa⟩
              exact mul_mem (IntermediateField.algebraMap_mem _ cE)
                (pow_mem (IntermediateField.subset_adjoin E _ (Set.mem_singleton _)) d)
        rw [← RatFunc.num_div_denom y]
        exact div_mem (hpoly_mem y.num) (hpoly_mem y.denom)
      have hfd_E : FiniteDimensional E (RatFunc k) := by
        have h1' := IntermediateField.adjoin.finiteDimensional hX_alg.isIntegral
        rw [htop_E] at h1'
        exact Module.Finite.equiv (IntermediateField.topEquiv (F := E) (E := RatFunc k)).toLinearEquiv
      have halg_E : Algebra.IsAlgebraic E (RatFunc k) := Algebra.IsIntegral.isAlgebraic (R := E)
      -- Consider `y_rf := (X - C c)⁻¹ : RatFunc k`, which is algebraic over `E ⊆ L_c`
      set α_rf : RatFunc k := algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C c)
      have hα_ne : α_rf ≠ 0 := by
        intro h0
        exact hXc_irr.ne_zero (IsFractionRing.injective k[X] (RatFunc k) (h0.trans (map_zero _).symm))
      obtain ⟨p_E, hp_mon, hp_eval⟩ := (halg_E.isAlgebraic α_rf⁻¹).isIntegral
      set d := p_E.natDegree
      have hd_pos : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        have hp1 : p_E = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_mon hd0
        rw [hp1, Polynomial.eval₂_one] at hp_eval
        exact one_ne_zero hp_eval
      -- Multiply `aeval α_rf⁻¹ p_E = 0` by `α_rf ^ d`:
      -- `1 = - ∑_{i < d} (p_E.coeff i : RatFunc k) * α_rf ^ (d - i)`
      have hsum_eq : (1 : RatFunc k) =
          -(∑ i ∈ Finset.range d, (p_E.coeff i : RatFunc k) * α_rf ^ (d - i)) := by
        have h0 : Polynomial.aeval α_rf⁻¹ p_E * α_rf ^ d = 0 := by
          rw [Polynomial.aeval_def, hp_eval, zero_mul]
        rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_mul,
          Finset.sum_mul] at h0
        have hlead : (p_E.coeff d : RatFunc k) * (α_rf⁻¹) ^ d * α_rf ^ d = 1 := by
          have hlc : p_E.coeff d = 1 := hp_mon.coeff_natDegree
          rw [hlc, OneMemClass.coe_one, one_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero d hα_ne)]
        have hterms : ∀ i ∈ Finset.range d,
            (p_E.coeff i : RatFunc k) * (α_rf⁻¹) ^ i * α_rf ^ d =
              (p_E.coeff i : RatFunc k) * α_rf ^ (d - i) := by
          intro i hi
          have hle : i ≤ d := (Finset.mem_range.mp hi).le
          rw [mul_assoc, inv_pow, ← div_eq_inv_mul,
            show α_rf ^ d / α_rf ^ i = α_rf ^ (d - i) by
              rw [div_eq_iff (pow_ne_zero i hα_ne), ← pow_add, Nat.sub_add_cancel hle]]
        simp only [Algebra.smul_def] at h0
        change ∑ i ∈ Finset.range d, (p_E.coeff i : RatFunc k) * (α_rf⁻¹) ^ i * α_rf ^ d +
          (p_E.coeff d : RatFunc k) * (α_rf⁻¹) ^ d * α_rf ^ d = 0 at h0
        rw [Finset.sum_congr rfl hterms, hlead] at h0
        exact eq_neg_of_add_eq_zero_right h0
      -- Pull every term of RHS into `IsLocalRing.maximalIdeal (Localization.AtPrime P_c)` via `j_c`
      have hα_in_m : algebraMap k[X] (Localization.AtPrime P_c) (Polynomial.X - Polynomial.C c) ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime P_c) := by
        have hmem : Polynomial.X - Polynomial.C c ∈ P_c := Ideal.mem_span_singleton_self _
        rw [← IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime P_c) P_c] at hmem
        exact hmem
      have hterm_in_m : ∀ i ∈ Finset.range d,
          ∃ m_i ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P_c),
            j_c m_i = (p_E.coeff i : RatFunc k) * α_rf ^ (d - i) := by
        intro i hi
        have hpos : 1 ≤ d - i := by have := Finset.mem_range.mp hi; omega
        obtain ⟨y, hy⟩ := (p_E.coeff i).2
        have hmem_Lc : (p_E.coeff i : RatFunc k) ∈ j_c.range := by
          rw [← hLc_eq, ← hy]; exact hι_in_Lc y
        obtain ⟨a_i, ha_i⟩ := hmem_Lc
        let m_i := a_i * (algebraMap k[X] (Localization.AtPrime P_c) (Polynomial.X - Polynomial.C c)) ^ (d - i)
        refine ⟨m_i, ?_, ?_⟩
        · have hpow_m : (algebraMap k[X] (Localization.AtPrime P_c) (Polynomial.X - Polynomial.C c)) ^ (d - i) ∈
              IsLocalRing.maximalIdeal (Localization.AtPrime P_c) := by
            rw [← Nat.sub_add_cancel hpos, pow_succ]
            exact Ideal.mul_mem_left _ _ hα_in_m
          exact Ideal.mul_mem_left _ _ hpow_m
        · dsimp only [m_i]
          rw [map_mul, map_pow, ha_i, hjc_alg]
      choose m_fun hm_mem hm_eq using hterm_in_m
      let m_tot := -(∑ i ∈ (Finset.range d).attach, m_fun i.1 i.2)
      have hm_tot_mem : m_tot ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P_c) :=
        neg_mem (Ideal.sum_mem _ fun i _ => hm_mem i.1 i.2)
      have hm_tot_eq : j_c m_tot = 1 := by
        dsimp only [m_tot]
        rw [map_neg, map_sum, hsum_eq]
        congr 1
        rw [← Finset.sum_attach (Finset.range d)]
        exact Finset.sum_congr rfl fun i _ => hm_eq i.1 i.2
      have hm_tot_one : m_tot = 1 := hjc_inj (hm_tot_eq.trans (map_one j_c).symm)
      rw [hm_tot_one] at hm_tot_mem
      exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (Ideal.eq_top_of_isUnit_mem _ hm_tot_mem isUnit_one)
    -- Apply valuative criterion `πV.extends_ptFn W`
    have hW_const : ∀ a : k, πV.spFn a ∈ W := by
      intro a
      change ι (algebraMap k V.Fn a) ∈ L_c.toSubring
      rw [ι.commutes, hLc_eq]
      refine ⟨algebraMap k[X] _ (Polynomial.C a), ?_⟩
      rw [hjc_alg]; rfl
    obtain ⟨zW, hzW⟩ := πV.extends_ptFn W hW_const
    let x : V := zW.support
    have hle_W : V.fnLocal x ≤ W_sub := by
      have heq : (algebraMap W V.Fn).comp zW.evalOs = V.toFn x := by
        apply V.ptOs_map_injective
        rw [← Scheme.pt.map_map, zW.ptOs_map_evalOs, hzW, V.map_toFn]
      rintro _ ⟨a, rfl⟩
      rw [← heq]
      exact (zW.evalOs a).property
    have hx_ne : x ≠ genericPoint V := by
      intro heq
      apply hW_ne_top
      rw [eq_top_iff]
      intro y _
      exact hle_W (heq ▸ ⟨y, V.toFn_genericPoint y⟩)
    have : IsDiscreteValuationRing (V.Os x) := dvr_of_ne_genericPoint πV h1 hx_ne
    have hfn_val : ∀ y : V.Fn, y ∈ V.fnLocal x ∨ y⁻¹ ∈ V.fnLocal x :=
      fun y => ValuationRing.isInteger_or_isInteger (V.Os x) y
    have hloc_eq : V.fnLocal x = W_sub :=
      dvr_subring_eq_of_le (V.fnLocal x) (V.toFnEquiv x) W_sub hle_W hW_ne_top hfn_val
    -- Both `g` and `g⁻¹` lie in `W_sub = V.fnLocal x`, so `x ∉ B`!
    have hg_W : g ∈ V.fnLocal x := by
      rw [hloc_eq]
      change ι g ∈ L_c.toSubring
      rw [hιg, hLc_eq]
      refine ⟨algebraMap k[X] _ (Polynomial.X ^ m), ?_⟩
      rw [hjc_alg, map_pow]; rfl
    have hX_not_Pc : Polynomial.X ∉ P_c := by
      intro hmem
      rw [Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_X] at hmem
      exact hc hmem
    have hginv_W : g⁻¹ ∈ V.fnLocal x := by
      rw [hloc_eq]
      change ι (g⁻¹) ∈ L_c.toSubring
      rw [map_inv₀, hιg, hLc_eq]
      let sXm : P_c.primeCompl := ⟨Polynomial.X ^ m, P_c.primeCompl.pow_mem hX_not_Pc m⟩
      refine ⟨IsLocalization.mk' (Localization.AtPrime P_c) 1 sXm, ?_⟩
      have hmul : j_c (IsLocalization.mk' (Localization.AtPrime P_c) 1 sXm) * (RatFunc.X (K := k)) ^ m = 1 := by
        have h1' := congrArg j_c (IsLocalization.mk'_spec' (Localization.AtPrime P_c) 1 sXm)
        rw [map_mul, hjc_alg, map_one, map_one] at h1'
        have hsXm : algebraMap k[X] (RatFunc k) sXm = (RatFunc.X (K := k)) ^ m := by
          change algebraMap k[X] (RatFunc k) (Polynomial.X ^ m) = _
          rw [map_pow]; rfl
        rw [hsXm, mul_comm] at h1'
        exact h1'
      exact (inv_eq_of_mul_eq_one_left hmul).symm
    have hx_not_B : x ∉ B := by
      intro hxB
      rcases hB_ord x hxB with h1' | h2
      · exact h1' hg_W
      · exact h2 hginv_W
    -- Hence `z ∈ V.fnLocal x = W_sub`, i.e., `ι z ∈ L_c = j_c.range`
    have hz_Lc : ι z ∈ j_c.range := by
      rw [← hLc_eq]
      have hz_W : z ∈ W_sub := hloc_eq ▸ hz_reg x hx_not_B
      exact hz_W
    obtain ⟨w, hw⟩ := hz_Lc
    obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective P_c.primeCompl w
    have hspec : algebraMap k[X] (RatFunc k) p = algebraMap k[X] (RatFunc k) s * ι z := by
      have h1' := congrArg j_c (IsLocalization.mk'_spec' (Localization.AtPrime P_c) p s)
      rw [map_mul, hjc_alg, hjc_alg, hw] at h1'
      exact h1'.symm
    have hcross : num * (s : k[X]) = den * p := by
      apply IsFractionRing.injective k[X] (RatFunc k)
      rw [map_mul, map_mul]
      have hden_rf_ne : algebraMap k[X] (RatFunc k) den ≠ 0 := by
        intro h0
        exact hden_ne (IsFractionRing.injective k[X] (RatFunc k) (h0.trans (map_zero _).symm))
      rw [hdiv] at hspec
      have h2 := congrArg (algebraMap k[X] (RatFunc k) den * ·) hspec
      rw [mul_left_comm, mul_div_cancel₀ _ hden_rf_ne] at h2
      rw [h2]; ring
    have hXc_dvd_num : Polynomial.X - Polynomial.C c ∣ num := by
      have hdvd : Polynomial.X - Polynomial.C c ∣ num * (s : k[X]) :=
        hcross ▸ dvd_mul_of_dvd_left hXc_dvd_den p
      rcases (irreducible_iff_prime.mp hXc_irr).dvd_or_dvd hdvd with h1' | h2
      · exact h1'
      · exfalso; exact s.2 (Ideal.mem_span_singleton.mpr h2)
    have hXc_unit : IsUnit (Polynomial.X - Polynomial.C c) := hcop.isUnit_of_dvd' hXc_dvd_num hXc_dvd_den
    exact hXc_irr.not_isUnit hXc_unit
  -- Now `den = C d * X ^ r` with `d ≠ 0`
  obtain ⟨d, r, hd_ne, hden_eq⟩ := eq_C_mul_X_pow_of_roots_zero hden_ne hden_roots
  refine ⟨Polynomial.C d⁻¹ * num, r, ?_⟩
  rw [hdiv, hden_eq, map_mul, map_mul, map_pow]
  have hd_rf_ne : algebraMap k[X] (RatFunc k) (Polynomial.C d) ≠ 0 := by
    intro h0
    have h1' : Polynomial.C d = 0 := IsFractionRing.injective k[X] (RatFunc k) (h0.trans (map_zero _).symm)
    exact hd_ne (Polynomial.C_eq_zero.mp h1')
  have hd_inv : algebraMap k[X] (RatFunc k) (Polynomial.C d⁻¹) * algebraMap k[X] (RatFunc k) (Polynomial.C d) = 1 := by
    rw [← map_mul, ← Polynomial.C_mul, inv_mul_cancel₀ hd_ne, map_one, map_one]
  change _ = algebraMap k[X] (RatFunc k) (Polynomial.C d⁻¹) * algebraMap k[X] (RatFunc k) num /
    (RatFunc.X (K := k)) ^ r
  have hX_pow_eq : algebraMap k[X] (RatFunc k) Polynomial.X ^ r = (RatFunc.X (K := k)) ^ r := rfl
  rw [hX_pow_eq]
  by_cases hXr : (RatFunc.X (K := k)) ^ r = 0
  · rw [hXr, div_zero, mul_zero, div_zero]
  · rw [div_eq_div_iff (mul_ne_zero hd_rf_ne hXr) hXr]
    calc algebraMap k[X] (RatFunc k) num * (RatFunc.X (K := k)) ^ r
        = (algebraMap k[X] (RatFunc k) (Polynomial.C d⁻¹) * algebraMap k[X] (RatFunc k) (Polynomial.C d)) *
            algebraMap k[X] (RatFunc k) num * (RatFunc.X (K := k)) ^ r := by rw [hd_inv, one_mul]
      _ = algebraMap k[X] (RatFunc k) (Polynomial.C d⁻¹) * algebraMap k[X] (RatFunc k) num *
            (algebraMap k[X] (RatFunc k) (Polynomial.C d) * (RatFunc.X (K := k)) ^ r) := by ring

/-- Lifting a closed point `v₀ : V` along `ι : V.Fn →ₐ[k] RatFunc k` (where `ι g = X ^ m` and
`g, g⁻¹ ∈ V.fnLocal v₀`) to a nonzero parameter `t₀ ∈ kˣ` compatible with evaluation at `v₀`. -/
private lemma exists_nonzero_eval_point {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {V : Scheme.{0}} [IsIntegral V] (πV : V ⟶ Sp k) [IsProjective πV]
    (h1 : SmoothN πV 1) (_hdim : topologicalKrullDim V = 1)
    {v₀ : V} (hv₀_ne : v₀ ≠ genericPoint V)
    {g : V.Fn} (hg_v0 : g ∈ V.fnLocal v₀) (hginv_v0 : g⁻¹ ∈ V.fnLocal v₀)
    {m : ℕ} (hm : 1 ≤ m)
    (ι : @AlgHom k V.Fn (RatFunc k) _ _ _ πV.spFn.toAlgebra _)
    (hιg : ι g = (RatFunc.X (K := k)) ^ m) :
    ∃ t₀ : k, t₀ ≠ 0 ∧
      ∀ (z : V.Fn) (a : V.Os v₀) (c : k) (P : k[X]) (d : ℕ),
        V.toFn v₀ a = z →
        a - πV.spOs v₀ c ∈ IsLocalRing.maximalIdeal (V.Os v₀) →
        ι z = algebraMap k[X] (RatFunc k) P / (RatFunc.X (K := k)) ^ d →
        c * t₀ ^ d = P.eval t₀ := by
  have : Smooth πV := h1.smooth
  have : IsProper πV := IsProjective.isProper πV
  let : Algebra k V.Fn := πV.spFn.toAlgebra
  have : IsDiscreteValuationRing (V.Os v₀) := dvr_of_ne_genericPoint πV h1 hv₀_ne
  -- Push `V.fnLocal v₀` forward along `ι` to a subring `R₀ ⊂ RatFunc k`
  let fR0 : V.fnLocal v₀ →+* RatFunc k := ι.toRingHom.comp (V.fnLocal v₀).subtype
  let R₀ : Subring (RatFunc k) := fR0.range
  have hι_inj : Function.Injective ι := ι.toRingHom.injective
  let e_R0 : V.Os v₀ ≃+* R₀ :=
    (V.toFnEquiv v₀).trans
      (RingEquiv.ofBijective fR0.rangeRestrict
        ⟨fun a b hab => Subtype.ext (hι_inj (congrArg Subtype.val hab)),
         fR0.rangeRestrict_surjective⟩)
  have heR0_val : ∀ a : V.Os v₀, ((e_R0 a : R₀) : RatFunc k) = ι (V.toFn v₀ a) := fun _ => rfl
  let M_R0 : Ideal R₀ := Ideal.map e_R0.toRingHom (IsLocalRing.maximalIdeal (V.Os v₀))
  have hMR0_max : M_R0.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨?_, ?_⟩
    · intro h1
      change (1 : R₀) ∈ Ideal.map e_R0.toRingHom (IsLocalRing.maximalIdeal (V.Os v₀)) at h1
      rw [Ideal.mem_map_iff_of_surjective e_R0.toRingHom e_R0.surjective] at h1
      obtain ⟨b, hb, hb1⟩ := h1
      have hbeq : b = 1 := e_R0.injective (hb1.trans (map_one e_R0).symm)
      rw [hbeq] at hb
      exact (IsLocalRing.maximalIdeal.isMaximal (V.Os v₀)).ne_top
        ((Ideal.eq_top_iff_one _).mpr hb)
    · intro J x hle hxM hxJ
      let J' : Ideal (V.Os v₀) := J.comap e_R0.toRingHom
      have hle' : IsLocalRing.maximalIdeal (V.Os v₀) ≤ J' := fun a ha =>
        hle (Ideal.mem_map_of_mem _ ha)
      have hx' : e_R0.symm x ∉ IsLocalRing.maximalIdeal (V.Os v₀) := fun hm =>
        hxM (show x ∈ M_R0 from by
          have h := Ideal.mem_map_of_mem e_R0.toRingHom hm
          change e_R0 (e_R0.symm x) ∈ M_R0 at h
          rwa [e_R0.apply_symm_apply] at h)
      have htop : J' = ⊤ := by
        by_contra hne
        have heq := (IsLocalRing.maximalIdeal.isMaximal (V.Os v₀)).eq_of_le hne hle'
        exact hx' (heq.symm ▸ (show e_R0.symm x ∈ J' from by
          change e_R0 (e_R0.symm x) ∈ J; rwa [e_R0.apply_symm_apply]))
      have h1J' : (1 : V.Os v₀) ∈ J' := htop.symm ▸ trivial
      simpa only [J', Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_one] using h1J'
  -- Take integral closure `S₀ := integralClosure R₀ (RatFunc k)` and lift `M_R0` via Going-Up
  let S₀ : Subalgebra R₀ (RatFunc k) := integralClosure R₀ (RatFunc k)
  have hS0_faith : FaithfulSMul R₀ S₀ :=
    (faithfulSMul_iff_algebraMap_injective R₀ S₀).mpr fun a b hab =>
      Subtype.ext (show (a : RatFunc k) = (b : RatFunc k) from congrArg (fun y : S₀ => (y : RatFunc k)) hab)
  obtain ⟨M₀, hM0_max, hM0_over⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S₀) M_R0
  -- `RatFunc.X` and `(RatFunc.X)⁻¹` are integral over `R₀`, hence lie in `S₀`
  have hX_mem_S0 : RatFunc.X (K := k) ∈ S₀ := by
    have hιg_R0 : ι g ∈ R₀ := ⟨⟨g, hg_v0⟩, rfl⟩
    refine ⟨Polynomial.X ^ m - Polynomial.C ⟨ι g, hιg_R0⟩,
      Polynomial.monic_X_pow_sub_C _ (by omega), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    change (RatFunc.X (K := k)) ^ m - ι g = 0
    rw [hιg, sub_self]
  have hXinv_mem_S0 : (RatFunc.X (K := k))⁻¹ ∈ S₀ := by
    have hιginv_R0 : ι g⁻¹ ∈ R₀ := ⟨⟨g⁻¹, hginv_v0⟩, rfl⟩
    refine ⟨Polynomial.X ^ m - Polynomial.C ⟨ι g⁻¹, hιginv_R0⟩,
      Polynomial.monic_X_pow_sub_C _ (by omega), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    change ((RatFunc.X (K := k))⁻¹) ^ m - ι g⁻¹ = 0
    rw [map_inv₀, hιg, inv_pow, sub_self]
  have hk_mem_R0 : ∀ c : k, algebraMap k (RatFunc k) c ∈ R₀ := fun c =>
    ⟨⟨πV.spFn c, πV.spFn_mem v₀ c⟩, ι.commutes c⟩
  have hpoly_mem_S0 : ∀ p : k[X], algebraMap k[X] (RatFunc k) p ∈ S₀ := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact S₀.add_mem hp₁ hp₂
    | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        have hC : algebraMap k[X] (RatFunc k) (Polynomial.C c) ∈ S₀ :=
          S₀.algebraMap_mem ⟨algebraMap k (RatFunc k) c, hk_mem_R0 c⟩
        exact S₀.mul_mem hC (S₀.pow_mem hX_mem_S0 n)
  let toS0 : k[X] →+* S₀ :=
    (algebraMap k[X] (RatFunc k)).codRestrict S₀.toSubring hpoly_mem_S0
  -- `p₀ := M₀.comap toS0` is a nonzero prime ideal of `k[X]` not containing `X`
  let p₀ : Ideal k[X] := M₀.comap toS0
  have hp0_prime : p₀.IsPrime := Ideal.IsPrime.comap toS0
  have hX_not_p0 : Polynomial.X ∉ p₀ := by
    intro hmem
    have hu : IsUnit (toS0 Polynomial.X) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨(RatFunc.X (K := k))⁻¹, hXinv_mem_S0⟩, Subtype.ext ?_⟩
      change (RatFunc.X (K := k)) * (RatFunc.X (K := k))⁻¹ = 1
      exact mul_inv_cancel₀ (RatFunc.X_ne_zero (K := k))
    exact hM0_max.ne_top (Ideal.eq_top_of_isUnit_mem M₀ hmem hu)
  have hp0_ne_bot : p₀ ≠ ⊥ := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (V.Os v₀)
    have hϖ_m : ϖ ∈ IsLocalRing.maximalIdeal (V.Os v₀) :=
      (IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit
    let a_R0 : R₀ := e_R0 ϖ
    have ha_M0 : algebraMap R₀ S₀ a_R0 ∈ M₀ := by
      have ha_MR0 : a_R0 ∈ M_R0 := Ideal.mem_map_of_mem _ hϖ_m
      have hunder : M₀.under R₀ = M_R0 := hM0_over.1.symm
      rw [← hunder] at ha_MR0
      exact ha_MR0
    set a_rf : RatFunc k := (a_R0 : RatFunc k)
    have ha_ne : a_rf ≠ 0 := by
      change ι (V.toFn v₀ ϖ) ≠ 0
      intro h0
      exact hϖ.ne_zero (V.toFn_injective v₀ (hι_inj (h0.trans (map_zero ι).symm) |>.trans (map_zero _).symm))
    have hnum_ne : a_rf.num ≠ 0 := by
      intro h0
      apply ha_ne
      rw [← RatFunc.num_div_denom a_rf, h0, map_zero, zero_div]
    have hnum_eq : toS0 a_rf.num = algebraMap R₀ S₀ a_R0 * toS0 a_rf.denom := by
      apply Subtype.ext
      change algebraMap k[X] (RatFunc k) a_rf.num = a_rf * algebraMap k[X] (RatFunc k) a_rf.denom
      have hden_ne : algebraMap k[X] (RatFunc k) a_rf.denom ≠ 0 := by
        intro h0
        exact RatFunc.denom_ne_zero a_rf
          (IsFractionRing.injective k[X] (RatFunc k) (h0.trans (map_zero _).symm))
      rw [← div_eq_iff hden_ne, RatFunc.num_div_denom]
    have hnum_in_p0 : a_rf.num ∈ p₀ := by
      change toS0 a_rf.num ∈ M₀
      rw [hnum_eq]
      exact Ideal.mul_mem_right _ M₀ ha_M0
    intro hbot
    rw [hbot] at hnum_in_p0
    exact hnum_ne (Ideal.mem_bot.mp hnum_in_p0)
  -- Since `k` is algebraically closed, `p₀ = Ideal.span {X - C t₀}` with `t₀ ≠ 0`
  obtain ⟨q, hq⟩ := IsPrincipalIdealRing.principal p₀
  have hq_span : p₀ = Ideal.span {q} := hq
  have hq_ne : q ≠ 0 := fun h0 => hp0_ne_bot (by rw [hq_span, h0, Ideal.span_singleton_eq_bot])
  have hq_prime : (Ideal.span {q}).IsPrime := by rw [← hq_span]; exact hp0_prime
  have hq_irr : Irreducible q := irreducible_iff_prime.mpr ((Ideal.span_singleton_prime hq_ne).mp hq_prime)
  have hq_deg : q.degree ≠ 0 := fun hd0 =>
    hq_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr hd0)
  obtain ⟨t₀, ht₀_root⟩ := IsAlgClosed.exists_root q hq_deg
  have hXt0_assoc : Associated (Polynomial.X - Polynomial.C t₀) q :=
    (Polynomial.irreducible_X_sub_C t₀).associated_of_dvd hq_irr (Polynomial.dvd_iff_isRoot.mpr ht₀_root)
  have hp0_eq : p₀ = Ideal.span {Polynomial.X - Polynomial.C t₀} := by
    rw [hq_span]; exact (Ideal.span_singleton_eq_span_singleton.mpr hXt0_assoc).symm
  have ht₀_ne : t₀ ≠ 0 := by
    rintro rfl
    apply hX_not_p0
    rw [hp0_eq, map_zero, sub_zero]
    exact Ideal.mem_span_singleton_self _
  -- Check evaluation formula for every `z ∈ V.fnLocal v₀`
  refine ⟨t₀, ht₀_ne, ?_⟩
  intro z a c P d haz ha_m hιz
  let diff_R0 : R₀ := e_R0 (a - πV.spOs v₀ c)
  have hdiff_M0 : algebraMap R₀ S₀ diff_R0 ∈ M₀ := by
    have hdiff_MR0 : diff_R0 ∈ M_R0 := Ideal.mem_map_of_mem _ ha_m
    have hunder : M₀.under R₀ = M_R0 := hM0_over.1.symm
    rw [← hunder] at hdiff_MR0
    exact hdiff_MR0
  have hpoly_eq : toS0 (P - Polynomial.C c * Polynomial.X ^ d) =
      algebraMap R₀ S₀ diff_R0 * toS0 (Polynomial.X ^ d) := by
    apply Subtype.ext
    change algebraMap k[X] (RatFunc k) (P - Polynomial.C c * Polynomial.X ^ d) =
      ι (V.toFn v₀ (a - πV.spOs v₀ c)) * algebraMap k[X] (RatFunc k) (Polynomial.X ^ d)
    rw [map_sub, map_mul, map_pow, map_sub, haz, πV.toFn_spOs, map_sub]
    have hC_eq : algebraMap k[X] (RatFunc k) (Polynomial.C c) = ι (πV.spFn c) :=
      (ι.commutes c).symm
    have hX_pow_eq : algebraMap k[X] (RatFunc k) Polynomial.X ^ d = (RatFunc.X (K := k)) ^ d := rfl
    have hX_pow_ne : (RatFunc.X (K := k)) ^ d ≠ 0 := pow_ne_zero d (RatFunc.X_ne_zero (K := k))
    rw [hC_eq, hX_pow_eq, hιz, sub_mul, div_mul_cancel₀ _ hX_pow_ne]
  have hmem_p0 : P - Polynomial.C c * Polynomial.X ^ d ∈ p₀ := by
    change toS0 (P - Polynomial.C c * Polynomial.X ^ d) ∈ M₀
    rw [hpoly_eq]
    exact Ideal.mul_mem_right _ M₀ hdiff_M0
  rw [hp0_eq, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, sub_eq_zero] at hmem_p0
  exact hmem_p0.symm

/-! ### Base-changed open chart `Sp (K3Ring k C s) ≅ geomProj ⁻¹ᵁ k3W C s` and Dimension ≤ 2 -/

private abbrev kAlg : Type := AlgebraicClosure ℚ

private abbrev k3Wk (C : ℕ) (s : ℤ) : (Geometry.geom (k3Pi C s)).Opens :=
  (geomProj (k3Pi C s)) ⁻¹ᵁ k3W C s

/-- Canonical isomorphism `Sp (K3Ring (AlgebraicClosure ℚ) C s) ≅ (k3Wk C s : Scheme)`
compatible with both `geomProj` and `geomπ`. -/
private def k3OpenIso_k (C : ℕ) (s : ℤ) :
    Sp (K3Ring kAlg C s) ≅ (k3Wk C s : Scheme) := by
  let p_k := geomProj (k3Pi C s)
  let π_k := geomπ (k3Pi C s)
  let toXk : Sp (K3Ring kAlg C s) ⟶ Geometry.geom (k3Pi C s) :=
    pullback.lift
      (Sp.map (k3RingMap (algebraMap ℚ kAlg) C s) ≫ k3Open C s)
      (Sp.map (algebraMap kAlg (K3Ring kAlg C s)))
      (by
        rw [Category.assoc, k3Open_comp_pi]
        change Sp.map (k3RingMap (algebraMap ℚ kAlg) C s) ≫ Sp.map (algebraMap ℚ (K3Ring ℚ C s)) =
          Sp.map (algebraMap kAlg (K3Ring kAlg C s)) ≫ Sp.map (algebraMap ℚ kAlg)
        rw [← Sp.map_comp, ← Sp.map_comp]
        congr 1
        ext q
        show k3RingMap (algebraMap ℚ kAlg) C s (Ideal.Quotient.mk _ (MvPolynomial.C q)) =
          Ideal.Quotient.mk _ (MvPolynomial.C (algebraMap ℚ kAlg q))
        simp [k3RingMap, MvPolynomial.map_C])
  have hrange : Set.range toXk ⊆ ((k3Wk C s : (Geometry.geom (k3Pi C s)).Opens) : Set (Geometry.geom (k3Pi C s))) := by
    rintro _ ⟨z, rfl⟩
    change p_k (toXk z) ∈ (k3W C s : Set (k3X C s))
    have hcomp : p_k (toXk z) = (toXk ≫ p_k) z := rfl
    rw [hcomp, pullback.lift_fst]
    change k3Open C s (Sp.map (k3RingMap (algebraMap ℚ kAlg) C s) z) ∈ (k3D C s)ᶜ
    rw [Set.mem_compl_iff, k3D, Set.mem_compl_iff, not_not]
    exact Set.mem_range_self _
  let hom : Sp (K3Ring kAlg C s) ⟶ (k3Wk C s : Scheme) :=
    IsOpenImmersion.lift (k3Wk C s).ι toXk (by rwa [Scheme.Opens.range_ι])
  have hhom_ι : hom ≫ (k3Wk C s).ι = toXk := IsOpenImmersion.lift_fac _ _ _
  -- Construct inverse via `pullbackSpecIso` + `k3RingTensorEquiv`
  let eqRing : TensorProduct ℚ (K3Ring ℚ C s) kAlg ≃+* K3Ring kAlg C s :=
    (Algebra.TensorProduct.comm ℚ (K3Ring ℚ C s) kAlg).toRingEquiv.trans
      (k3RingTensorEquiv (R := ℚ) (S := kAlg) C s).toRingEquiv
  let toAff : (k3Wk C s : Scheme) ⟶ k3Aff C s :=
    (p_k ∣_ k3W C s) ≫ (k3OpenIso C s).inv
  have htoAff_comp : toAff ≫ k3AffPi C s = ((k3Wk C s).ι ≫ π_k) ≫ geomBase ℚ := by
    dsimp only [toAff]
    rw [Category.assoc, ← k3Open_comp_pi, ← k3OpenIso_hom_comp_ι, Category.assoc,
      Iso.inv_hom_id_assoc, morphismRestrict_ι_assoc]
    change (k3Wk C s).ι ≫ p_k ≫ k3Pi C s = (k3Wk C s).ι ≫ π_k ≫ geomBase ℚ
    rw [pullback.condition]
  let toPB : (k3Wk C s : Scheme) ⟶ pullback (k3AffPi C s) (geomBase ℚ) :=
    pullback.lift toAff ((k3Wk C s).ι ≫ π_k) htoAff_comp
  let pbIso : pullback (k3AffPi C s) (geomBase ℚ) ≅ Sp (TensorProduct ℚ (K3Ring ℚ C s) kAlg) :=
    pullbackSpecIso ℚ (K3Ring ℚ C s) kAlg
  have hpb_fst : pbIso.inv ≫ pullback.fst (k3AffPi C s) (geomBase ℚ) =
      Sp.map (Algebra.TensorProduct.includeLeftRingHom :
        K3Ring ℚ C s →+* TensorProduct ℚ (K3Ring ℚ C s) kAlg) :=
    pullbackSpecIso_inv_fst ℚ (K3Ring ℚ C s) kAlg
  have hpb_snd : pbIso.inv ≫ pullback.snd (k3AffPi C s) (geomBase ℚ) =
      Sp.map (Algebra.TensorProduct.includeRight.toRingHom :
        kAlg →+* TensorProduct ℚ (K3Ring ℚ C s) kAlg) :=
    pullbackSpecIso_inv_snd ℚ (K3Ring ℚ C s) kAlg
  let fEq : TensorProduct ℚ (K3Ring ℚ C s) kAlg →+* K3Ring kAlg C s := eqRing
  let gEq : K3Ring kAlg C s →+* TensorProduct ℚ (K3Ring ℚ C s) kAlg := eqRing.symm
  let mHom : Sp (K3Ring kAlg C s) ⟶ Sp (TensorProduct ℚ (K3Ring ℚ C s) kAlg) :=
    Sp.map fEq
  let mInv : Sp (TensorProduct ℚ (K3Ring ℚ C s) kAlg) ⟶ Sp (K3Ring kAlg C s) :=
    Sp.map gEq
  let inv : (k3Wk C s : Scheme) ⟶ Sp (K3Ring kAlg C s) :=
    toPB ≫ pbIso.hom ≫ mInv
  have heqRing_left : ∀ r : K3Ring ℚ C s,
      eqRing (r ⊗ₜ[ℚ] (1 : kAlg)) = k3RingMap (algebraMap ℚ kAlg) C s r := by
    let e := k3RingTensorEquiv (R := ℚ) (S := kAlg) C s
    let lhs : K3Ring ℚ C s →ₐ[ℚ] K3Ring kAlg C s :=
      { toRingHom := e.toRingHom.comp
          (Algebra.TensorProduct.includeRight (R := ℚ) (A := kAlg) (B := K3Ring ℚ C s)).toRingHom
        commutes' := fun a => by
          change e ((1 : kAlg) ⊗ₜ[ℚ] (algebraMap ℚ (K3Ring ℚ C s) a)) =
            algebraMap ℚ (K3Ring kAlg C s) a
          rw [← Algebra.TensorProduct.algebraMap_apply' (R := ℚ) (A := kAlg) (B := K3Ring ℚ C s),
            IsScalarTower.algebraMap_apply ℚ kAlg (kAlg ⊗[ℚ] K3Ring ℚ C s),
            e.commutes, ← IsScalarTower.algebraMap_apply] }
    let rhs : K3Ring ℚ C s →ₐ[ℚ] K3Ring kAlg C s :=
      { toRingHom := k3RingMap (algebraMap ℚ kAlg) C s
        commutes' := fun a => by
          show k3RingMap (algebraMap ℚ kAlg) C s (Ideal.Quotient.mk _ (MvPolynomial.C a)) =
            Ideal.Quotient.mk _ (MvPolynomial.C (algebraMap ℚ kAlg a))
          simp [k3RingMap, MvPolynomial.map_C] }
    have hgen : ∀ (x : K3Ring ℚ C s) (y : K3Ring kAlg C s),
        e.symm y = (1 : kAlg) ⊗ₜ[ℚ] x → e ((1 : kAlg) ⊗ₜ[ℚ] x) = y := fun x y h => by
      rw [← h, e.apply_symm_apply]
    have heq : lhs = rhs := by
      apply k3AlgHom_ext
      · exact (hgen kCoord kCoord (by simp [e, k3RingTensorEquiv])).trans (k3RingMap_k _ C s).symm
      · exact (hgen uCoord uCoord (by simp [e, k3RingTensorEquiv])).trans (k3RingMap_u _ C s).symm
      · exact (hgen uInvCoord uInvCoord (by simp [e, k3RingTensorEquiv])).trans (k3RingMap_uInv _ C s).symm
      · exact (hgen vCoord vCoord (by simp [e, k3RingTensorEquiv])).trans (k3RingMap_v _ C s).symm
      · exact (hgen vInvCoord vInvCoord (by simp [e, k3RingTensorEquiv])).trans (k3RingMap_vInv _ C s).symm
    intro r
    change e ((Algebra.TensorProduct.comm ℚ (K3Ring ℚ C s) kAlg) (r ⊗ₜ[ℚ] (1 : kAlg))) =
      k3RingMap (algebraMap ℚ kAlg) C s r
    rw [Algebra.TensorProduct.comm_tmul]
    exact AlgHom.congr_fun heq r
  have heqRing_right : ∀ c : kAlg,
      eqRing ((1 : K3Ring ℚ C s) ⊗ₜ[ℚ] c) = algebraMap kAlg (K3Ring kAlg C s) c := by
    intro c
    change (k3RingTensorEquiv (R := ℚ) (S := kAlg) C s)
      ((Algebra.TensorProduct.comm ℚ (K3Ring ℚ C s) kAlg) ((1 : K3Ring ℚ C s) ⊗ₜ[ℚ] c)) =
      algebraMap kAlg (K3Ring kAlg C s) c
    rw [Algebra.TensorProduct.comm_tmul]
    exact (k3RingTensorEquiv (R := ℚ) (S := kAlg) C s).commutes c
  have hhom_toAff : hom ≫ toAff = Sp.map (k3RingMap (algebraMap ℚ kAlg) C s) := by
    rw [← cancel_mono (k3Open C s), Category.assoc, ← k3OpenIso_hom_comp_ι]
    dsimp only [toAff]
    rw [Category.assoc, Iso.inv_hom_id_assoc, morphismRestrict_ι,
      ← Category.assoc, hhom_ι, k3OpenIso_hom_comp_ι]
    exact pullback.lift_fst _ _ _
  have hhom_inv : hom ≫ inv = 𝟙 (Sp (K3Ring kAlg C s)) := by
    have hcomp_pb : hom ≫ toPB = mHom ≫ pbIso.inv := by
      apply pullback.hom_ext
      · dsimp only [mHom]
        rw [Category.assoc, pullback.lift_fst, hhom_toAff, Category.assoc, hpb_fst, ← Sp.map_comp]
        congr 1; apply RingHom.ext; intro r; exact (heqRing_left r).symm
      · dsimp only [mHom]
        rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hhom_ι, pullback.lift_snd,
          Category.assoc, hpb_snd, ← Sp.map_comp]
        congr 1; apply RingHom.ext; intro c; exact (heqRing_right c).symm
    dsimp only [inv]
    rw [← Category.assoc, ← Category.assoc, hcomp_pb, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc]
    dsimp only [mHom, mInv]
    rw [← Sp.map_comp]
    have hid : fEq.comp gEq = RingHom.id _ := by
      apply RingHom.ext; intro x; exact eqRing.apply_symm_apply x
    rw [hid, Sp.map_id]
  have hinv_hom : inv ≫ hom = 𝟙 (k3Wk C s : Scheme) := by
    rw [← cancel_mono (k3Wk C s).ι, Category.id_comp, Category.assoc, hhom_ι]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      dsimp only [inv]
      have h1 : mInv ≫ Sp.map (k3RingMap (algebraMap ℚ kAlg) C s) =
          pbIso.inv ≫ pullback.fst (k3AffPi C s) (geomBase ℚ) := by
        dsimp only [mInv]
        rw [hpb_fst, ← Sp.map_comp]
        congr 1; apply RingHom.ext; intro r
        apply eqRing.injective
        change eqRing (eqRing.symm (k3RingMap (algebraMap ℚ kAlg) C s r)) = eqRing (r ⊗ₜ[ℚ] (1 : kAlg))
        rw [eqRing.apply_symm_apply]
        exact (heqRing_left r).symm
      rw [Category.assoc, Category.assoc, ← Category.assoc mInv,
        h1, Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_fst_assoc]
      dsimp only [toAff]
      rw [Category.assoc, ← k3OpenIso_hom_comp_ι, Iso.inv_hom_id_assoc, morphismRestrict_ι]
    · rw [Category.assoc, pullback.lift_snd]
      dsimp only [inv]
      have h2 : mInv ≫ Sp.map (algebraMap kAlg (K3Ring kAlg C s)) =
          pbIso.inv ≫ pullback.snd (k3AffPi C s) (geomBase ℚ) := by
        dsimp only [mInv]
        rw [hpb_snd, ← Sp.map_comp]
        congr 1; apply RingHom.ext; intro c
        apply eqRing.injective
        change eqRing (eqRing.symm (algebraMap kAlg (K3Ring kAlg C s) c)) = eqRing ((1 : K3Ring ℚ C s) ⊗ₜ[ℚ] c)
        rw [eqRing.apply_symm_apply]
        exact (heqRing_right c).symm
      rw [Category.assoc, Category.assoc, h2, Iso.hom_inv_id_assoc, pullback.lift_snd]
  exact ⟨hom, inv, hhom_inv, hinv_hom⟩

private lemma k3OpenIso_k_hom_comp_p (C : ℕ) (s : ℤ) :
    (k3OpenIso_k C s).hom ≫ (k3Wk C s).ι ≫ geomProj (k3Pi C s) =
      Sp.map (k3RingMap (algebraMap ℚ kAlg) C s) ≫ k3Open C s := by
  dsimp only [k3OpenIso_k]
  rw [← Category.assoc, IsOpenImmersion.lift_fac, pullback.lift_fst]

private lemma k3OpenIso_k_hom_comp_π (C : ℕ) (s : ℤ) :
    (k3OpenIso_k C s).hom ≫ (k3Wk C s).ι ≫ geomπ (k3Pi C s) =
      Sp.map (algebraMap kAlg (K3Ring kAlg C s)) := by
  dsimp only [k3OpenIso_k]
  rw [← Category.assoc, IsOpenImmersion.lift_fac, pullback.lift_snd]

/-- Generic helper: for a finite-type domain `A` over a field `K`,
`Order.height (genericPoint (Sp A)) = (algebraMap K (FractionRing A)).trdegENat`. -/
private lemma height_genericPoint_sp_eq_trdeg (K A : Type) [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] :
    Order.height (genericPoint (Sp A)) = (algebraMap K (FractionRing A)).trdegENat := by
  let f : Sp A ⟶ Sp K := Sp.map (algebraMap K A)
  have : LocallyOfFiniteType f := by
    unfold f Sp.map
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : IsIntegral (Sp A) := inferInstanceAs (IsIntegral (Spec (CommRingCat.of A)))
  have hht_spFn : Order.height (genericPoint (Sp A)) = f.spFn.trdegENat := by
    let η := genericPoint (Sp A)
    let r : (Sp A).Fn →+* (Sp A).residueField η := IsLocalRing.residue ((Sp A).Os η)
    have eq : (Sp A).ptRes η = (Sp A).ptFn.map r := rfl
    rw [f.height_eq_trdeg η, eq, Scheme.pt.pt_map, f.pt_ptFn_sp, Sp.pt_map, Sp.toRingHom_pt,
      RingHom.trdegENat_comp_field,
      RingHom.trdegENat_of_surjective (f := r) (IsLocalRing.residue_surjective (R := (Sp A).Os η)),
      add_zero]
  rw [hht_spFn]
  let idAff : Sp A ⟶ Sp A := 𝟙 (Sp A)
  let toAffFn : A →+* (Sp A).Fn := idAff.spFn
  have hcompat : ∀ c : K, toAffFn (algebraMap K A c) = f.spFn c := by
    intro c
    dsimp only [toAffFn, idAff, f]
    rw [← Scheme.Hom.spFn_comp_map (𝟙 (Sp A)) (algebraMap K A) c, Category.id_comp]
  have hfrac : letI := toAffFn.toAlgebra; IsFractionRing A (Sp A).Fn := by
    have : Nonempty (⊤ : (Sp A).Opens) := ⟨⟨genericPoint (Sp A), trivial⟩⟩
    let : Algebra Γ(Sp A, ⊤) (Sp A).Fn :=
      inferInstanceAs (Algebra Γ(Sp A, ⊤) (Sp A).functionField)
    have : IsFractionRing Γ(Sp A, ⊤) (Sp A).Fn :=
      functionField_isFractionRing_of_isAffineOpen (Sp A) ⊤ (isAffineOpen_top _)
    let : Algebra A (Sp A).Fn := toAffFn.toAlgebra
    refine IsFractionRing.of_ringEquiv_left (Sp.global (R := A)) (fun r => ?_)
    change toAffFn r = ((Sp A).germToFunctionField ⊤).hom (Sp.global r)
    have hx : genericPoint (Sp A) ∈ (⊤ : (Sp A).Opens) := trivial
    rw [← (Sp A).algebraMap_germ_eq_germToFunctionField hx (Sp.global r)]
    change idAff.spFn r =
      (Sp A).toFn (genericPoint _) ((Sp A).germOs ⊤ (genericPoint _) hx (Sp.global r))
    rw [← idAff.toFn_spOs (genericPoint _), Scheme.Hom.spOs_apply,
      Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply, Sp.raw_eq_germ]
    erw [Scheme.Hom.mapOs_germOs]
    congr 1
  let : Algebra A (Sp A).Fn := toAffFn.toAlgebra
  have : IsFractionRing A (Sp A).Fn := hfrac
  let eFrac : FractionRing A ≃ₐ[A] (Sp A).Fn :=
    IsLocalization.algEquiv (nonZeroDivisors A) (FractionRing A) (Sp A).Fn
  have hcomp : eFrac.toRingHom.comp (algebraMap K (FractionRing A)) = f.spFn := by
    apply RingHom.ext; intro c
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply K A (FractionRing A)]
    change eFrac (algebraMap A (FractionRing A) (algebraMap K A c)) = f.spFn c
    rw [eFrac.commutes]
    exact hcompat c
  rw [← hcomp, RingHom.trdegENat_comp_field,
    RingHom.trdegENat_of_surjective (f := eFrac.toRingHom) eFrac.surjective, add_zero]

private lemma trdegENat_adjoin_singleton_le_one {K L : Type} [Field K] [Field L] [Algebra K L]
    (x : L) :
    (algebraMap K (IntermediateField.adjoin K ({x} : Set L))).trdegENat ≤ 1 := by
  let E := IntermediateField.adjoin K ({x} : Set L)
  by_cases hx : IsAlgebraic K x
  · have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hx.isIntegral
    rw [RingHom.trdegENat_of_finite (f := algebraMap K E) (RingHom.finite_algebraMap.mpr inferInstance)]
    exact bot_le
  · have haeval_inj : Function.Injective (Polynomial.aeval (R := K) x) :=
      transcendental_iff_injective.mp hx
    have hxE : x ∈ E := IntermediateField.subset_adjoin K {x} (Set.mem_singleton x)
    let xE : E := ⟨x, hxE⟩
    have hφ_inj : Function.Injective (Polynomial.aeval (R := K) xE) := fun p q hpq =>
      haeval_inj (by
        have h1 : E.val (Polynomial.aeval xE p) = E.val (Polynomial.aeval xE q) :=
          congrArg Subtype.val hpq
        rw [← Polynomial.aeval_algHom_apply E.val, ← Polynomial.aeval_algHom_apply E.val] at h1
        exact h1)
    let φ : RatFunc K →ₐ[K] E :=
      IsFractionRing.liftAlgHom (K := RatFunc K) (g := Polynomial.aeval (R := K) xE) hφ_inj
    have hφ_X : φ (algebraMap K[X] (RatFunc K) Polynomial.X) = xE := by
      dsimp only [φ]
      rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
      exact Polynomial.aeval_X xE
    have hφ_surj : Function.Surjective φ := by
      intro ⟨y, hy⟩
      have hle : E ≤ (E.val.comp φ).fieldRange := by
        rw [IntermediateField.adjoin_le_iff]
        intro t ht
        rw [Set.mem_singleton_iff.mp ht]
        exact ⟨RatFunc.X, congrArg Subtype.val hφ_X⟩
      obtain ⟨r, hr⟩ := hle hy
      exact ⟨r, Subtype.ext hr⟩
    have hcomp : φ.toRingHom.comp (algebraMap K (RatFunc K)) = algebraMap K E := by
      apply RingHom.ext; intro c; exact φ.commutes c
    rw [← hcomp, RingHom.trdegENat_comp_field,
      RingHom.trdegENat_of_surjective (f := φ.toRingHom) hφ_surj, add_zero]
    -- `trdeg K (RatFunc K) = Order.height (genericPoint (Sp K[X])) ≤ ringKrullDim K[X] ≤ 1`
    have htr_eq : (algebraMap K (RatFunc K)).trdegENat = Order.height (genericPoint (Sp K[X])) := by
      let eRF : FractionRing K[X] ≃ₐ[K[X]] RatFunc K :=
        IsLocalization.algEquiv (nonZeroDivisors K[X]) (FractionRing K[X]) (RatFunc K)
      have hcomp2 : eRF.toRingHom.comp (algebraMap K (FractionRing K[X])) = algebraMap K (RatFunc K) := by
        apply RingHom.ext; intro c
        rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply K K[X] (FractionRing K[X])]
        change eRF (algebraMap K[X] (FractionRing K[X]) (algebraMap K K[X] c)) = _
        rw [eRF.commutes]; rfl
      rw [height_genericPoint_sp_eq_trdeg K K[X], ← hcomp2, RingHom.trdegENat_comp_field,
        RingHom.trdegENat_of_surjective (f := eRF.toRingHom) eRF.surjective, add_zero]
    rw [htr_eq]
    have hdim_le : (Order.height (genericPoint (Sp K[X])) : WithBot ℕ∞) ≤ (1 : ℕ) := by
      calc (Order.height (genericPoint (Sp K[X])) : WithBot ℕ∞)
          ≤ topologicalKrullDim (Sp K[X]) := Scheme.height_le_dim _
        _ = ringKrullDim K[X] := topologicalKrullDim_sp K[X]
        _ ≤ (1 : ℕ) := Ring.krullDimLE_iff.mp
            (Ring.krullDimLE_one_iff_of_isPrime_bot.mpr fun I hI hI' => hI'.isMaximal hI)
    exact_mod_cast hdim_le

/-- The geometric surface `Geometry.geom (k3Pi C s)` has dimension `≤ 2`. -/
private lemma height_genericPoint_geom_k3_le_two (C : ℕ) (s : ℤ) :
    Order.height (genericPoint (Geometry.geom (k3Pi C s))) ≤ 2 := by
  let X_k := Geometry.geom (k3Pi C s)
  let π_k := geomπ (k3Pi C s)
  have : IsIntegral X_k :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback _ _)
  have : IsProjective π_k := inferInstance
  have : IsProper π_k := IsProjective.isProper π_k
  have : IsDomain (K3Ring kAlg C s) := k3Ring_isDomain C s
  let j : Sp (K3Ring kAlg C s) ⟶ X_k := (k3OpenIso_k C s).hom ≫ (k3Wk C s).ι
  have : IsOpenImmersion j := inferInstance
  have hj_dom : IsDominant j := by
    have : Nonempty (Sp (K3Ring kAlg C s)) := inferInstance
    refine ⟨j.isOpenEmbedding.isOpen_range.dense ⟨j (Classical.arbitrary _), Set.mem_range_self _⟩⟩
  have hgen : j (genericPoint (Sp (K3Ring kAlg C s))) = genericPoint X_k := j.genericPoint_map
  rw [← hgen, π_k.height_eq_of_isOpenImmersion j (genericPoint (Sp (K3Ring kAlg C s)))]
  set A := K3Ring kAlg C s
  rw [height_genericPoint_sp_eq_trdeg kAlg A]
  -- Tower `kAlg ⊂ E₁ = kAlg(u) ⊂ E₂ = E₁(v) ⊂ FractionRing A` (algebraic over `E₂`!)
  set F := FractionRing A
  let uF : F := algebraMap A F uCoord
  let vF : F := algebraMap A F vCoord
  let kF : F := algebraMap A F kCoord
  let E₁ : IntermediateField kAlg F := IntermediateField.adjoin kAlg ({uF} : Set F)
  let E₂ : IntermediateField E₁ F := IntermediateField.adjoin E₁ ({vF} : Set F)
  have h1 : (algebraMap kAlg E₁).trdegENat ≤ 1 := trdegENat_adjoin_singleton_le_one uF
  have h2 : (algebraMap E₁ E₂).trdegENat ≤ 1 := trdegENat_adjoin_singleton_le_one vF
  -- Show `E₂ ↪ F` is algebraic: `uF⁻¹, vF⁻¹ ∈ E₂` and `5 * kF^2 ∈ E₂`
  have hu_E2 : uF ∈ E₂ := IntermediateField.algebraMap_mem E₂
    ⟨uF, IntermediateField.subset_adjoin kAlg _ (Set.mem_singleton uF)⟩
  have hv_E2 : vF ∈ E₂ := IntermediateField.subset_adjoin E₁ _ (Set.mem_singleton vF)
  have huinv_E2 : algebraMap A F uInvCoord ∈ E₂ := by
    have heq : algebraMap A F uInvCoord = uF⁻¹ :=
      (inv_eq_of_mul_eq_one_right (by rw [← map_mul, uCoord_mul_uInvCoord, map_one])).symm
    rw [heq]; exact inv_mem hu_E2
  have hvinv_E2 : algebraMap A F vInvCoord ∈ E₂ := by
    have heq : algebraMap A F vInvCoord = vF⁻¹ :=
      (inv_eq_of_mul_eq_one_right (by rw [← map_mul, vCoord_mul_vInvCoord, map_one])).symm
    rw [heq]; exact inv_mem hv_E2
  have hk_alg : IsAlgebraic E₂ kF := by
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap kAlg F).injective
    have hrel := congrArg (algebraMap A F) (k3Ring_eq (B := kAlg) (C := C) (s := s))
    simp only [map_zero, map_add, map_sub, map_mul, map_pow, map_ofNat, map_natCast] at hrel
    rw [map_intCast (algebraMap A F) s] at hrel
    let rhs : F := uF - algebraMap A F uInvCoord - (s : F) * (vF - algebraMap A F vInvCoord) - 5 * (C : F)
    have hrhs_E2 : rhs ∈ E₂ :=
      sub_mem (sub_mem (sub_mem hu_E2 huinv_E2)
        (mul_mem (intCast_mem E₂ s) (sub_mem hv_E2 hvinv_E2)))
        (mul_mem (ofNat_mem E₂ 5) (natCast_mem E₂ C))
    have hk_sq : 5 * kF ^ 2 = rhs := by dsimp only [rhs, kF, uF, vF]; linear_combination hrel
    refine ⟨Polynomial.C (5 : E₂) * Polynomial.X ^ 2 - Polynomial.C ⟨rhs, hrhs_E2⟩, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : E₂[X] => p.coeff 2) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C, Polynomial.coeff_zero, ↓reduceIte, mul_one,
        show (2 : ℕ) ≠ 0 by omega, sub_zero] at hc
      have h50 : (5 : F) = 0 := congrArg Subtype.val hc
      exact (by norm_num : (5 : F) ≠ 0) h50
    · simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      change 5 * kF ^ 2 - rhs = 0
      rw [hk_sq, sub_self]
  have halg_F : Algebra.IsAlgebraic E₂ F := by
    let E₃ : IntermediateField E₂ F := IntermediateField.adjoin E₂ ({kF} : Set F)
    have hA_in_E3 : ∀ r : A, algebraMap A F r ∈ E₃ := by
      intro r
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
      induction p using MvPolynomial.induction_on with
      | C c =>
          have : algebraMap A F (Ideal.Quotient.mk (k3Ideal kAlg C s) (MvPolynomial.C c)) =
              algebraMap kAlg F c := rfl
          rw [this]
          exact IntermediateField.algebraMap_mem E₃
            (algebraMap E₁ E₂ (algebraMap kAlg E₁ c))
      | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add]; exact add_mem hp₁ hp₂
      | mul_X p i hp =>
          rw [map_mul, map_mul]
          refine mul_mem hp ?_
          fin_cases i
          · exact IntermediateField.subset_adjoin E₂ _ (Set.mem_singleton kF)
          · exact IntermediateField.algebraMap_mem E₃ ⟨uF, hu_E2⟩
          · exact IntermediateField.algebraMap_mem E₃ ⟨algebraMap A F uInvCoord, huinv_E2⟩
          · exact IntermediateField.algebraMap_mem E₃ ⟨vF, hv_E2⟩
          · exact IntermediateField.algebraMap_mem E₃ ⟨algebraMap A F vInvCoord, hvinv_E2⟩
    have hE3_top : E₃ = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) y
      have hb_ne : algebraMap A F b ≠ 0 := by
        intro h0
        exact nonZeroDivisors.ne_zero b.2 (IsFractionRing.injective A F (h0.trans (map_zero _).symm))
      have hy_eq : y = algebraMap A F a / algebraMap A F b := (eq_div_iff hb_ne).mpr hab
      rw [hy_eq]
      exact div_mem (hA_in_E3 a) (hA_in_E3 b)
    have hfd_E3 : FiniteDimensional E₂ F := by
      have h1' : FiniteDimensional E₂ E₃ := IntermediateField.adjoin.finiteDimensional hk_alg.isIntegral
      rw [hE3_top] at h1'
      exact Module.Finite.equiv (IntermediateField.topEquiv (F := E₂) (E := F)).toLinearEquiv
    exact Algebra.IsIntegral.isAlgebraic (R := E₂)
  have h3 : (algebraMap E₂ F).trdegENat = 0 := by
    rw [RingHom.trdegENat_algebraMap, trdeg_eq_zero_iff.mpr halg_F, map_zero]
  have hcomp : (algebraMap E₂ F).comp ((algebraMap E₁ E₂).comp (algebraMap kAlg E₁)) =
      algebraMap kAlg F := by
    ext c; rfl
  rw [← hcomp, RingHom.trdegENat_comp_field, RingHom.trdegENat_comp_field, h3, add_zero]
  exact (add_le_add h1 h2).trans (by norm_num)

/-- Any positive-dimensional integral closed subvariety `Y ↪ geom (k3Pi C s)` that fails to be
of log general type relative to `D_k` has dimension `1` (is a curve). -/
private lemma dim_eq_one_of_bad_subvariety {C : ℕ} (hC : 1 ≤ C) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {Y : Scheme.{0}} [IsIntegral Y] [Nontrivial Y]
    (i : Y ⟶ Geometry.geom (k3Pi C s)) [IsClosedImmersion i]
    (hnb : ¬ LogGeneral (i ≫ geomπ (k3Pi C s)) (i ⁻¹' (geomProj (k3Pi C s) ⁻¹' k3D C s))) :
    topologicalKrullDim Y = 1 := by
  let X_k := Geometry.geom (k3Pi C s)
  let π_k := geomπ (k3Pi C s)
  let D_k := geomProj (k3Pi C s) ⁻¹' k3D C s
  have : IsIntegral X_k :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback _ _)
  have hnot_iso : ¬ IsIso i := by
    intro hiso
    apply hnb
    obtain ⟨V, f, hf, hbig⟩ := k3Pair_geomLogGeneral hC hs
    have : IsIntegral V := hf.integral
    have hpre : (f ≫ inv i) ⁻¹' (i ⁻¹' D_k) = f ⁻¹' D_k := by
      change ((f ≫ inv i) ≫ i) ⁻¹' D_k = f ⁻¹' D_k
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have hcomp : (f ≫ inv i) ≫ (i ≫ π_k) = f ≫ π_k := by
      rw [Category.assoc, IsIso.inv_hom_id_assoc]
    refine ⟨V, f ≫ inv i, ⟨hf.integral, hcomp.symm ▸ hf.projective,
      hf.birat.comp (Birat.of_isIso (inv i)), ?_⟩, ?_⟩
    · rw [hcomp, hpre]; exact hf.snc
    · rw [hcomp, hpre]; exact hbig
  have hgen_ne : i (genericPoint Y) ≠ genericPoint X_k := by
    intro heq
    apply hnot_iso
    have hdom : IsDominant i := by
      rw [isDominant_iff, DenseRange]
      intro x
      exact ((genericPoint_spec X_k).specializes trivial).mem_closed isClosed_closure
        (subset_closure ⟨genericPoint Y, heq⟩)
    have : IsSchemeTheoreticallyDominant i := IsSchemeTheoreticallyDominant.of_isDominant i
    exact IsSchemeTheoreticallyDominant.isIso i
  have hle_gen : i (genericPoint Y) ≤ genericPoint X_k := (genericPoint_spec X_k).specializes trivial
  have hlt_gen : i (genericPoint Y) < genericPoint X_k :=
    lt_iff_le_not_ge.mpr ⟨hle_gen, fun hge => hgen_ne (Specializes.antisymm hge hle_gen).eq⟩
  have hht_Xk : Order.height (genericPoint X_k) ≤ 2 := height_genericPoint_geom_k3_le_two C s
  have hht_Y_lt : Order.height (genericPoint Y) < 2 := by
    rw [← i.height_of_isClosedImmersion]
    exact lt_of_lt_of_le
      (Order.height_strictMono hlt_gen (lt_of_le_of_lt (Order.height_mono hle_gen)
        (lt_of_le_of_lt hht_Xk (by decide : (2 : ℕ∞) < ⊤))))
      hht_Xk
  have hdim_Y_pos : (0 : WithBot ℕ∞) < topologicalKrullDim Y :=
    (OAI.NumberTheory.Vojta.nontrivial_iff_topologicalKrullDim_pos Y).mp inferInstance
  have hdim_Y_eq : topologicalKrullDim Y = Order.height (genericPoint Y) :=
    Scheme.dim_eq_height (x := genericPoint Y) (fun y => (genericPoint_spec Y).specializes trivial)
  have hht_Y_pos : (0 : ℕ∞) < Order.height (genericPoint Y) := by
    rw [hdim_Y_eq] at hdim_Y_pos
    exact_mod_cast hdim_Y_pos
  have hht_Y_one : Order.height (genericPoint Y) = 1 := by
    cases h : Order.height (genericPoint Y) with
    | top => rw [h] at hht_Y_lt; exact absurd hht_Y_lt (by decide)
    | coe n =>
        rw [h] at hht_Y_pos hht_Y_lt
        have h1 : 0 < n := by exact_mod_cast hht_Y_pos
        have h2 : n < 2 := by exact_mod_cast hht_Y_lt
        have hn1 : n = 1 := by omega
        subst hn1; rfl
  rw [hdim_Y_eq, hht_Y_one]; rfl

/-- Generic polynomial rescaling helper for `exists_laurent_of_bad_curve` (factored out over a
field type variable `K` to keep elaboration fast and avoid scheme-instance `whnf` blowup). -/
private lemma rescale_laurent_poly {K : Type*} [Field K] (C : ℕ) (s : ℤ)
    (m r : ℕ) (b : ℤ) (β t₀ u₀ v₀_val : K) (Q_raw : K[X])
    (ht₀_ne : t₀ ≠ 0) (hu₀_eq : u₀ = t₀ ^ m) (hv₀_eq : v₀_val = β * t₀ ^ b)
    (hι_rel :
      5 * (algebraMap K[X] (RatFunc K) Q_raw / (RatFunc.X (K := K)) ^ r) ^ 2 -
      (RatFunc.X (K := K)) ^ m + ((RatFunc.X (K := K)) ^ m)⁻¹ +
      (s : RatFunc K) *
        (algebraMap K (RatFunc K) β * (RatFunc.X (K := K)) ^ b -
          (algebraMap K (RatFunc K) β)⁻¹ * (RatFunc.X (K := K)) ^ (-b)) +
      5 * (C : RatFunc K) = 0) :
    let N := max m b.natAbs
    let Q_new : K[X] := Polynomial.C (t₀⁻¹ ^ r) * Q_raw.comp (Polynomial.C t₀ * Polynomial.X)
    let P : K[X] :=
      Polynomial.C u₀ * Polynomial.X ^ (N + m) - Polynomial.C u₀⁻¹ * Polynomial.X ^ (N - m) -
      Polynomial.C (s : K) *
        (Polynomial.C v₀_val * Polynomial.X ^ ((N : ℤ) + b).toNat -
         Polynomial.C v₀_val⁻¹ * Polynomial.X ^ ((N : ℤ) - b).toNat) -
      Polynomial.C (5 * (C : K)) * Polynomial.X ^ N
    5 * Q_new ^ 2 * Polynomial.X ^ N = Polynomial.X ^ (2 * r) * P := by
  dsimp only
  set N : ℕ := max m b.natAbs
  let Q_new : K[X] := Polynomial.C (t₀⁻¹ ^ r) * Q_raw.comp (Polynomial.C t₀ * Polynomial.X)
  have hN_ge_m : m ≤ N := le_max_left m b.natAbs
  have hN_ge_b : b.natAbs ≤ N := le_max_right m b.natAbs
  set e1 : ℕ := ((N : ℤ) + b).toNat
  set e2 : ℕ := ((N : ℤ) - b).toNat
  have he1 : (e1 : ℤ) = (N : ℤ) + b := by omega
  have he2 : (e2 : ℤ) = (N : ℤ) - b := by omega
  set P_raw : K[X] :=
    Polynomial.X ^ (N + m) - Polynomial.X ^ (N - m) -
    Polynomial.C (s : K) *
      (Polynomial.C β * Polynomial.X ^ e1 - Polynomial.C β⁻¹ * Polynomial.X ^ e2) -
    Polynomial.C (5 * (C : K)) * Polynomial.X ^ N
  have hpoly_raw : 5 * Q_raw ^ 2 * Polynomial.X ^ N = Polynomial.X ^ (2 * r) * P_raw := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    have hXr_ne : (RatFunc.X (K := K)) ^ (2 * r) ≠ 0 := pow_ne_zero _ (RatFunc.X_ne_zero (K := K))
    have hX_ne : RatFunc.X (K := K) ≠ 0 := RatFunc.X_ne_zero (K := K)
    have hmul := congrArg (· * ((RatFunc.X (K := K)) ^ (2 * r) * (RatFunc.X (K := K)) ^ N)) hι_rel
    rw [zero_mul] at hmul
    have hLHS : algebraMap K[X] (RatFunc K) (5 * Q_raw ^ 2 * Polynomial.X ^ N) =
        5 * (algebraMap K[X] (RatFunc K) Q_raw / RatFunc.X ^ r) ^ 2 *
          (RatFunc.X ^ (2 * r) * RatFunc.X ^ N) := by
      simp only [map_mul, map_pow, map_ofNat]
      change 5 * (algebraMap K[X] (RatFunc K) Q_raw) ^ 2 * (RatFunc.X (K := K)) ^ N = _
      rw [div_pow, ← pow_mul, mul_comm r 2]
      field_simp [hXr_ne]
    have hRHS : algebraMap K[X] (RatFunc K) (Polynomial.X ^ (2 * r) * P_raw) =
        ((RatFunc.X (K := K)) ^ m - ((RatFunc.X (K := K)) ^ m)⁻¹ -
          (s : RatFunc K) * (algebraMap K (RatFunc K) β * (RatFunc.X (K := K)) ^ b -
            (algebraMap K (RatFunc K) β)⁻¹ * (RatFunc.X (K := K)) ^ (-b)) -
          5 * (C : RatFunc K)) * (RatFunc.X ^ (2 * r) * RatFunc.X ^ N) := by
      simp only [P_raw, map_mul, map_sub, map_pow, map_ofNat, map_intCast, map_natCast]
      have hC : ∀ a : K, algebraMap K[X] (RatFunc K) (Polynomial.C a) = algebraMap K (RatFunc K) a :=
        fun _ => rfl
      have hX : algebraMap K[X] (RatFunc K) Polynomial.X = RatFunc.X (K := K) := rfl
      rw [hC β, hC β⁻¹, hX, map_inv₀]
      have h1' : (RatFunc.X (K := K)) ^ (N + m) = (RatFunc.X (K := K)) ^ m * (RatFunc.X (K := K)) ^ N := by
        rw [pow_add]; ring
      have h2' : (RatFunc.X (K := K)) ^ (N - m) = ((RatFunc.X (K := K)) ^ m)⁻¹ * (RatFunc.X (K := K)) ^ N := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hX_ne]
        congr 1; omega
      have h3' : (RatFunc.X (K := K)) ^ e1 = (RatFunc.X (K := K)) ^ b * (RatFunc.X (K := K)) ^ N := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hX_ne, he1, add_comm]
      have h4' : (RatFunc.X (K := K)) ^ e2 = (RatFunc.X (K := K)) ^ (-b) * (RatFunc.X (K := K)) ^ N := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hX_ne, he2]; congr 1; omega
      rw [h1', h2', h3', h4']
      ring
    rw [hLHS, hRHS]
    linear_combination hmul
  have hcomp := congrArg (fun p : K[X] => p.comp (Polynomial.C t₀ * Polynomial.X)) hpoly_raw
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.ofNat_comp, Polynomial.X_comp,
    Polynomial.sub_comp, Polynomial.C_comp, P_raw] at hcomp
  have hcomp_mul : ∀ (n : ℕ), (Polynomial.C t₀ * Polynomial.X) ^ n =
      Polynomial.C (t₀ ^ n) * Polynomial.X ^ n := fun n => by rw [mul_pow, ← Polynomial.C_pow]
  have hscaled := congrArg (Polynomial.C (t₀⁻¹ ^ (2 * r + N)) * ·) hcomp
  have hlhs_eq : Polynomial.C (t₀⁻¹ ^ (2 * r + N)) *
      (5 * (Q_raw.comp (Polynomial.C t₀ * Polynomial.X)) ^ 2 * (Polynomial.C t₀ * Polynomial.X) ^ N) =
      5 * Q_new ^ 2 * Polynomial.X ^ N := by
    dsimp only [Q_new]
    rw [hcomp_mul N, mul_pow, ← Polynomial.C_pow]
    have hpow_c : t₀⁻¹ ^ (2 * r + N) * t₀ ^ N = (t₀⁻¹ ^ r) ^ 2 := by
      rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ ht₀_ne, one_pow, mul_one,
        ← pow_mul, mul_comm r 2]
    calc Polynomial.C (t₀⁻¹ ^ (2 * r + N)) *
            (5 * Q_raw.comp (Polynomial.C t₀ * Polynomial.X) ^ 2 * (Polynomial.C (t₀ ^ N) * Polynomial.X ^ N))
        = 5 * (Polynomial.C (t₀⁻¹ ^ (2 * r + N) * t₀ ^ N) *
            Q_raw.comp (Polynomial.C t₀ * Polynomial.X) ^ 2) * Polynomial.X ^ N := by
              rw [Polynomial.C_mul]; ring
      _ = 5 * (Polynomial.C ((t₀⁻¹ ^ r) ^ 2) * Q_raw.comp (Polynomial.C t₀ * Polynomial.X) ^ 2) *
            Polynomial.X ^ N := by rw [hpow_c]
  have hrhs_eq : Polynomial.C (t₀⁻¹ ^ (2 * r + N)) *
      ((Polynomial.C t₀ * Polynomial.X) ^ (2 * r) *
        ((Polynomial.C t₀ * Polynomial.X) ^ (N + m) - (Polynomial.C t₀ * Polynomial.X) ^ (N - m) -
          Polynomial.C (s : K) *
            (Polynomial.C β * (Polynomial.C t₀ * Polynomial.X) ^ e1 -
             Polynomial.C β⁻¹ * (Polynomial.C t₀ * Polynomial.X) ^ e2) -
          Polynomial.C (5 * (C : K)) * (Polynomial.C t₀ * Polynomial.X) ^ N)) =
      Polynomial.X ^ (2 * r) *
        (Polynomial.C u₀ * Polynomial.X ^ (N + m) - Polynomial.C u₀⁻¹ * Polynomial.X ^ (N - m) -
          Polynomial.C (s : K) *
            (Polynomial.C v₀_val * Polynomial.X ^ e1 - Polynomial.C v₀_val⁻¹ * Polynomial.X ^ e2) -
          Polynomial.C (5 * (C : K)) * Polynomial.X ^ N) := by
    rw [hcomp_mul (2 * r), hcomp_mul (N + m), hcomp_mul (N - m), hcomp_mul e1, hcomp_mul e2, hcomp_mul N]
    have hfactor : Polynomial.C (t₀⁻¹ ^ (2 * r + N)) * (Polynomial.C (t₀ ^ (2 * r)) * Polynomial.X ^ (2 * r)) =
        Polynomial.X ^ (2 * r) * Polynomial.C (t₀⁻¹ ^ N) := by
      rw [← mul_assoc, ← Polynomial.C_mul, pow_add, mul_right_comm, ← mul_pow, inv_mul_cancel₀ ht₀_ne,
        one_pow, one_mul, mul_comm]
    rw [← mul_assoc, hfactor, mul_assoc]
    congr 1
    have h1' : t₀⁻¹ ^ N * t₀ ^ (N + m) = u₀ := by
      rw [hu₀_eq, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht₀_ne, one_pow, one_mul]
    have h2' : t₀⁻¹ ^ N * t₀ ^ (N - m) = u₀⁻¹ := by
      rw [hu₀_eq, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, inv_zpow, ← zpow_neg,
        ← zpow_neg, ← zpow_add₀ ht₀_ne]
      congr 1; omega
    have h3' : t₀⁻¹ ^ N * (β * t₀ ^ e1) = v₀_val := by
      rw [hv₀_eq, mul_left_comm, ← zpow_natCast, ← zpow_natCast, inv_zpow, ← zpow_neg,
        ← zpow_add₀ ht₀_ne, he1]
      congr 2; omega
    have h4' : t₀⁻¹ ^ N * (β⁻¹ * t₀ ^ e2) = v₀_val⁻¹ := by
      rw [hv₀_eq, mul_inv, mul_left_comm, ← zpow_natCast, ← zpow_natCast, inv_zpow, ← zpow_neg,
        ← zpow_neg, ← zpow_add₀ ht₀_ne, he2]
      congr 2; omega
    have h5' : t₀⁻¹ ^ N * t₀ ^ N = 1 := by rw [← mul_pow, inv_mul_cancel₀ ht₀_ne, one_pow]
    simp only [mul_sub, mul_left_comm (Polynomial.C (t₀⁻¹ ^ N)), ← mul_assoc, ← Polynomial.C_mul]
    rw [show t₀ ^ (N + m) * t₀⁻¹ ^ N = u₀ by rw [mul_comm]; exact h1',
      show t₀ ^ (N - m) * t₀⁻¹ ^ N = u₀⁻¹ by rw [mul_comm]; exact h2',
      show (s : K) * β * t₀ ^ e1 * t₀⁻¹ ^ N = (s : K) * v₀_val by
        calc (s : K) * β * t₀ ^ e1 * t₀⁻¹ ^ N = (s : K) * (t₀⁻¹ ^ N * (β * t₀ ^ e1)) := by ring
          _ = (s : K) * v₀_val := by rw [h3'],
      show (s : K) * β⁻¹ * t₀ ^ e2 * t₀⁻¹ ^ N = (s : K) * v₀_val⁻¹ by
        calc (s : K) * β⁻¹ * t₀ ^ e2 * t₀⁻¹ ^ N = (s : K) * (t₀⁻¹ ^ N * (β⁻¹ * t₀ ^ e2)) := by ring
          _ = (s : K) * v₀_val⁻¹ := by rw [h4'],
      show 5 * (C : K) * t₀ ^ N * t₀⁻¹ ^ N = 5 * (C : K) by
        calc 5 * (C : K) * t₀ ^ N * t₀⁻¹ ^ N = 5 * (C : K) * (t₀⁻¹ ^ N * t₀ ^ N) := by ring
          _ = 5 * (C : K) := by rw [h5', mul_one]]
  rw [← hlhs_eq, ← hrhs_eq]
  exact hscaled

/-- Given a bad curve `i : Y ↪ geom (k3Pi C s)` and a point `y₀ : Y` with `i y₀ = W_k.ι (k3OpenIso_k.hom w')`
where `w'` corresponds to a `kAlg`-rational point `ev_w : K3Ring kAlg C s →ₐ[kAlg] kAlg`,
extracts a Laurent polynomial parametrization centered at `(ev_w kCoord, ev_w uCoord, ev_w vCoord)`
(or its involution `(ev_w kCoord, -s * ev_w vCoord, -s * ev_w uCoord)`). -/
private lemma exists_laurent_of_bad_curve {C : ℕ} (hC : 1 ≤ C) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {Y : Scheme.{0}} [IsIntegral Y] [Nontrivial Y]
    (i : Y ⟶ Geometry.geom (k3Pi C s)) [IsClosedImmersion i]
    (hiD : i ⁻¹' (geomProj (k3Pi C s) ⁻¹' k3D C s) ≠ Set.univ)
    (hnb_Y : ¬ LogGeneral (i ≫ geomπ (k3Pi C s)) (i ⁻¹' (geomProj (k3Pi C s) ⁻¹' k3D C s)))
    {y₀ : Y} {w' : Sp (K3Ring kAlg C s)}
    (hy₀_eq : i y₀ = (k3Wk C s).ι ((k3OpenIso_k C s).hom w'))
    (ev_w : K3Ring kAlg C s →ₐ[kAlg] kAlg)
    (hw'_ker : w'.asIdeal = RingHom.ker ev_w.toRingHom) :
    ∃ (u₀ v₀ : kAlg) (a : ℕ) (b : ℤ) (r : ℕ) (Q : kAlg[X]),
      ((u₀ = ev_w uCoord ∧ v₀ = ev_w vCoord) ∨
       (u₀ = -(s : kAlg) * ev_w vCoord ∧ v₀ = -(s : kAlg) * ev_w uCoord)) ∧
      1 ≤ a ∧
      let N := max a b.natAbs
      let P : kAlg[X] :=
        Polynomial.C u₀ * Polynomial.X ^ (N + a) - Polynomial.C u₀⁻¹ * Polynomial.X ^ (N - a) -
        Polynomial.C (s : kAlg) *
          (Polynomial.C v₀ * Polynomial.X ^ ((N : ℤ) + b).toNat -
           Polynomial.C v₀⁻¹ * Polynomial.X ^ ((N : ℤ) - b).toNat) -
        Polynomial.C (5 * (C : kAlg)) * Polynomial.X ^ N
      5 * Q ^ 2 * Polynomial.X ^ N = Polynomial.X ^ (2 * r) * P := by
  let X_k := Geometry.geom (k3Pi C s)
  let π_k := geomπ (k3Pi C s)
  let D_k : Set X_k := geomProj (k3Pi C s) ⁻¹' k3D C s
  have : IsIntegral X_k :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback _ _)
  have : IsProjective π_k := inferInstance
  have : IsProjective (i ≫ π_k) := IsProjective.comp_isClosedImmersion i π_k
  have : IsProper (i ≫ π_k) := IsProjective.isProper (i ≫ π_k)
  have hDk_closed : IsClosed D_k := (k3D_isClosed C s).preimage (geomProj (k3Pi C s)).continuous
  have hdimY : topologicalKrullDim Y = 1 := dim_eq_one_of_bad_subvariety hC hs i hnb_Y
  -- Take a log resolution `f : V ⟶ Y`
  obtain ⟨V, f, hf⟩ := exists_resolves (i ≫ π_k) (hDk_closed.preimage i.continuous) hiD
  let : IsIntegral V := hf.integral
  let πV : V ⟶ Sp kAlg := f ≫ i ≫ π_k
  let B : Set V := f ⁻¹' (i ⁻¹' D_k)
  have : IsProjective πV := hf.projective
  have : IsProper πV := IsProjective.isProper πV
  have hSNC : SNC πV B := hf.snc
  have : Smooth πV := hSNC.smooth
  have hB_closed : IsClosed B := (hDk_closed.preimage i.continuous).preimage f.continuous
  have : IsDominant f := hf.birat.isDominant
  have hB_ne : B ≠ Set.univ := by
    have hne : (i ⁻¹' D_k)ᶜ.Nonempty := Set.nonempty_compl.mpr hiD
    obtain ⟨v, hv⟩ := f.denseRange.exists_mem_open (hDk_closed.preimage i.continuous).isOpen_compl hne
    intro htop
    have : v ∈ B := htop.symm ▸ trivial
    exact hv this
  have hnb_V : ¬ Big (logCanonical πV B) := fun hbig => hnb_Y ⟨V, f, hf, hbig⟩
  -- `topologicalKrullDim V = 1` (since `f` is birational onto `Y`)
  have hdimV : topologicalKrullDim V = 1 := by
    have hbij : Function.Bijective f.mapFn := hf.birat.bijective_mapFn
    have hhtV : Order.height (genericPoint V) = πV.spFn.trdegENat := by
      let r : V.Fn →+* V.residueField (genericPoint V) := IsLocalRing.residue (V.Os (genericPoint V))
      have eq : V.ptRes (genericPoint V) = V.ptFn.map r := rfl
      rw [πV.height_eq_trdeg, eq, Scheme.pt.pt_map, πV.pt_ptFn_sp, Sp.pt_map, Sp.toRingHom_pt,
        RingHom.trdegENat_comp_field,
        RingHom.trdegENat_of_surjective (f := r) (IsLocalRing.residue_surjective (R := V.Os (genericPoint V))),
        add_zero]
    have hhtY : Order.height (genericPoint Y) = (i ≫ π_k).spFn.trdegENat := by
      let r : Y.Fn →+* Y.residueField (genericPoint Y) := IsLocalRing.residue (Y.Os (genericPoint Y))
      have eq : Y.ptRes (genericPoint Y) = Y.ptFn.map r := rfl
      rw [(i ≫ π_k).height_eq_trdeg, eq, Scheme.pt.pt_map, (i ≫ π_k).pt_ptFn_sp, Sp.pt_map,
        Sp.toRingHom_pt, RingHom.trdegENat_comp_field,
        RingHom.trdegENat_of_surjective (f := r) (IsLocalRing.residue_surjective (R := Y.Os (genericPoint Y))),
        add_zero]
    have htr_eq : πV.spFn.trdegENat = (i ≫ π_k).spFn.trdegENat := by
      have hcomp : πV.spFn = f.mapFn.comp (i ≫ π_k).spFn := by
        ext c; exact f.spFn_comp (i ≫ π_k) c
      rw [hcomp, RingHom.trdegENat_comp_field, RingHom.trdegENat_of_surjective hbij.2, add_zero]
    rw [Scheme.dim_eq_height (x := genericPoint V) (fun y => (genericPoint_spec V).specializes trivial),
      hhtV, htr_eq, ← hhtY,
      ← Scheme.dim_eq_height (x := genericPoint Y) (fun y => (genericPoint_spec Y).specializes trivial),
      hdimY]
  have h1 : SmoothN πV 1 := smoothN_one_of_dim_one πV hdimV
  -- Lift `y₀` along proper dominant `f : V ⟶ Y` to `v₀ ∉ B` with `v₀ ≠ genericPoint V`
  have hf_proper : IsProper f := IsProper.of_comp f (i ≫ π_k)
  have hf_surj : Function.Surjective f := by
    have hcl : IsClosed (Set.range f) := by
      rw [← Set.image_univ]; exact f.isClosedMap _ isClosed_univ
    have htop : Set.range f = Set.univ := by
      rw [← hcl.closure_eq, f.denseRange.closure_range]
    intro y; exact show y ∈ Set.range f by rw [htop]; trivial
  obtain ⟨v₀, hv₀_f⟩ := hf_surj y₀
  have hv₀_not_B : v₀ ∉ B := by
    intro hmem
    have hiy0 : i y₀ ∈ D_k := by rwa [← hv₀_f]
    rw [hy₀_eq] at hiy0
    exact ((k3OpenIso_k C s).hom w').2 hiy0
  have hv₀_ne_gen : v₀ ≠ genericPoint V := by
    intro heq
    have hy0_gen : y₀ = genericPoint Y := by
      rw [← hv₀_f, heq]; exact f.genericPoint_map
    have hht1 : Order.height (i y₀) = 1 := by
      rw [hy0_gen, i.height_of_isClosedImmersion]
      have h := Scheme.dim_eq_height (x := genericPoint Y) (fun y => (genericPoint_spec Y).specializes trivial)
      rw [hdimY] at h; exact_mod_cast h.symm
    have hht0 : Order.height (i y₀) = 0 := by
      rw [hy₀_eq]
      let j : Sp (K3Ring kAlg C s) ⟶ X_k := (k3OpenIso_k C s).hom ≫ (k3Wk C s).ι
      change Order.height (j w') = 0
      rw [π_k.height_eq_of_isOpenImmersion j w']
      have h1' := Sp.height_eq_ringKrullDim w'
      rw [hw'_ker] at h1'
      have hev_surj : Function.Surjective ev_w.toRingHom := fun c => ⟨algebraMap kAlg _ c, ev_w.commutes c⟩
      let qIso : (K3Ring kAlg C s ⧸ RingHom.ker ev_w.toRingHom) ≃+* kAlg :=
        RingHom.quotientKerEquivOfSurjective hev_surj
      have h2' : ringKrullDim (K3Ring kAlg C s ⧸ RingHom.ker ev_w.toRingHom) = ringKrullDim kAlg :=
        ringKrullDim_eq_of_ringEquiv qIso
      rw [h2', ringKrullDim_eq_zero_of_isField (Field.toIsField kAlg)] at h1'
      exact_mod_cast h1'
    rw [hht0] at hht1; exact zero_ne_one hht1
  -- Pull back `K3Ring kAlg C s` on `U_V := Bᶜ` to `ρ : K3Ring kAlg C s →+* V.Fn`
  let U_V : V.Opens := ⟨Bᶜ, hB_closed.isOpen_compl⟩
  let v0U : (U_V : Scheme) := ⟨v₀, hv₀_not_B⟩
  have hUV_ne : Nonempty (U_V : Scheme) := ⟨v0U⟩
  have : IsIntegral (U_V : Scheme) := isIntegral_of_isOpenImmersion U_V.ι
  have : IsDominant U_V.ι := ⟨by rw [DenseRange, U_V.range_ι]; exact U_V.isOpen.dense ⟨v₀, hv₀_not_B⟩⟩
  have hrange_UV : Set.range (U_V.ι ≫ f ≫ i) ⊆ Set.range (k3Wk C s).ι := by
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hv
  let ψ : (U_V : Scheme) ⟶ Sp (K3Ring kAlg C s) :=
    IsOpenImmersion.lift (k3Wk C s).ι (U_V.ι ≫ f ≫ i) hrange_UV ≫ (k3OpenIso_k C s).inv
  have hψ_comp_X : ψ ≫ (k3OpenIso_k C s).hom ≫ (k3Wk C s).ι = U_V.ι ≫ f ≫ i := by
    dsimp only [ψ]
    rw [Category.assoc, Iso.inv_hom_id_assoc, IsOpenImmersion.lift_fac]
  have hψ_comp_k : ψ ≫ Sp.map (algebraMap kAlg (K3Ring kAlg C s)) = U_V.ι ≫ πV := by
    rw [← k3OpenIso_k_hom_comp_π, ← Category.assoc, ← Category.assoc, Category.assoc ψ, hψ_comp_X]
    dsimp only [πV]; rw [Category.assoc, Category.assoc]
  have hψ_v0 : ψ v0U = w' := by
    have h1' : (k3Wk C s).ι ((k3OpenIso_k C s).hom (ψ v0U)) =
        (k3Wk C s).ι ((k3OpenIso_k C s).hom w') := by
      change (ψ ≫ (k3OpenIso_k C s).hom ≫ (k3Wk C s).ι) v0U = _
      rw [hψ_comp_X]
      change i (f v₀) = _
      rw [hv₀_f, hy₀_eq]
    have h2' := (k3Wk C s).ι.isOpenEmbedding.injective h1'
    exact (Scheme.Hom.homeomorph (k3OpenIso_k C s).hom).injective h2'
  let eUV_Fn : V.Fn ≃+* (U_V : Scheme).Fn :=
    RingEquiv.ofBijective U_V.ι.mapFn (Birat.of_isOpenImmersion U_V.ι).bijective_mapFn
  let ρ : K3Ring kAlg C s →+* V.Fn := eUV_Fn.symm.toRingHom.comp ψ.spFn
  have hρ_const : ∀ c : kAlg, ρ (algebraMap kAlg (K3Ring kAlg C s) c) = πV.spFn c := by
    intro c
    apply eUV_Fn.injective
    change eUV_Fn (eUV_Fn.symm (ψ.spFn (algebraMap kAlg (K3Ring kAlg C s) c))) = U_V.ι.mapFn (πV.spFn c)
    rw [eUV_Fn.apply_symm_apply, ← ψ.spFn_comp_map, hψ_comp_k, U_V.ι.spFn_comp]
  have hρ_reg : ∀ (x : V) (hx : x ∉ B) (r : K3Ring kAlg C s), ρ r ∈ V.fnLocal x := by
    intro x hx r
    let xU : (U_V : Scheme) := ⟨x, hx⟩
    have hmem : ψ.spFn r ∈ (U_V : Scheme).fnLocal xU := ψ.spFn_mem xU r
    obtain ⟨b, hb⟩ := hmem
    have : IsIso (U_V.ι.stalkMap xU) :=
      (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion U_V.ι)).2 xU
    have hbij : Function.Bijective (U_V.ι.mapOs xU) :=
      ConcreteCategory.bijective_of_isIso (U_V.ι.stalkMap xU)
    obtain ⟨a, ha⟩ := hbij.2 b
    refine ⟨a, ?_⟩
    apply eUV_Fn.injective
    change U_V.ι.mapFn (V.toFn (U_V.ι xU) a) = eUV_Fn (eUV_Fn.symm (ψ.spFn r))
    rw [eUV_Fn.apply_symm_apply, U_V.ι.mapFn_toFn, ha, hb]
  -- Local ring hom `θ : K3Ring kAlg C s →+* V.Os v₀` compatible with `ρ` and `ev_w`!
  have : IsIso (U_V.ι.stalkMap v0U) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion U_V.ι)).2 v0U
  have hbij_v0 : Function.Bijective (U_V.ι.mapOs v0U) :=
    ConcreteCategory.bijective_of_isIso (U_V.ι.stalkMap v0U)
  let eOs_v0 : V.Os (U_V.ι v0U) ≃+* (U_V : Scheme).Os v0U :=
    RingEquiv.ofBijective (U_V.ι.mapOs v0U) hbij_v0
  let θ : K3Ring kAlg C s →+* V.Os v₀ := eOs_v0.symm.toRingHom.comp (ψ.spOs v0U)
  have hθ_toFn : ∀ r : K3Ring kAlg C s, V.toFn v₀ (θ r) = ρ r := by
    intro r
    apply eUV_Fn.injective
    change U_V.ι.mapFn (V.toFn (U_V.ι v0U) (eOs_v0.symm (ψ.spOs v0U r))) =
      eUV_Fn (eUV_Fn.symm (ψ.spFn r))
    rw [eUV_Fn.apply_symm_apply, U_V.ι.mapFn_toFn]
    change (U_V : Scheme).toFn v0U (eOs_v0 (eOs_v0.symm (ψ.spOs v0U r))) = _
    rw [eOs_v0.apply_symm_apply, ψ.toFn_spOs]
  have hθ_const : ∀ c : kAlg, θ (algebraMap kAlg (K3Ring kAlg C s) c) = πV.spOs v₀ c := by
    intro c
    apply V.toFn_injective v₀
    rw [hθ_toFn, hρ_const, πV.toFn_spOs]
  have hθ_ev : ∀ r : K3Ring kAlg C s,
      θ r - πV.spOs v₀ (ev_w r) ∈ IsLocalRing.maximalIdeal (V.Os v₀) := by
    intro r
    have hr_ker : r - algebraMap kAlg (K3Ring kAlg C s) (ev_w r) ∈ w'.asIdeal := by
      rw [hw'_ker, RingHom.mem_ker, map_sub]
      change ev_w r - ev_w (algebraMap kAlg (K3Ring kAlg C s) (ev_w r)) = 0
      rw [ev_w.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    rw [← hθ_const, ← map_sub]
    set d := r - algebraMap kAlg (K3Ring kAlg C s) (ev_w r)
    have hpt_v0 : ψ.pt ((U_V : Scheme).ptOs v0U) = Sp.pt (ψ.spOs v0U) :=
      ψ.pt_ptOs_sp v0U
    have hsupp_v0 : (Sp.pt (ψ.spOs v0U)).support = w' := by
      rw [← hpt_v0, Scheme.pt.support_pt, Scheme.pt.support_ptOs, hψ_v0]
    have hideal_v0 : w'.asIdeal =
        (IsLocalRing.maximalIdeal ((U_V : Scheme).Os v0U)).comap (ψ.spOs v0U) := by
      rw [← hsupp_v0, Sp.support_asIdeal, Sp.toRingHom_pt]
    have hd_m : ψ.spOs v0U d ∈ IsLocalRing.maximalIdeal ((U_V : Scheme).Os v0U) := by
      rwa [hideal_v0, Ideal.mem_comap] at hr_ker
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    exact ((IsLocalRing.mem_maximalIdeal _).mp hd_m) (by
      have hu' := hu.map eOs_v0
      change IsUnit (eOs_v0 (eOs_v0.symm (ψ.spOs v0U d))) at hu'
      rwa [eOs_v0.apply_symm_apply] at hu')
  -- Coordinates `kF, uF, vF ∈ V.Fn`
  let kF : V.Fn := ρ kCoord
  let uF : V.Fn := ρ uCoord
  let vF : V.Fn := ρ vCoord
  have hu_inv : uF⁻¹ = ρ uInvCoord :=
    inv_eq_of_mul_eq_one_right (by rw [← map_mul, uCoord_mul_uInvCoord, map_one])
  have hv_inv : vF⁻¹ = ρ vInvCoord :=
    inv_eq_of_mul_eq_one_right (by rw [← map_mul, vCoord_mul_vInvCoord, map_one])
  have hrel_V : 5 * kF ^ 2 - uF + uF⁻¹ + (s : V.Fn) * (vF - vF⁻¹) + 5 * (C : V.Fn) = 0 := by
    rw [hu_inv, hv_inv]
    have h := congrArg ρ (k3Ring_eq (B := kAlg) (C := C) (s := s))
    simpa only [map_zero, map_add, map_sub, map_mul, map_pow, map_ofNat, map_intCast, map_natCast] using h
  -- Not BOTH `uF` and `vF` can be constants in `kAlg`!
  have hnot_both_const : (∃ c : kAlg, uF = πV.spFn c) → (∃ c : kAlg, vF = πV.spFn c) → False := by
    rintro ⟨cu, hcu⟩ ⟨cv, hcv⟩
    let : Algebra kAlg V.Fn := πV.spFn.toAlgebra
    have hcu_ne : cu ≠ 0 := by
      rintro rfl; rw [map_zero] at hcu
      have h1' : uF * ρ uInvCoord = 1 := by rw [← map_mul, uCoord_mul_uInvCoord, map_one]
      rw [hcu, zero_mul] at h1'; exact zero_ne_one h1'
    have hcv_ne : cv ≠ 0 := by
      rintro rfl; rw [map_zero] at hcv
      have h1' : vF * ρ vInvCoord = 1 := by rw [← map_mul, vCoord_mul_vInvCoord, map_one]
      rw [hcv, zero_mul] at h1'; exact zero_ne_one h1'
    -- `kF` is algebraic over `kAlg`, hence constant `ck`
    have hk_alg : IsAlgebraic kAlg kF := by
      set rhs : kAlg := cu - cu⁻¹ - (s : kAlg) * (cv - cv⁻¹) - 5 * (C : kAlg)
      have hk_sq : 5 * kF ^ 2 = πV.spFn rhs := by
        rw [hcu, hcv, ← map_inv₀ πV.spFn, ← map_inv₀ πV.spFn] at hrel_V
        have hcast : πV.spFn rhs = πV.spFn cu - πV.spFn cu⁻¹ -
            (s : V.Fn) * (πV.spFn cv - πV.spFn cv⁻¹) - 5 * (C : V.Fn) := by
          simp only [rhs, map_sub, map_mul, map_ofNat, map_intCast, map_natCast]
        rw [hcast]; linear_combination hrel_V
      refine ⟨Polynomial.C (5 : kAlg) * Polynomial.X ^ 2 - Polynomial.C rhs, ?_, ?_⟩
      · intro h0
        have hc := congrArg (fun p : kAlg[X] => p.coeff 2) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_C, Polynomial.coeff_zero, ↓reduceIte, mul_one,
          show (2 : ℕ) ≠ 0 by omega, sub_zero] at hc
        exact (by norm_num : (5 : kAlg) ≠ 0) hc
      · simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        change (algebraMap kAlg V.Fn 5) * kF ^ 2 - πV.spFn rhs = 0
        rw [map_ofNat, hk_sq, sub_self]
    obtain ⟨ck, hck⟩ := exists_eq_algebraMap_of_isAlgebraic hk_alg
    -- Build `ev_c : K3Ring kAlg C s →ₐ[kAlg] kAlg` so `ρ = πV.spFn ∘ ev_c`
    have heq_c : 5 * ck ^ 2 - cu + cu⁻¹ + (s : kAlg) * (cv - cv⁻¹) + 5 * (C : kAlg) = 0 := by
      apply πV.spFn.injective
      simp only [map_zero, map_add, map_sub, map_mul, map_pow, map_inv₀, map_ofNat, map_intCast,
        map_natCast]
      change 5 * (algebraMap kAlg V.Fn ck) ^ 2 - πV.spFn cu + (πV.spFn cu)⁻¹ +
        (s : V.Fn) * (πV.spFn cv - (πV.spFn cv)⁻¹) + 5 * (C : V.Fn) = 0
      rw [hck, ← hcu, ← hcv]; exact hrel_V
    let ev_c : K3Ring kAlg C s →ₐ[kAlg] kAlg :=
      k3Eval ck cu cu⁻¹ cv cv⁻¹ (mul_inv_cancel₀ hcu_ne) (mul_inv_cancel₀ hcv_ne) heq_c
    have hρ_fac : ρ = πV.spFn.comp ev_c.toRingHom := by
      let ρAlg : K3Ring kAlg C s →ₐ[kAlg] V.Fn := ⟨ρ, hρ_const⟩
      let rhsAlg : K3Ring kAlg C s →ₐ[kAlg] V.Fn :=
        { toRingHom := πV.spFn.comp ev_c.toRingHom
          commutes' := fun c => by
            change πV.spFn (ev_c (algebraMap kAlg (K3Ring kAlg C s) c)) = πV.spFn c
            rw [ev_c.commutes, Algebra.algebraMap_self, RingHom.id_apply] }
      have hAlg : ρAlg = rhsAlg := by
        apply k3AlgHom_ext
        · change kF = πV.spFn (ev_c kCoord); rw [k3Eval_k]; exact hck.symm
        · change uF = πV.spFn (ev_c uCoord); rw [k3Eval_u]; exact hcu
        · change ρ uInvCoord = πV.spFn (ev_c uInvCoord); rw [k3Eval_uInv, ← hu_inv, hcu, map_inv₀]
        · change vF = πV.spFn (ev_c vCoord); rw [k3Eval_v]; exact hcv
        · change ρ vInvCoord = πV.spFn (ev_c vInvCoord); rw [k3Eval_vInv, ← hv_inv, hcv, map_inv₀]
      exact congrArg AlgHom.toRingHom hAlg
    -- Hence `ψ` maps `genericPoint U_V` to the closed point `ker ev_c` of `Sp (K3Ring kAlg C s)`!
    have hψ_gen_ker : (ψ (genericPoint (U_V : Scheme))).asIdeal = RingHom.ker ev_c.toRingHom := by
      have hψ_pt : ψ.pt (U_V : Scheme).ptFn = Sp.pt ψ.spFn := ψ.pt_ptFn_sp
      have hsupp : (Sp.pt ψ.spFn).support = ψ (genericPoint (U_V : Scheme)) := by
        rw [← hψ_pt, Scheme.pt.support_pt, Scheme.support_ptFn]
      rw [← hsupp, Sp.support_asIdeal_field, Sp.toRingHom_pt]
      ext r
      simp only [RingHom.mem_ker]
      have h1' : ψ.spFn r = eUV_Fn (ρ r) := by
        change ψ.spFn r = eUV_Fn (eUV_Fn.symm (ψ.spFn r)); rw [eUV_Fn.apply_symm_apply]
      rw [h1', hρ_fac, RingHom.comp_apply]
      constructor
      · intro h0
        exact πV.spFn.injective (eUV_Fn.injective (h0.trans (map_zero eUV_Fn).symm) |>.trans (map_zero _).symm)
      · intro h0; rw [h0, map_zero, map_zero]
    -- Contradiction: `Order.height ((U_V.ι ≫ f ≫ i) (genericPoint U_V))` is both `1` and `0`!
    have hgen_img : (U_V.ι ≫ f ≫ i) (genericPoint (U_V : Scheme)) = i (genericPoint Y) := by
      change i (f (U_V.ι (genericPoint (U_V : Scheme)))) = _
      rw [U_V.ι.genericPoint_map, f.genericPoint_map]
    have hht1 : Order.height ((U_V.ι ≫ f ≫ i) (genericPoint (U_V : Scheme))) = 1 := by
      rw [hgen_img, i.height_of_isClosedImmersion]
      have h := Scheme.dim_eq_height (x := genericPoint Y) (fun y => (genericPoint_spec Y).specializes trivial)
      rw [hdimY] at h; exact_mod_cast h.symm
    have hht0 : Order.height ((U_V.ι ≫ f ≫ i) (genericPoint (U_V : Scheme))) = 0 := by
      rw [← hψ_comp_X]
      let j : Sp (K3Ring kAlg C s) ⟶ X_k := (k3OpenIso_k C s).hom ≫ (k3Wk C s).ι
      change Order.height (j (ψ (genericPoint (U_V : Scheme)))) = 0
      rw [π_k.height_eq_of_isOpenImmersion j _]
      have h1' := Sp.height_eq_ringKrullDim (ψ (genericPoint (U_V : Scheme)))
      rw [hψ_gen_ker] at h1'
      have hev_surj : Function.Surjective ev_c.toRingHom := fun c => ⟨algebraMap kAlg _ c, ev_c.commutes c⟩
      let qIso : (K3Ring kAlg C s ⧸ RingHom.ker ev_c.toRingHom) ≃+* kAlg :=
        RingHom.quotientKerEquivOfSurjective hev_surj
      have h2' : ringKrullDim (K3Ring kAlg C s ⧸ RingHom.ker ev_c.toRingHom) = ringKrullDim kAlg :=
        ringKrullDim_eq_of_ringEquiv qIso
      rw [h2', ringKrullDim_eq_zero_of_isField (Field.toIsField kAlg)] at h1'
      exact_mod_cast h1'
    rw [hht0] at hht1; exact zero_ne_one hht1
  -- Common extraction step for ANY pair `(uG, vG)` satisfying the same K3 equation with `uG` nonconstant!
  have hextract : ∀ (uG vG : V.Fn) (uA vA : V.Os v₀) (u₀ v₀_val : kAlg),
      (∀ c : kAlg, uG ≠ πV.spFn c) →
      (∀ x : V, x ∉ B → uG ∈ V.fnLocal x) →
      (∀ x : V, x ∉ B → uG⁻¹ ∈ V.fnLocal x) →
      (∀ x : V, x ∉ B → vG ∈ V.fnLocal x) →
      (∀ x : V, x ∉ B → vG⁻¹ ∈ V.fnLocal x) →
      V.toFn v₀ uA = uG → uA - πV.spOs v₀ u₀ ∈ IsLocalRing.maximalIdeal (V.Os v₀) →
      V.toFn v₀ vA = vG → vA - πV.spOs v₀ v₀_val ∈ IsLocalRing.maximalIdeal (V.Os v₀) →
      u₀ ≠ 0 → v₀_val ≠ 0 →
      5 * kF ^ 2 - uG + uG⁻¹ + (s : V.Fn) * (vG - vG⁻¹) + 5 * (C : V.Fn) = 0 →
      ∃ (a : ℕ) (b : ℤ) (r : ℕ) (Q : kAlg[X]), 1 ≤ a ∧
        let N := max a b.natAbs
        let P : kAlg[X] :=
          Polynomial.C u₀ * Polynomial.X ^ (N + a) - Polynomial.C u₀⁻¹ * Polynomial.X ^ (N - a) -
          Polynomial.C (s : kAlg) *
            (Polynomial.C v₀_val * Polynomial.X ^ ((N : ℤ) + b).toNat -
             Polynomial.C v₀_val⁻¹ * Polynomial.X ^ ((N : ℤ) - b).toNat) -
          Polynomial.C (5 * (C : kAlg)) * Polynomial.X ^ N
        5 * Q ^ 2 * Polynomial.X ^ N = Polynomial.X ^ (2 * r) * P := by
    intro uG vG uA vA u₀ v₀_val hu_nc hu_reg hu_inv' hv_reg hv_inv'
      huA huA_m hvA hvA_m hu₀_ne hv₀_ne hrel_G
    let : Algebra kAlg V.Fn := πV.spFn.toAlgebra
    obtain ⟨hB_ord, m, ι, hm, hιu⟩ :=
      exists_gm_cover_of_not_big πV hB_closed hB_ne hSNC hdimV hnb_V hu_nc hu_reg hu_inv'
    -- `ι kF = Q_raw / X ^ r`
    obtain ⟨Q_raw, r, hιk⟩ :=
      mem_laurent_of_reg_off_B πV hSNC hdimV hm ι hιu hB_ord (fun x hx => hρ_reg x hx kCoord)
    -- `ι vG = β * X ^ b` (since both `vG` and `vG⁻¹` are Laurent polynomials!)
    obtain ⟨Q₁, r₁, hιv⟩ := mem_laurent_of_reg_off_B πV hSNC hdimV hm ι hιu hB_ord hv_reg
    obtain ⟨Q₂, r₂, hιvinv⟩ := mem_laurent_of_reg_off_B πV hSNC hdimV hm ι hιu hB_ord hv_inv'
    have hQ1Q2 : Q₁ * Q₂ = Polynomial.X ^ (r₁ + r₂) := by
      apply IsFractionRing.injective kAlg[X] (RatFunc kAlg)
      rw [map_mul, map_pow]
      have hvG_ne : vG ≠ 0 := by
        intro h0
        have h1' : u₀ ≠ 0 := hu₀_ne
        have hv0 : vA = 0 := V.toFn_injective v₀ (hvA.trans (h0.trans (map_zero _).symm))
        rw [hv0, zero_sub, Ideal.neg_mem_iff] at hvA_m
        exact ((IsLocalRing.mem_maximalIdeal _).mp hvA_m)
          ((isUnit_iff_ne_zero.mpr hv₀_ne).map (πV.spOs v₀))
      have hprod1 : ι vG * ι vG⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hvG_ne, map_one]
      rw [hιv, hιvinv] at hprod1
      have hX1 : (RatFunc.X (K := kAlg)) ^ r₁ ≠ 0 := pow_ne_zero r₁ (RatFunc.X_ne_zero (K := kAlg))
      have hX2 : (RatFunc.X (K := kAlg)) ^ r₂ ≠ 0 := pow_ne_zero r₂ (RatFunc.X_ne_zero (K := kAlg))
      rw [div_mul_div_comm, ← pow_add, div_eq_one_iff_eq (pow_ne_zero _ (RatFunc.X_ne_zero (K := kAlg)))] at hprod1
      exact hprod1
    have hQ1_ne : Q₁ ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hQ1Q2
      exact pow_ne_zero _ Polynomial.X_ne_zero hQ1Q2.symm
    have hQ1_roots : ∀ c : kAlg, c ≠ 0 → Q₁.eval c ≠ 0 := by
      intro c hc h0
      have := congrArg (Polynomial.eval c) hQ1Q2
      rw [Polynomial.eval_mul, h0, zero_mul, Polynomial.eval_pow, Polynomial.eval_X] at this
      exact pow_ne_zero _ hc this.symm
    obtain ⟨β, d₁, hβ_ne, hQ1_eq⟩ := eq_C_mul_X_pow_of_roots_zero hQ1_ne hQ1_roots
    set b : ℤ := (d₁ : ℤ) - (r₁ : ℤ)
    -- Lift `v₀` to `t₀ ∈ kAlgˣ`
    obtain ⟨t₀, ht₀_ne, ht₀_eval⟩ :=
      exists_nonzero_eval_point πV h1 hdimV hv₀_ne_gen (hu_reg v₀ hv₀_not_B) (hu_inv' v₀ hv₀_not_B) hm ι hιu
    have hu₀_eq : u₀ = t₀ ^ m := by
      have h := ht₀_eval uG uA u₀ (Polynomial.X ^ m) 0 huA huA_m (by
        rw [hιu, pow_zero, div_one, map_pow]; rfl)
      simpa only [pow_zero, mul_one, Polynomial.eval_pow, Polynomial.eval_X] using h
    have hv₀_eq : v₀_val = β * t₀ ^ b := by
      have h := ht₀_eval vG vA v₀_val Q₁ r₁ hvA hvA_m hιv
      rw [hQ1_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at h
      have htr1 : t₀ ^ r₁ ≠ 0 := pow_ne_zero r₁ ht₀_ne
      apply mul_right_cancel₀ htr1
      rw [h, mul_assoc, ← zpow_natCast t₀ r₁, ← zpow_add₀ ht₀_ne]
      have : b + (r₁ : ℤ) = (d₁ : ℤ) := by dsimp only [b]; omega
      rw [this, zpow_natCast]
    -- Reparametrize `T = X / t₀` via the generic helper `rescale_laurent_poly`!
    have hι_rel := congrArg ι hrel_G
    simp only [map_zero, map_add, map_sub, map_mul, map_pow, map_inv₀, map_ofNat, map_intCast,
      map_natCast, hιu] at hι_rel
    rw [hιk] at hι_rel
    have hιv_zpow : ι vG = algebraMap kAlg (RatFunc kAlg) β * (RatFunc.X (K := kAlg)) ^ b := by
      rw [hιv, hQ1_eq, map_mul, map_pow]
      change algebraMap kAlg (RatFunc kAlg) β * (RatFunc.X (K := kAlg)) ^ d₁ / (RatFunc.X (K := kAlg)) ^ r₁ = _
      rw [mul_div_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (RatFunc.X_ne_zero (K := kAlg))]
    rw [hιv_zpow, mul_inv, ← zpow_neg] at hι_rel
    exact ⟨m, b, r, Polynomial.C (t₀⁻¹ ^ r) * Q_raw.comp (Polynomial.C t₀ * Polynomial.X), hm,
      rescale_laurent_poly C s m r b β t₀ u₀ v₀_val Q_raw ht₀_ne hu₀_eq hv₀_eq hι_rel⟩
  -- Check `ev_w uCoord ≠ 0` and `ev_w vCoord ≠ 0`
  have hevw_u_ne : ev_w uCoord ≠ 0 := by
    intro h0
    have h1' := congrArg ev_w (uCoord_mul_uInvCoord (B := kAlg) (C := C) (s := s))
    rw [map_mul, h0, zero_mul, map_one] at h1'; exact zero_ne_one h1'
  have hevw_v_ne : ev_w vCoord ≠ 0 := by
    intro h0
    have h1' := congrArg ev_w (vCoord_mul_vInvCoord (B := kAlg) (C := C) (s := s))
    rw [map_mul, h0, zero_mul, map_one] at h1'; exact zero_ne_one h1'
  -- Case split: `uF` nonconstant vs `uF` constant (swap `(u, v) ↦ (-s * v, -s * u)`)!
  by_cases hu_nc : ∀ c : kAlg, uF ≠ πV.spFn c
  · obtain ⟨a, b, r, Q, ha, heq⟩ :=
      hextract uF vF (θ uCoord) (θ vCoord) (ev_w uCoord) (ev_w vCoord)
        hu_nc
        (fun x hx => hρ_reg x hx uCoord) (fun x hx => hu_inv ▸ hρ_reg x hx uInvCoord)
        (fun x hx => hρ_reg x hx vCoord) (fun x hx => hv_inv ▸ hρ_reg x hx vInvCoord)
        (hθ_toFn uCoord) (hθ_ev uCoord) (hθ_toFn vCoord) (hθ_ev vCoord)
        hevw_u_ne hevw_v_ne hrel_V
    exact ⟨ev_w uCoord, ev_w vCoord, a, b, r, Q, Or.inl ⟨rfl, rfl⟩, ha, heq⟩
  · push Not at hu_nc
    have hv_nc : ∀ c : kAlg, vF ≠ πV.spFn c := fun c hc => hnot_both_const hu_nc ⟨c, hc⟩
    have hs2_k : (s : kAlg) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hs2_F : (s : V.Fn) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hs_inv_F : (-(s : V.Fn))⁻¹ = -(s : V.Fn) :=
      inv_eq_of_mul_eq_one_right (by linear_combination hs2_F)
    let uG : V.Fn := -(s : V.Fn) * vF
    let vG : V.Fn := -(s : V.Fn) * uF
    have huG_nc : ∀ c : kAlg, uG ≠ πV.spFn c := by
      intro c hc
      apply hv_nc (-(s : kAlg) * c)
      have h1' := congrArg (-(s : V.Fn) * ·) hc
      dsimp only [uG] at h1'
      rw [← mul_assoc, show -(s : V.Fn) * -(s : V.Fn) = 1 by linear_combination hs2_F, one_mul] at h1'
      rw [h1', map_mul, map_neg, map_intCast]
    have huG_inv : uG⁻¹ = -(s : V.Fn) * vF⁻¹ := by
      dsimp only [uG]; rw [mul_inv, hs_inv_F, mul_comm]
    have hvG_inv : vG⁻¹ = -(s : V.Fn) * uF⁻¹ := by
      dsimp only [vG]; rw [mul_inv, hs_inv_F, mul_comm]
    have hrel_G : 5 * kF ^ 2 - uG + uG⁻¹ + (s : V.Fn) * (vG - vG⁻¹) + 5 * (C : V.Fn) = 0 := by
      rw [huG_inv, hvG_inv]
      dsimp only [uG, vG]
      linear_combination hrel_V + (uF⁻¹ - uF) * hs2_F
    have hns_ne : -(s : kAlg) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    obtain ⟨a, b, r, Q, ha, heq⟩ :=
      hextract uG vG (-(s : V.Os v₀) * θ vCoord) (-(s : V.Os v₀) * θ uCoord)
        (-(s : kAlg) * ev_w vCoord) (-(s : kAlg) * ev_w uCoord)
        huG_nc
        (fun x hx => mul_mem (neg_mem (intCast_mem _ s)) (hρ_reg x hx vCoord))
        (fun x hx => huG_inv ▸ mul_mem (neg_mem (intCast_mem _ s)) (hv_inv ▸ hρ_reg x hx vInvCoord))
        (fun x hx => mul_mem (neg_mem (intCast_mem _ s)) (hρ_reg x hx uCoord))
        (fun x hx => hvG_inv ▸ mul_mem (neg_mem (intCast_mem _ s)) (hu_inv ▸ hρ_reg x hx uInvCoord))
        (by rw [map_mul, map_neg, map_intCast, hθ_toFn])
        (by
          have hsub : -(s : V.Os v₀) * θ vCoord - πV.spOs v₀ (-(s : kAlg) * ev_w vCoord) =
              -(s : V.Os v₀) * (θ vCoord - πV.spOs v₀ (ev_w vCoord)) := by
            rw [map_mul, map_neg, map_intCast]; ring
          rw [hsub]; exact Ideal.mul_mem_left _ _ (hθ_ev vCoord))
        (by rw [map_mul, map_neg, map_intCast, hθ_toFn])
        (by
          have hsub : -(s : V.Os v₀) * θ uCoord - πV.spOs v₀ (-(s : kAlg) * ev_w uCoord) =
              -(s : V.Os v₀) * (θ uCoord - πV.spOs v₀ (ev_w uCoord)) := by
            rw [map_mul, map_neg, map_intCast]; ring
          rw [hsub]; exact Ideal.mul_mem_left _ _ (hθ_ev uCoord))
        (mul_ne_zero hns_ne hevw_v_ne) (mul_ne_zero hns_ne hevw_u_ne) hrel_G
    exact ⟨-(s : kAlg) * ev_w vCoord, -(s : kAlg) * ev_w uCoord, a, b, r, Q, Or.inr ⟨rfl, rfl⟩, ha, heq⟩

end LaurentExtraction

/-- Generic algebraic extension lift into `ℂ` (factored over a clean field type variable `F`
so `Module.IsTorsionFree F ℂ` synthesizes immediately). -/
private noncomputable def algLiftToComplex (F : Type) [Field F]
    [Algebra F kAlg] [Algebra.IsAlgebraic F kAlg] (σ : F →+* ℂ) :
    letI := σ.toAlgebra
    kAlg →ₐ[F] ℂ :=
  letI := σ.toAlgebra
  IsAlgClosed.lift

/-- Generic helper pushing the polynomial identity along `ι_C : K →+* ℂ` and invoking
`K3Laurent.no_laurent_parametrization` (factored out over a clean field type variable `K`
so polynomial `simp` never touches scheme instances). -/
private lemma finish_no_laurent {C : ℕ} (hC : 1 ≤ C) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {K : Type} [Field K] (ι_C : K →+* ℂ)
    {u₀_k v₀_k : K} {k₀ u₀ v₀ : ℝ} {a : ℕ} {b : ℤ} {r : ℕ} {Q_k : K[X]}
    (ha : 1 ≤ a)
    (hpoly_k :
      let N := max a b.natAbs
      let P : K[X] :=
        Polynomial.C u₀_k * Polynomial.X ^ (N + a) - Polynomial.C u₀_k⁻¹ * Polynomial.X ^ (N - a) -
        Polynomial.C (s : K) *
          (Polynomial.C v₀_k * Polynomial.X ^ ((N : ℤ) + b).toNat -
           Polynomial.C v₀_k⁻¹ * Polynomial.X ^ ((N : ℤ) - b).toNat) -
        Polynomial.C (5 * (C : K)) * Polynomial.X ^ N
      5 * Q_k ^ 2 * Polynomial.X ^ N = Polynomial.X ^ (2 * r) * P)
    (hu_map : ι_C u₀_k = (u₀ : ℂ)) (hv_map : ι_C v₀_k = (v₀ : ℂ))
    (hu₀_ne : u₀ ≠ 0) (hv₀_ne : v₀ ≠ 0)
    (hpt : 5 * k₀ ^ 2 - u₀ + u₀⁻¹ + (s : ℝ) * (v₀ - v₀⁻¹) + 5 * (C : ℝ) = 0)
    (huv_d : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
      4 * (u₀ / v₀ + v₀ / u₀) ≠ (ε : ℝ) * (25 * (C : ℝ) ^ 2 + 8))
    (huv_m : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
      4 * (u₀ * v₀ + (u₀ * v₀)⁻¹) ≠ (ε : ℝ) * (25 * (C : ℝ) ^ 2 + 8)) :
    False := by
  dsimp only at hpoly_k
  have hmap_poly := congrArg (Polynomial.map ι_C) hpoly_k
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat, Polynomial.map_X,
    Polynomial.map_sub, Polynomial.map_C] at hmap_poly
  rw [map_inv₀ ι_C, map_inv₀ ι_C, map_intCast ι_C, map_mul ι_C, map_ofNat ι_C,
    map_natCast ι_C, hu_map, hv_map] at hmap_poly
  refine K3Laurent.no_laurent_parametrization hC hs hu₀_ne hv₀_ne hpt huv_d huv_m ha b r
    (Q_k.map ι_C) ?_
  dsimp only
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Complex.coe_algebraMap, Complex.ofReal_inv, Complex.ofReal_intCast,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  exact hmap_poly

/-! ## Section 4 · Main Curve Exclusion Theorem (`point_not_mem_exceptional`) -/

section MainExclusion

open TwoBand.A245046.K3

/-- **Main Theorem of Module 3c:** For every `C ≥ 1` and `s ∈ {1, -1}`, no point of
`S°_{C, s}(K')` (where `K'` is an algebraic extension of `ℚ` with a real embedding
`σ : K' →+* ℝ` landing in `ℚ + ℚ√5`) maps into the geometric exceptional locus
`Geometry.exceptional (k3Pi C s) (k3D C s)`. -/
theorem point_not_mem_exceptional {C : ℕ} (hC : 1 ≤ C) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {K' : Type} [Field K'] [Algebra ℚ K'] [Algebra.IsAlgebraic ℚ K']
    (σ : K' →+* ℝ)
    (hσ : ∀ a : K', ∃ p q : ℚ, σ a = (p : ℝ) + (q : ℝ) * Real.sqrt 5)
    (x : Sp K' ⟶ k3Aff C s) (hx : x ≫ k3AffPi C s = Sp.map (algebraMap ℚ K')) :
    Set.range (x ≫ k3Open C s) ⊆ (Geometry.exceptional (k3Pi C s) (k3D C s))ᶜ := by
  rintro _ ⟨z, rfl⟩ hex
  -- Step 1: Unpack `hex : (x ≫ k3Open C s) z ∈ Geometry.exceptional (k3Pi C s) (k3D C s)`
  obtain ⟨w, hw_bad, hw_proj⟩ := hex
  have hw_not_D : w ∉ geomProj (k3Pi C s) ⁻¹' k3D C s := by
    intro hmem
    change geomProj (k3Pi C s) w ∈ k3D C s at hmem
    rw [hw_proj] at hmem
    exact hmem ⟨x z, rfl⟩
  rcases hw_bad with hD | ⟨Y, hY_int, hY_nt, i, hi_cl, hiD, hnb_Y, y₀, hy₀⟩
  · exact hw_not_D hD
  -- Step 2: Identify `w` as a point `w' : Sp (K3Ring kAlg C s)` lying over `x z : Sp (K3Ring ℚ C s)`
  have hw_in_Wk : w ∈ (k3Wk C s : Set (Geometry.geom (k3Pi C s))) := hw_not_D
  let w' : Sp (K3Ring kAlg C s) := (k3OpenIso_k C s).inv ⟨w, hw_in_Wk⟩
  have hw_eq : w = (k3Wk C s).ι ((k3OpenIso_k C s).hom w') := by
    dsimp only [w']
    change w = ((k3OpenIso_k C s).inv ≫ (k3OpenIso_k C s).hom ≫ (k3Wk C s).ι) ⟨w, hw_in_Wk⟩
    rw [Iso.inv_hom_id_assoc]; rfl
  -- Extract the `ℚ`-algebra hom `α_x : K3Ring ℚ C s →ₐ[ℚ] K'` from `x : Sp K' ⟶ Sp (K3Ring ℚ C s)`
  let pt_x : (k3Aff C s).pt K' := ⟨x⟩
  have hpt_x : Sp.map pt_x.toRingHom = x := congrArg Scheme.pt.hom (Sp.pt_toRingHom pt_x)
  have hα_comm : ∀ q : ℚ, pt_x.toRingHom (algebraMap ℚ (K3Ring ℚ C s) q) = algebraMap ℚ K' q := by
    have hsp : Sp.map (pt_x.toRingHom.comp (algebraMap ℚ (K3Ring ℚ C s))) =
        Sp.map (algebraMap ℚ K') := by
      rw [Sp.map_comp, hpt_x]; exact hx
    have hpre := congrArg Sp.pre hsp
    rw [Sp.pre_map, Sp.pre_map] at hpre
    exact fun q => RingHom.congr_fun hpre q
  let α_x : K3Ring ℚ C s →ₐ[ℚ] K' := ⟨pt_x.toRingHom, hα_comm⟩
  -- Check `w'.asIdeal.comap (k3RingMap (algebraMap ℚ kAlg) C s) = RingHom.ker α_x.toRingHom`
  have hw'_proj : Sp.map (k3RingMap (algebraMap ℚ kAlg) C s) w' = x z := by
    apply (k3Open C s).isOpenEmbedding.injective
    change (Sp.map (k3RingMap (algebraMap ℚ kAlg) C s) ≫ k3Open C s) w' = (x ≫ k3Open C s) z
    rw [← k3OpenIso_k_hom_comp_p]
    change geomProj (k3Pi C s) ((k3Wk C s).ι ((k3OpenIso_k C s).hom w')) = _
    rw [← hw_eq, hw_proj]
  have hw'_comap : w'.asIdeal.comap (k3RingMap (algebraMap ℚ kAlg) C s) = RingHom.ker α_x.toRingHom := by
    have h1 : (Sp.map (k3RingMap (algebraMap ℚ kAlg) C s) w').asIdeal =
        w'.asIdeal.comap (k3RingMap (algebraMap ℚ kAlg) C s) := rfl
    have h2 : (x z).asIdeal = RingHom.ker α_x.toRingHom := by
      rw [← hpt_x]
      have hz_bot : z.asIdeal = ⊥ := Or.resolve_right (Ideal.eq_bot_or_top z.asIdeal) z.isPrime.ne_top
      change z.asIdeal.comap pt_x.toRingHom = RingHom.ker α_x.toRingHom
      rw [hz_bot]; rfl
    rw [← h1, hw'_proj, h2]
  -- Step 3: `K3Ring kAlg C s ⧸ w'.asIdeal ≅ kAlg` via `ev_w : K3Ring kAlg C s →ₐ[kAlg] kAlg`
  let I_w : Ideal (K3Ring kAlg C s) := w'.asIdeal
  have : I_w.IsPrime := w'.isPrime
  have : IsDomain (K3Ring kAlg C s ⧸ I_w) := Ideal.Quotient.isDomain I_w
  have hQw_int : Algebra.IsIntegral kAlg (K3Ring kAlg C s ⧸ I_w) := by
    -- Every generator of `K3Ring kAlg C s` comes from `K3Ring ℚ C s`, whose image mod `I_w` injects into `K'`!
    have hgen_int : ∀ r : K3Ring ℚ C s,
        IsIntegral kAlg (Ideal.Quotient.mk I_w (k3RingMap (algebraMap ℚ kAlg) C s r)) := by
      intro r
      obtain ⟨p, hp_mon, hp_eval⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (α_x r)).isIntegral
      refine ⟨p.map (algebraMap ℚ kAlg), hp_mon.map _, ?_⟩
      have hr_ker : Polynomial.aeval r p ∈ RingHom.ker α_x.toRingHom := by
        rw [RingHom.mem_ker]
        change α_x (Polynomial.aeval r p) = 0
        rw [← Polynomial.aeval_algHom_apply α_x, Polynomial.aeval_def]
        exact hp_eval
      rw [← hw'_comap, Ideal.mem_comap] at hr_ker
      have heq_mk : Polynomial.eval₂ (algebraMap kAlg (K3Ring kAlg C s ⧸ I_w))
          (Ideal.Quotient.mk I_w (k3RingMap (algebraMap ℚ kAlg) C s r))
          (p.map (algebraMap ℚ kAlg)) =
          Ideal.Quotient.mk I_w (k3RingMap (algebraMap ℚ kAlg) C s (Polynomial.aeval r p)) := by
        let f_mk : K3Ring ℚ C s →+* (K3Ring kAlg C s ⧸ I_w) :=
          (Ideal.Quotient.mk I_w).comp (k3RingMap (algebraMap ℚ kAlg) C s)
        rw [Polynomial.eval₂_map, Polynomial.aeval_def]
        change Polynomial.eval₂ ((algebraMap kAlg (K3Ring kAlg C s ⧸ I_w)).comp (algebraMap ℚ kAlg)) (f_mk r) p =
          f_mk (Polynomial.eval₂ (algebraMap ℚ (K3Ring ℚ C s)) r p)
        rw [Polynomial.hom_eval₂]
        congr 1
        ext q
        change algebraMap kAlg (K3Ring kAlg C s ⧸ I_w) (algebraMap ℚ kAlg q) =
          Ideal.Quotient.mk I_w (k3RingMap (algebraMap ℚ kAlg) C s (algebraMap ℚ (K3Ring ℚ C s) q))
        show Ideal.Quotient.mk I_w (Ideal.Quotient.mk _ (MvPolynomial.C (algebraMap ℚ kAlg q))) =
          Ideal.Quotient.mk I_w (k3RingMap (algebraMap ℚ kAlg) C s (Ideal.Quotient.mk _ (MvPolynomial.C q)))
        simp [k3RingMap, MvPolynomial.map_C]
      rw [heq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hr_ker
    refine ⟨fun q => ?_⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    induction p using MvPolynomial.induction_on with
    | C c => exact isIntegral_algebraMap
    | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add]; exact hp₁.add hp₂
    | mul_X p j hp =>
        rw [map_mul, map_mul]
        refine hp.mul ?_
        fin_cases j
        · change IsIntegral kAlg (Ideal.Quotient.mk I_w kCoord)
          rw [← k3RingMap_k (algebraMap ℚ kAlg) C s]; exact hgen_int kCoord
        · change IsIntegral kAlg (Ideal.Quotient.mk I_w uCoord)
          rw [← k3RingMap_u (algebraMap ℚ kAlg) C s]; exact hgen_int uCoord
        · change IsIntegral kAlg (Ideal.Quotient.mk I_w uInvCoord)
          rw [← k3RingMap_uInv (algebraMap ℚ kAlg) C s]; exact hgen_int uInvCoord
        · change IsIntegral kAlg (Ideal.Quotient.mk I_w vCoord)
          rw [← k3RingMap_v (algebraMap ℚ kAlg) C s]; exact hgen_int vCoord
        · change IsIntegral kAlg (Ideal.Quotient.mk I_w vInvCoord)
          rw [← k3RingMap_vInv (algebraMap ℚ kAlg) C s]; exact hgen_int vInvCoord
  have hQw_field : IsField (K3Ring kAlg C s ⧸ I_w) :=
    isField_of_isIntegral_of_isField' (Field.toIsField kAlg)
  let : Field (K3Ring kAlg C s ⧸ I_w) := hQw_field.toField
  have hQw_bij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := kAlg) (K := K3Ring kAlg C s ⧸ I_w)
  let eQw : kAlg ≃ₐ[kAlg] (K3Ring kAlg C s ⧸ I_w) := AlgEquiv.ofBijective (Algebra.ofId kAlg _) hQw_bij
  let ev_w : K3Ring kAlg C s →ₐ[kAlg] kAlg := eQw.symm.toAlgHom.comp (Ideal.Quotient.mkₐ kAlg I_w)
  have hw'_ker : w'.asIdeal = RingHom.ker ev_w.toRingHom := by
    ext r
    simp only [RingHom.mem_ker, ev_w, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    constructor
    · intro hr
      change eQw.symm (Ideal.Quotient.mk I_w r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
    · intro h0
      have h1 : Ideal.Quotient.mk I_w r = 0 :=
        eQw.symm.injective (h0.trans (map_zero eQw.symm).symm)
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  -- Step 4: Apply Section 3 (`exists_laurent_of_bad_curve`)!
  obtain ⟨u₀_k, v₀_k, a, b, r, Q_k, hcase_uv, ha, hpoly_k⟩ :=
    exists_laurent_of_bad_curve hC hs i hiD hnb_Y (hy₀.trans hw_eq) ev_w hw'_ker
  -- Step 5: Build `ι_ℂ : kAlg →+* ℂ` extending `σ` on `E := α_x.range ⊆ K'`!
  let E : Subalgebra ℚ K' := α_x.range
  have hE_int : Algebra.IsIntegral ℚ E :=
    ⟨fun ⟨y, hy⟩ => by
      obtain ⟨p, hp_mon, hp_ev⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) y).isIntegral
      refine ⟨p, hp_mon, Subtype.ext ?_⟩
      change E.val.toRingHom (Polynomial.eval₂ (algebraMap ℚ E) ⟨y, hy⟩ p) = 0
      rw [Polynomial.hom_eval₂]
      exact hp_ev⟩
  have hE_field : IsField E :=
    isField_of_isIntegral_of_isField' (Field.toIsField ℚ)
  let : Field E := hE_field.toField
  -- Define `τ₀ : E →ₐ[ℚ] kAlg` sending `α_x r ↦ ev_w (k3RingMap (algebraMap ℚ kAlg) C s r)`
  have hτ_wd : ∀ r₁ r₂ : K3Ring ℚ C s, α_x r₁ = α_x r₂ →
      ev_w (k3RingMap (algebraMap ℚ kAlg) C s r₁) = ev_w (k3RingMap (algebraMap ℚ kAlg) C s r₂) := by
    intro r₁ r₂ heq
    have hsub : r₁ - r₂ ∈ RingHom.ker α_x.toRingHom := by
      rw [RingHom.mem_ker, map_sub, sub_eq_zero]; exact heq
    rw [← hw'_comap, Ideal.mem_comap, hw'_ker, RingHom.mem_ker, map_sub, map_sub, sub_eq_zero] at hsub
    exact hsub
  let τ₀_fn : E → kAlg := fun e => ev_w (k3RingMap (algebraMap ℚ kAlg) C s e.2.choose)
  have hτ₀_apply : ∀ r : K3Ring ℚ C s,
      τ₀_fn ⟨α_x r, r, rfl⟩ = ev_w (k3RingMap (algebraMap ℚ kAlg) C s r) := fun r =>
    hτ_wd _ r (⟨α_x r, r, rfl⟩ : E).2.choose_spec
  let τ₀ : E →+* kAlg :=
    { toFun := τ₀_fn
      map_one' := by
        have : (1 : E) = ⟨α_x 1, 1, rfl⟩ := Subtype.ext (map_one α_x).symm
        rw [this, hτ₀_apply, map_one, map_one]
      map_mul' := fun x₁ x₂ => by
        obtain ⟨r₁, hr₁⟩ := x₁.2; obtain ⟨r₂, hr₂⟩ := x₂.2
        have hx1 : x₁ = ⟨α_x r₁, r₁, rfl⟩ := Subtype.ext hr₁.symm
        have hx2 : x₂ = ⟨α_x r₂, r₂, rfl⟩ := Subtype.ext hr₂.symm
        have hmul : x₁ * x₂ = ⟨α_x (r₁ * r₂), r₁ * r₂, rfl⟩ := Subtype.ext (by rw [hx1, hx2]; exact (map_mul α_x r₁ r₂).symm)
        rw [hmul, hx1, hx2, hτ₀_apply, hτ₀_apply, hτ₀_apply, map_mul, map_mul]
      map_zero' := by
        have : (0 : E) = ⟨α_x 0, 0, rfl⟩ := Subtype.ext (map_zero α_x).symm
        rw [this, hτ₀_apply, map_zero, map_zero]
      map_add' := fun x₁ x₂ => by
        obtain ⟨r₁, hr₁⟩ := x₁.2; obtain ⟨r₂, hr₂⟩ := x₂.2
        have hx1 : x₁ = ⟨α_x r₁, r₁, rfl⟩ := Subtype.ext hr₁.symm
        have hx2 : x₂ = ⟨α_x r₂, r₂, rfl⟩ := Subtype.ext hr₂.symm
        have hadd : x₁ + x₂ = ⟨α_x (r₁ + r₂), r₁ + r₂, rfl⟩ := Subtype.ext (by rw [hx1, hx2]; exact (map_add α_x r₁ r₂).symm)
        rw [hadd, hx1, hx2, hτ₀_apply, hτ₀_apply, hτ₀_apply, map_add, map_add] }
  let : Algebra E kAlg := τ₀.toAlgebra
  have : IsScalarTower ℚ E kAlg := IsScalarTower.of_algebraMap_eq fun q => by
    change algebraMap ℚ kAlg q = τ₀ ⟨algebraMap ℚ K' q, algebraMap ℚ (K3Ring ℚ C s) q, α_x.commutes q⟩
    have heq : (⟨algebraMap ℚ K' q, algebraMap ℚ (K3Ring ℚ C s) q, α_x.commutes q⟩ : E) =
        ⟨α_x (algebraMap ℚ (K3Ring ℚ C s) q), algebraMap ℚ (K3Ring ℚ C s) q, rfl⟩ :=
      Subtype.ext (α_x.commutes q).symm
    rw [heq]
    change algebraMap ℚ kAlg q = τ₀_fn ⟨α_x (algebraMap ℚ (K3Ring ℚ C s) q), _, rfl⟩
    rw [hτ₀_apply]
    have hmap : k3RingMap (algebraMap ℚ kAlg) C s (algebraMap ℚ (K3Ring ℚ C s) q) =
        algebraMap kAlg (K3Ring kAlg C s) (algebraMap ℚ kAlg q) := by
      show k3RingMap (algebraMap ℚ kAlg) C s (Ideal.Quotient.mk _ (MvPolynomial.C q)) =
        Ideal.Quotient.mk _ (MvPolynomial.C (algebraMap ℚ kAlg q))
      simp [k3RingMap, MvPolynomial.map_C]
    rw [hmap, ev_w.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  have : Algebra.IsAlgebraic E kAlg := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let σ_C : E →+* ℂ := Complex.ofRealHom.comp (σ.comp E.toSubring.subtype)
  let : Algebra E ℂ := σ_C.toAlgebra
  let ι_C : kAlg →ₐ[E] ℂ := algLiftToComplex E σ_C
  have hιC_coord : ∀ r : K3Ring ℚ C s,
      ι_C (ev_w (k3RingMap (algebraMap ℚ kAlg) C s r)) = (σ (α_x r) : ℂ) := by
    intro r
    have h1 := ι_C.commutes (⟨α_x r, r, rfl⟩ : E)
    change ι_C (τ₀_fn ⟨α_x r, r, rfl⟩) = (σ (α_x r) : ℂ) at h1
    rwa [hτ₀_apply] at h1
  -- Step 6: Set real coordinates `(k₀, u₀, v₀)` and apply `K3Laurent.no_laurent_parametrization`!
  set k₀ : ℝ := σ (α_x kCoord)
  set u_raw : ℝ := σ (α_x uCoord)
  set v_raw : ℝ := σ (α_x vCoord)
  have hu_raw_ne : u_raw ≠ 0 := by
    intro h0
    have h1 := congrArg (fun r => σ (α_x r)) (uCoord_mul_uInvCoord (B := ℚ) (C := C) (s := s))
    rw [map_mul, map_mul, map_one, map_one] at h1
    change u_raw * σ (α_x uInvCoord) = 1 at h1
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hv_raw_ne : v_raw ≠ 0 := by
    intro h0
    have h1 := congrArg (fun r => σ (α_x r)) (vCoord_mul_vInvCoord (B := ℚ) (C := C) (s := s))
    rw [map_mul, map_mul, map_one, map_one] at h1
    change v_raw * σ (α_x vInvCoord) = 1 at h1
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hpt_raw : 5 * k₀ ^ 2 - u_raw + u_raw⁻¹ + (s : ℝ) * (v_raw - v_raw⁻¹) + 5 * (C : ℝ) = 0 := by
    have hu_inv_r : σ (α_x uInvCoord) = u_raw⁻¹ :=
      (inv_eq_of_mul_eq_one_right (by
        rw [← map_mul σ, ← map_mul α_x, uCoord_mul_uInvCoord, map_one, map_one])).symm
    have hv_inv_r : σ (α_x vInvCoord) = v_raw⁻¹ :=
      (inv_eq_of_mul_eq_one_right (by
        rw [← map_mul σ, ← map_mul α_x, vCoord_mul_vInvCoord, map_one, map_one])).symm
    have h1 := congrArg (fun r => σ (α_x r)) (k3Ring_eq (B := ℚ) (C := C) (s := s))
    simp only [map_zero, map_add, map_sub, map_mul, map_pow, map_ofNat, map_intCast, map_natCast] at h1
    rw [hu_inv_r, hv_inv_r] at h1
    exact h1
  have huv_div_raw : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
      4 * (u_raw / v_raw + v_raw / u_raw) ≠ (ε : ℝ) * (25 * (C : ℝ) ^ 2 + 8) := by
    intro ε hε heq
    obtain ⟨p, q, hpq⟩ := hσ (α_x uCoord / α_x vCoord)
    have hγ : u_raw / v_raw = (p : ℝ) + (q : ℝ) * Real.sqrt 5 := by
      dsimp only [u_raw, v_raw]; rw [← map_div₀]; exact hpq
    have hγ_inv : v_raw / u_raw = (u_raw / v_raw)⁻¹ := (inv_div u_raw v_raw).symm
    rw [hγ_inv, hγ] at heq
    exact K3Laurent.no_bad_gamma_in_Qsqrt5 hC (hγ ▸ div_ne_zero hu_raw_ne hv_raw_ne) hε heq
  have huv_mul_raw : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
      4 * (u_raw * v_raw + (u_raw * v_raw)⁻¹) ≠ (ε : ℝ) * (25 * (C : ℝ) ^ 2 + 8) := by
    intro ε hε heq
    obtain ⟨p, q, hpq⟩ := hσ (α_x uCoord * α_x vCoord)
    have hγ : u_raw * v_raw = (p : ℝ) + (q : ℝ) * Real.sqrt 5 := by
      dsimp only [u_raw, v_raw]; rw [← map_mul]; exact hpq
    rw [hγ] at heq
    exact K3Laurent.no_bad_gamma_in_Qsqrt5 hC (hγ ▸ mul_ne_zero hu_raw_ne hv_raw_ne) hε heq
  -- Finish in both branches (direct or swapped `(u, v) ↦ (-s * v, -s * u)`)
  rcases hcase_uv with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
  · exact finish_no_laurent hC hs ι_C.toRingHom ha hpoly_k
      (by rw [hu_eq, ← k3RingMap_u (algebraMap ℚ kAlg) C s]; exact hιC_coord uCoord)
      (by rw [hv_eq, ← k3RingMap_v (algebraMap ℚ kAlg) C s]; exact hιC_coord vCoord)
      hu_raw_ne hv_raw_ne hpt_raw huv_div_raw huv_mul_raw
  · have hs2_r : (s : ℝ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hns_r : -(s : ℝ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hns_inv : (-(s : ℝ))⁻¹ = -(s : ℝ) := inv_eq_of_mul_eq_one_right (by linear_combination hs2_r)
    refine finish_no_laurent (k₀ := k₀) hC hs ι_C.toRingHom ha hpoly_k ?_ ?_
      (mul_ne_zero hns_r hv_raw_ne) (mul_ne_zero hns_r hu_raw_ne) ?_ ?_ ?_
    · change ι_C u₀_k = _
      rw [hu_eq, map_mul, map_neg, map_intCast, ← k3RingMap_v (algebraMap ℚ kAlg) C s, hιC_coord vCoord]
      push_cast; ring
    · change ι_C v₀_k = _
      rw [hv_eq, map_mul, map_neg, map_intCast, ← k3RingMap_u (algebraMap ℚ kAlg) C s, hιC_coord uCoord]
      push_cast; ring
    · rw [mul_inv, mul_inv, hns_inv]
      linear_combination hpt_raw + (u_raw⁻¹ - u_raw) * hs2_r
    · intro ε hε heq
      have h1 : (-(s : ℝ) * v_raw) / (-(s : ℝ) * u_raw) = v_raw / u_raw :=
        mul_div_mul_left v_raw u_raw hns_r
      have h2 : (-(s : ℝ) * u_raw) / (-(s : ℝ) * v_raw) = u_raw / v_raw :=
        mul_div_mul_left u_raw v_raw hns_r
      rw [h1, h2, add_comm] at heq
      exact huv_div_raw ε hε heq
    · intro ε hε heq
      have hprod : (-(s : ℝ) * v_raw) * (-(s : ℝ) * u_raw) = u_raw * v_raw := by
        linear_combination (u_raw * v_raw) * hs2_r
      rw [hprod] at heq
      exact huv_mul_raw ε hε heq

end MainExclusion

end TwoBand.A245046.K3CurveExclusion
