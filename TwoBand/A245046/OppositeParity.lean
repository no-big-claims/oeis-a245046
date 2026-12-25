import TwoBand.A245046.Unconditional
import TwoBand.A245046.K3CurveExclusion
import OAI.NumberTheory.Vojta.Main
import OAI.NumberTheory.Vojta.Comparison.GeneralType

/-!
# OEIS A245046 · Complete Unconditional Finiteness Proof (Opposite Parity + Full Conjecture)

Combines:
1. Piece 1 (`TwoBand.A245046.Unconditional`): unrestricted equal-parity finiteness (`i % 2 = j % 2`)
   for EVERY `C ≥ 1` (and every `n ≥ 1` with `C = F_n²`).
2. Piece 2 (`TwoBand.A245046.K3Scheme` + `TwoBand.A245046.K3CurveExclusion` +
   `OAI.NumberTheory.Vojta.strong_bombieri_lang`): opposite-parity finiteness (`i % 2 ≠ j % 2`)
   for EVERY `C ≥ 1`, via integral `ℤ[φ]`-sections on the log-K3 surface
   `S°_{C, s} : 5 k² - u + u⁻¹ + s (v - v⁻¹) + 5 C = 0` (`s ∈ {1, -1}`).

Main public theorems:
- `TwoBand.A245046.finite_opposite_parity_all`: for every `C ≥ 1`, only finitely many `k : ℕ`
  satisfy `k² + C = F_i * F_j` with `1 ≤ i ≤ j` and `i % 2 ≠ j % 2`.
- `TwoBand.A245046.finite_non_fib_all`: for every `C ≥ 1`, only finitely many non-Fibonacci `k : ℕ`
  satisfy `k² + C = F_i * F_j` with `1 ≤ i ≤ j`.
- `TwoBand.A245046.oeis_a245046_main`: the exact `OMA.S_oeis_a245046.main` statement for all `n ≥ 1`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Vojta
open TwoBand.A245046.K3
open scoped TensorProduct

namespace TwoBand.A245046

/-! ## Section 1 · Field & Real-Embedding Preliminaries for `ℚ` and `ℚ(√5)` -/

private lemma rat_top_fg : (⊤ : IntermediateField ℚ ℚ).FG := by
  refine ⟨∅, ?_⟩
  ext q
  simp only [IntermediateField.mem_top, iff_true]
  exact IntermediateField.algebraMap_mem _ q

private lemma qSqrt5_isAlgebraic : Algebra.IsAlgebraic ℚ QSqrt5 := by
  have hphi_int : IsIntegral ℚ phi := by
    refine ⟨phiPoly, phiPoly_monic, ?_⟩
    exact AdjoinRoot.eval₂_root phiPoly
  have hint : Algebra.IsIntegral ℚ QSqrt5 := by
    refine ⟨fun x => ?_⟩
    obtain ⟨a, b, rfl⟩ := qSqrt5_basis_repr x
    exact isIntegral_algebraMap.add (isIntegral_algebraMap.mul hphi_int)
  exact Algebra.IsIntegral.isAlgebraic (R := ℚ)

private lemma qSqrt5ToReal_mem_quad (a : QSqrt5) :
    ∃ p q : ℚ, qSqrt5ToReal a = (p : ℝ) + (q : ℝ) * Real.sqrt 5 := by
  obtain ⟨u, v, rfl⟩ := qSqrt5_basis_repr a
  refine ⟨u + v / 2, v / 2, ?_⟩
  rw [map_add, map_mul, qSqrt5ToReal_phi]
  have hu : qSqrt5ToReal (algebraMap ℚ QSqrt5 u) = (u : ℝ) := by
    rw [eq_ratCast, map_ratCast]
  have hv : qSqrt5ToReal (algebraMap ℚ QSqrt5 v) = (v : ℝ) := by
    rw [eq_ratCast, map_ratCast]
  rw [hu, hv]
  push_cast
  ring

/-! ## Section 2 · Base-Change Isomorphism for `Sp (K3Ring R C s)` -/

/-- Canonical pullback isomorphism
`pullback (Sp (K3Ring R C s) ⟶ Sp R) (Sp S ⟶ Sp R) ≅ Sp (K3Ring S C s)`
for any commutative ring homomorphism `algebraMap R S`. -/
private def k3PullbackIso (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (C : ℕ) (s : ℤ) :
    pullback (Sp.map (algebraMap R (K3Ring R C s))) (Sp.map (algebraMap R S)) ≅ sp (K3Ring S C s) := by
  let eqRing : TensorProduct R (K3Ring R C s) S ≃+* K3Ring S C s :=
    (Algebra.TensorProduct.comm R (K3Ring R C s) S).toRingEquiv.trans
      (k3RingTensorEquiv (R := R) (S := S) C s).toRingEquiv
  let pbIso :
      pullback (Sp.map (algebraMap R (K3Ring R C s))) (Sp.map (algebraMap R S)) ≅
        sp (TensorProduct R (K3Ring R C s) S) :=
    pullbackSpecIso R (K3Ring R C s) S
  let fEq : TensorProduct R (K3Ring R C s) S →+* K3Ring S C s := eqRing
  let gEq : K3Ring S C s →+* TensorProduct R (K3Ring R C s) S := eqRing.symm
  let mHom : sp (K3Ring S C s) ⟶ sp (TensorProduct R (K3Ring R C s) S) :=
    Sp.map fEq
  let mInv : sp (TensorProduct R (K3Ring R C s) S) ⟶ sp (K3Ring S C s) :=
    Sp.map gEq
  have h1 : mHom ≫ mInv = 𝟙 (sp (K3Ring S C s)) := by
    dsimp only [mHom, mInv]
    rw [← Sp.map_comp]
    have hid : fEq.comp gEq = RingHom.id _ := by
      apply RingHom.ext; intro x; exact eqRing.apply_symm_apply x
    rw [hid, Sp.map_id]
  have h2 : mInv ≫ mHom = 𝟙 (sp (TensorProduct R (K3Ring R C s) S)) := by
    dsimp only [mHom, mInv]
    rw [← Sp.map_comp]
    have hid : gEq.comp fEq = RingHom.id _ := by
      apply RingHom.ext; intro x; exact eqRing.symm_apply_apply x
    rw [hid, Sp.map_id]
  exact
    { hom := pbIso.hom ≫ mInv
      inv := mHom ≫ pbIso.inv
      hom_inv_id := by rw [Category.assoc, ← Category.assoc mInv, h2, Category.id_comp, Iso.hom_inv_id]
      inv_hom_id := by rw [Category.assoc, ← Category.assoc pbIso.inv, Iso.inv_hom_id, Category.id_comp, h1] }

private lemma k3RingTensorEquiv_one_tmul (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (C : ℕ) (s : ℤ) (r : K3Ring R C s) :
    (k3RingTensorEquiv (R := R) (S := S) C s) ((1 : S) ⊗ₜ[R] r) =
      k3RingMap (algebraMap R S) C s r := by
  let e := k3RingTensorEquiv (R := R) (S := S) C s
  let lhs : K3Ring R C s →ₐ[R] K3Ring S C s :=
    { toRingHom := e.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := K3Ring R C s)).toRingHom
      commutes' := fun a => by
        change e ((1 : S) ⊗ₜ[R] (algebraMap R (K3Ring R C s) a)) =
          algebraMap R (K3Ring S C s) a
        rw [← Algebra.TensorProduct.algebraMap_apply' (R := R) (A := S) (B := K3Ring R C s),
          IsScalarTower.algebraMap_apply R S (S ⊗[R] K3Ring R C s),
          e.commutes, ← IsScalarTower.algebraMap_apply] }
  let rhs : K3Ring R C s →ₐ[R] K3Ring S C s :=
    { toRingHom := k3RingMap (algebraMap R S) C s
      commutes' := fun a => by
        show k3RingMap (algebraMap R S) C s (Ideal.Quotient.mk _ (MvPolynomial.C a)) =
          Ideal.Quotient.mk _ (MvPolynomial.C (algebraMap R S a))
        simp [k3RingMap, MvPolynomial.map_C] }
  have hgen : ∀ (x : K3Ring R C s) (y : K3Ring S C s),
      e.symm y = (1 : S) ⊗ₜ[R] x → e ((1 : S) ⊗ₜ[R] x) = y := fun x y h => by
    rw [← h, e.apply_symm_apply]
  have heq : lhs = rhs := by
    apply k3AlgHom_ext
    · exact (hgen kCoord kCoord (by simp [e, k3RingTensorEquiv])).trans (k3RingMap_k _ C s).symm
    · exact (hgen uCoord uCoord (by simp [e, k3RingTensorEquiv])).trans (k3RingMap_u _ C s).symm
    · exact (hgen uInvCoord uInvCoord (by simp [e, k3RingTensorEquiv])).trans (k3RingMap_uInv _ C s).symm
    · exact (hgen vCoord vCoord (by simp [e, k3RingTensorEquiv])).trans (k3RingMap_v _ C s).symm
    · exact (hgen vInvCoord vInvCoord (by simp [e, k3RingTensorEquiv])).trans (k3RingMap_vInv _ C s).symm
  exact AlgHom.congr_fun heq r

private lemma k3PullbackIso_inv_fst (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (C : ℕ) (s : ℤ) :
    (k3PullbackIso R S C s).inv ≫
        pullback.fst (Sp.map (algebraMap R (K3Ring R C s))) (Sp.map (algebraMap R S)) =
      Sp.map (k3RingMap (algebraMap R S) C s) := by
  let eqRing : TensorProduct R (K3Ring R C s) S ≃+* K3Ring S C s :=
    (Algebra.TensorProduct.comm R (K3Ring R C s) S).toRingEquiv.trans
      (k3RingTensorEquiv (R := R) (S := S) C s).toRingEquiv
  let fEq : TensorProduct R (K3Ring R C s) S →+* K3Ring S C s := eqRing
  let pbIso :
      pullback (Sp.map (algebraMap R (K3Ring R C s))) (Sp.map (algebraMap R S)) ≅
        sp (TensorProduct R (K3Ring R C s) S) :=
    pullbackSpecIso R (K3Ring R C s) S
  change (Sp.map fEq ≫ pbIso.inv) ≫
    pullback.fst (Sp.map (algebraMap R (K3Ring R C s))) (Sp.map (algebraMap R S)) = _
  rw [Category.assoc]
  have hpb_fst :
      pbIso.inv ≫
          pullback.fst (Sp.map (algebraMap R (K3Ring R C s))) (Sp.map (algebraMap R S)) =
        Sp.map (Algebra.TensorProduct.includeLeftRingHom :
          K3Ring R C s →+* TensorProduct R (K3Ring R C s) S) :=
    pullbackSpecIso_inv_fst R (K3Ring R C s) S
  rw [hpb_fst, ← Sp.map_comp]
  congr 1
  apply RingHom.ext; intro r
  change (k3RingTensorEquiv (R := R) (S := S) C s)
    ((Algebra.TensorProduct.comm R (K3Ring R C s) S) (r ⊗ₜ[R] (1 : S))) =
    k3RingMap (algebraMap R S) C s r
  rw [Algebra.TensorProduct.comm_tmul]
  exact k3RingTensorEquiv_one_tmul R S C s r

private lemma k3PullbackIso_inv_snd (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (C : ℕ) (s : ℤ) :
    (k3PullbackIso R S C s).inv ≫
        pullback.snd (Sp.map (algebraMap R (K3Ring R C s))) (Sp.map (algebraMap R S)) =
      Sp.map (algebraMap S (K3Ring S C s)) := by
  let eqRing : TensorProduct R (K3Ring R C s) S ≃+* K3Ring S C s :=
    (Algebra.TensorProduct.comm R (K3Ring R C s) S).toRingEquiv.trans
      (k3RingTensorEquiv (R := R) (S := S) C s).toRingEquiv
  let fEq : TensorProduct R (K3Ring R C s) S →+* K3Ring S C s := eqRing
  let pbIso :
      pullback (Sp.map (algebraMap R (K3Ring R C s))) (Sp.map (algebraMap R S)) ≅
        sp (TensorProduct R (K3Ring R C s) S) :=
    pullbackSpecIso R (K3Ring R C s) S
  change (Sp.map fEq ≫ pbIso.inv) ≫
    pullback.snd (Sp.map (algebraMap R (K3Ring R C s))) (Sp.map (algebraMap R S)) = _
  rw [Category.assoc]
  have hpb_snd :
      pbIso.inv ≫
          pullback.snd (Sp.map (algebraMap R (K3Ring R C s))) (Sp.map (algebraMap R S)) =
        Sp.map (Algebra.TensorProduct.includeRight.toRingHom :
          S →+* TensorProduct R (K3Ring R C s) S) :=
    pullbackSpecIso_inv_snd R (K3Ring R C s) S
  rw [hpb_snd, ← Sp.map_comp]
  congr 1
  apply RingHom.ext; intro c
  change (k3RingTensorEquiv (R := R) (S := S) C s)
    ((Algebra.TensorProduct.comm R (K3Ring R C s) S) ((1 : K3Ring R C s) ⊗ₜ[R] c)) =
    algebraMap S (K3Ring S C s) c
  rw [Algebra.TensorProduct.comm_tmul]
  exact (k3RingTensorEquiv (R := R) (S := S) C s).commutes c

private lemma k3PullbackIso_hom_snd (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (C : ℕ) (s : ℤ) :
    (k3PullbackIso R S C s).hom ≫ Sp.map (algebraMap S (K3Ring S C s)) =
      pullback.snd (Sp.map (algebraMap R (K3Ring R C s))) (Sp.map (algebraMap R S)) := by
  rw [← k3PullbackIso_inv_snd R S C s, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-! ## Section 3 · Opposite-Parity Finiteness via Strong Bombieri–Lang -/

/-- Opposite-parity finiteness for a fixed sign `s ∈ {1, -1}` and every `C ≥ 1`:
there are only finitely many `k : ℕ` for which there exist `1 ≤ i ≤ j` with
`(i + j) % 2 = 1`, `s = (-1)^i`, and `k² + C = F_i * F_j`. -/
private theorem finite_opposite_parity_sign {C : ℕ} (hC : 1 ≤ C) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    {k : ℕ | ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ (i + j) % 2 = 1 ∧ s = (-1 : ℤ) ^ i ∧
      k ^ 2 + C = Nat.fib i * Nat.fib j}.Finite := by
  let m : sp (K3Ring ZPhi C s) ⟶ sp ZPhi := Sp.map (algebraMap ZPhi (K3Ring ZPhi C s))
  have hm_lft : LocallyOfFiniteType m := by
    unfold m Sp.map
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let generic : sp QSqrt5 ⟶ sp ZPhi := Sp.map (algebraMap ZPhi QSqrt5)
  let incl : sp QSqrt5 ⟶ sp ℚ := Sp.map (algebraMap ℚ QSqrt5)
  let W : (k3X C s).Opens := k3W C s
  -- Build isomorphism `isoW : pullback (k3AffPi C s) incl ≅ pullback (W.ι ≫ k3Pi C s) incl`
  have hiso_pi : (k3OpenIso C s).hom ≫ W.ι ≫ k3Pi C s = k3AffPi C s := by
    rw [← Category.assoc, k3OpenIso_hom_comp_ι, k3Open_comp_pi]
  have hinv_pi : (k3OpenIso C s).inv ≫ k3AffPi C s = W.ι ≫ k3Pi C s := by
    rw [← hiso_pi, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let isoW_hom : pullback (k3AffPi C s) incl ⟶ pullback (W.ι ≫ k3Pi C s) incl :=
    pullback.lift (pullback.fst _ _ ≫ (k3OpenIso C s).hom) (pullback.snd _ _)
      (by rw [Category.assoc, hiso_pi, pullback.condition])
  let isoW_inv : pullback (W.ι ≫ k3Pi C s) incl ⟶ pullback (k3AffPi C s) incl :=
    pullback.lift (pullback.fst _ _ ≫ (k3OpenIso C s).inv) (pullback.snd _ _)
      (by rw [Category.assoc, hinv_pi, pullback.condition])
  have hisoW_hi : isoW_hom ≫ isoW_inv = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
        Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
  have hisoW_ih : isoW_inv ≫ isoW_hom = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
        Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
  let isoW : pullback (k3AffPi C s) incl ≅ pullback (W.ι ≫ k3Pi C s) incl :=
    ⟨isoW_hom, isoW_inv, hisoW_hi, hisoW_ih⟩
  -- Combine into `e : pullback m generic ≅ pullback (W.ι ≫ k3Pi C s) incl`
  let e : pullback m generic ≅ pullback (W.ι ≫ k3Pi C s) incl :=
    (k3PullbackIso ZPhi QSqrt5 C s) ≪≫ (k3PullbackIso ℚ QSqrt5 C s).symm ≪≫ isoW
  have he_snd : e.hom ≫ pullback.snd (W.ι ≫ k3Pi C s) incl = pullback.snd m generic := by
    dsimp only [e, Iso.trans_hom, Iso.symm_hom, isoW, isoW_hom]
    rw [Category.assoc, Category.assoc, pullback.lift_snd]
    change (k3PullbackIso ZPhi QSqrt5 C s).hom ≫
        (k3PullbackIso ℚ QSqrt5 C s).inv ≫
          pullback.snd (Sp.map (algebraMap ℚ (K3Ring ℚ C s))) (Sp.map (algebraMap ℚ QSqrt5)) =
      pullback.snd (Sp.map (algebraMap ZPhi (K3Ring ZPhi C s))) (Sp.map (algebraMap ZPhi QSqrt5))
    rw [k3PullbackIso_inv_snd ℚ QSqrt5 C s, k3PullbackIso_hom_snd ZPhi QSqrt5 C s]
  -- Apply `OAI.NumberTheory.Vojta.strong_bombieri_lang` part (ii)!
  have hfin_sec :
      Set.Finite {sec : sectionsOf m |
        Set.range (sectionBC sec generic ≫ e.hom ≫ pullback.fst (W.ι ≫ k3Pi C s) incl ≫ W.ι) ⊆
          (E (k3Pi C s) (k3D C s))ᶜ} :=
    (OAI.NumberTheory.Vojta.strong_bombieri_lang (K := ℚ) rat_top_fg (k3Pi C s)
      (k3Pi_vojtaProjective C s) (k3D C s) (k3D_isClosed C s) (k3D_ne_univ C s)
      (k3Pair_pair hC hs) (K' := QSqrt5) qSqrt5_fg).2 (A := ZPhi) m e he_snd
  -- Map good sections to their `kCoord` in `ZPhi`
  let kOfSec : sectionsOf m → ZPhi := fun sec => (Sp.pre sec.val) kCoord
  have hfin_ZPhi : (kOfSec '' {sec : sectionsOf m |
      Set.range (sectionBC sec generic ≫ e.hom ≫ pullback.fst (W.ι ≫ k3Pi C s) incl ≫ W.ι) ⊆
        (E (k3Pi C s) (k3D C s))ᶜ}).Finite :=
    hfin_sec.image kOfSec
  -- Every opposite-parity solution `(i, j, k)` yields a good section with `kOfSec sec = (k : ZPhi)`!
  have hmem_img : ∀ k : ℕ,
      (∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ (i + j) % 2 = 1 ∧ s = (-1 : ℤ) ^ i ∧
        k ^ 2 + C = Nat.fib i * Nat.fib j) →
      (k : ZPhi) ∈ kOfSec '' {sec : sectionsOf m |
        Set.range (sectionBC sec generic ≫ e.hom ≫ pullback.fst (W.ι ≫ k3Pi C s) incl ≫ W.ι) ⊆
          (E (k3Pi C s) (k3D C s))ᶜ} := by
    rintro k ⟨i, j, _hi, hij, hpar, hs_i, heq⟩
    let fZ : K3Ring ZPhi C s →ₐ[ZPhi] ZPhi := k3SolHom hij hpar hs_i heq
    have hsec_prop : Sp.map fZ.toRingHom ≫ m = 𝟙 (sp ZPhi) := by
      dsimp only [m]
      rw [← Sp.map_comp]
      have hid : fZ.toRingHom.comp (algebraMap ZPhi (K3Ring ZPhi C s)) = RingHom.id ZPhi := by
        apply RingHom.ext; intro a; exact fZ.commutes a
      rw [hid, Sp.map_id]
    let sec : sectionsOf m := ⟨Sp.map fZ.toRingHom, hsec_prop⟩
    refine ⟨sec, ?_, ?_⟩
    · -- Show `sectionBC sec generic ≫ e.hom ≫ pullback.fst _ _ ≫ W.ι = x ≫ k3Open C s`
      -- where `x : sp QSqrt5 ⟶ k3Aff C s` is the `ℚ(√5)`-point of `S°_{C, s}`!
      have hphiZ : algebraMap ZPhi QSqrt5 phiZ = phi := rfl
      have hphiZInv : algebraMap ZPhi QSqrt5 phiZInv = phi - 1 := rfl
      have hfQ_u : phi ^ (i + j) * (phi - 1) ^ (i + j) = 1 := by
        rw [← mul_pow, phi_mul_sub_one, one_pow]
      have hfQ_v : phi ^ (j - i) * (phi - 1) ^ (j - i) = 1 := by
        rw [← mul_pow, phi_mul_sub_one, one_pow]
      have hfQ_eq : (5 : QSqrt5) * (k : QSqrt5) ^ 2 - phi ^ (i + j) + (phi - 1) ^ (i + j) +
          (s : QSqrt5) * (phi ^ (j - i) - (phi - 1) ^ (j - i)) + 5 * (C : QSqrt5) = 0 := by
        have h := congrArg (algebraMap ZPhi QSqrt5) (binet_product_opp_zPhi hij hpar hs_i heq)
        simp only [map_zero, map_add, map_sub, map_mul, map_pow, map_ofNat, map_intCast,
          map_natCast, hphiZ, hphiZInv] at h
        exact h
      let fQ : K3Ring QSqrt5 C s →ₐ[QSqrt5] QSqrt5 :=
        k3Eval (B := QSqrt5) (C := C) (s := s)
          (k : QSqrt5) (phi ^ (i + j)) ((phi - 1) ^ (i + j)) (phi ^ (j - i)) ((phi - 1) ^ (j - i))
          hfQ_u hfQ_v hfQ_eq
      have hbc_eq : sectionBC sec generic ≫ (k3PullbackIso ZPhi QSqrt5 C s).hom =
          Sp.map fQ.toRingHom := by
        rw [← cancel_mono (k3PullbackIso ZPhi QSqrt5 C s).inv, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
        apply pullback.hom_ext
        · rw [sectionBC, pullback.lift_fst, Category.assoc, k3PullbackIso_inv_fst ZPhi QSqrt5 C s]
          change Sp.map (algebraMap ZPhi QSqrt5) ≫ Sp.map fZ.toRingHom =
            Sp.map fQ.toRingHom ≫ Sp.map (k3RingMap (algebraMap ZPhi QSqrt5) C s)
          rw [← Sp.map_comp, ← Sp.map_comp]
          congr 1
          -- Both homs `K3Ring ZPhi C s →+* QSqrt5` are `ZPhi`-alg homs agreeing on the 5 generators!
          let lhsAlg : K3Ring ZPhi C s →ₐ[ZPhi] QSqrt5 :=
            { toRingHom := (algebraMap ZPhi QSqrt5).comp fZ.toRingHom
              commutes' := fun a => by
                change algebraMap ZPhi QSqrt5 (fZ (algebraMap ZPhi (K3Ring ZPhi C s) a)) =
                  algebraMap ZPhi QSqrt5 a
                rw [fZ.commutes, Algebra.algebraMap_self, RingHom.id_apply] }
          let rhsAlg : K3Ring ZPhi C s →ₐ[ZPhi] QSqrt5 :=
            { toRingHom := fQ.toRingHom.comp (k3RingMap (algebraMap ZPhi QSqrt5) C s)
              commutes' := fun a => by
                have hmap : k3RingMap (algebraMap ZPhi QSqrt5) C s
                    (algebraMap ZPhi (K3Ring ZPhi C s) a) =
                    algebraMap QSqrt5 (K3Ring QSqrt5 C s) (algebraMap ZPhi QSqrt5 a) := by
                  show k3RingMap (algebraMap ZPhi QSqrt5) C s (Ideal.Quotient.mk _ (MvPolynomial.C a)) =
                    Ideal.Quotient.mk _ (MvPolynomial.C (algebraMap ZPhi QSqrt5 a))
                  simp [k3RingMap, MvPolynomial.map_C]
                change fQ (k3RingMap (algebraMap ZPhi QSqrt5) C s
                  (algebraMap ZPhi (K3Ring ZPhi C s) a)) = algebraMap ZPhi QSqrt5 a
                rw [hmap, fQ.commutes, Algebra.algebraMap_self, RingHom.id_apply] }
          have hAlg : lhsAlg = rhsAlg := by
            apply k3AlgHom_ext
            · change algebraMap ZPhi QSqrt5 (fZ kCoord) = fQ (k3RingMap (algebraMap ZPhi QSqrt5) C s kCoord)
              rw [k3RingMap_k]; dsimp only [fZ, k3SolHom, fQ]; rw [k3Eval_k, k3Eval_k, map_natCast]
            · change algebraMap ZPhi QSqrt5 (fZ uCoord) = fQ (k3RingMap (algebraMap ZPhi QSqrt5) C s uCoord)
              rw [k3RingMap_u]; dsimp only [fZ, k3SolHom, fQ]; rw [k3Eval_u, k3Eval_u, map_pow, hphiZ]
            · change algebraMap ZPhi QSqrt5 (fZ uInvCoord) = fQ (k3RingMap (algebraMap ZPhi QSqrt5) C s uInvCoord)
              rw [k3RingMap_uInv]; dsimp only [fZ, k3SolHom, fQ]; rw [k3Eval_uInv, k3Eval_uInv, map_pow, hphiZInv]
            · change algebraMap ZPhi QSqrt5 (fZ vCoord) = fQ (k3RingMap (algebraMap ZPhi QSqrt5) C s vCoord)
              rw [k3RingMap_v]; dsimp only [fZ, k3SolHom, fQ]; rw [k3Eval_v, k3Eval_v, map_pow, hphiZ]
            · change algebraMap ZPhi QSqrt5 (fZ vInvCoord) = fQ (k3RingMap (algebraMap ZPhi QSqrt5) C s vInvCoord)
              rw [k3RingMap_vInv]; dsimp only [fZ, k3SolHom, fQ]; rw [k3Eval_vInv, k3Eval_vInv, map_pow, hphiZInv]
          exact congrArg AlgHom.toRingHom hAlg
        · rw [sectionBC, pullback.lift_snd, Category.assoc, k3PullbackIso_inv_snd ZPhi QSqrt5 C s]
          change 𝟙 (sp QSqrt5) = Sp.map fQ.toRingHom ≫ Sp.map (algebraMap QSqrt5 (K3Ring QSqrt5 C s))
          rw [← Sp.map_comp]
          have hid : fQ.toRingHom.comp (algebraMap QSqrt5 (K3Ring QSqrt5 C s)) = RingHom.id QSqrt5 := by
            apply RingHom.ext; intro a; exact fQ.commutes a
          rw [hid, Sp.map_id]
      let x : sp QSqrt5 ⟶ k3Aff C s :=
        Sp.map (fQ.toRingHom.comp (k3RingMap (algebraMap ℚ QSqrt5) C s))
      have hx_pi : x ≫ k3AffPi C s = Sp.map (algebraMap ℚ QSqrt5) := by
        dsimp only [x, k3AffPi]
        rw [← Sp.map_comp]
        congr 1
        apply RingHom.ext; intro q
        have hmap : k3RingMap (algebraMap ℚ QSqrt5) C s (algebraMap ℚ (K3Ring ℚ C s) q) =
            algebraMap QSqrt5 (K3Ring QSqrt5 C s) (algebraMap ℚ QSqrt5 q) := by
          show k3RingMap (algebraMap ℚ QSqrt5) C s (Ideal.Quotient.mk _ (MvPolynomial.C q)) =
            Ideal.Quotient.mk _ (MvPolynomial.C (algebraMap ℚ QSqrt5 q))
          simp [k3RingMap, MvPolynomial.map_C]
        change fQ (k3RingMap (algebraMap ℚ QSqrt5) C s (algebraMap ℚ (K3Ring ℚ C s) q)) =
          algebraMap ℚ QSqrt5 q
        rw [hmap, fQ.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      have hisoW_fst : isoW_hom ≫ pullback.fst (W.ι ≫ k3Pi C s) incl =
          pullback.fst (k3AffPi C s) incl ≫ (k3OpenIso C s).hom :=
        pullback.lift_fst _ _ _
      have hmor_eq :
          sectionBC sec generic ≫ e.hom ≫ pullback.fst (W.ι ≫ k3Pi C s) incl ≫ W.ι =
            x ≫ k3Open C s := by
        dsimp only [e, Iso.trans_hom, Iso.symm_hom, isoW]
        simp only [Category.assoc]
        rw [← Category.assoc (sectionBC sec generic), hbc_eq,
          ← Category.assoc isoW_hom, hisoW_fst,
          Category.assoc (pullback.fst (k3AffPi C s) incl), k3OpenIso_hom_comp_ι C s,
          ← Category.assoc (k3PullbackIso ℚ QSqrt5 C s).inv, k3PullbackIso_inv_fst ℚ QSqrt5 C s,
          ← Category.assoc, ← Sp.map_comp]
      change Set.range (sectionBC sec generic ≫ e.hom ≫ pullback.fst (W.ι ≫ k3Pi C s) incl ≫ W.ι) ⊆
        (E (k3Pi C s) (k3D C s))ᶜ
      rw [hmor_eq,
        OAI.NumberTheory.Vojta.Comparison.exceptionalLocus_eq (k3Pi C s) (k3D_isClosed C s)]
      have : Algebra.IsAlgebraic ℚ QSqrt5 := qSqrt5_isAlgebraic
      exact K3CurveExclusion.point_not_mem_exceptional hC hs qSqrt5ToReal qSqrt5ToReal_mem_quad x hx_pi
    · -- Check `kOfSec sec = (k : ZPhi)`
      dsimp only [kOfSec, sec]
      rw [Sp.pre_map]
      exact k3Eval_k
  -- Pull finiteness back along injective `Nat.cast : ℕ → ZPhi`
  have hcast_inj : Function.Injective (Nat.cast : ℕ → ZPhi) := by
    intro a b hab
    have h1 : (a : QSqrt5) = (b : QSqrt5) := by
      have := congrArg Subtype.val hab
      simpa using this
    exact Nat.cast_injective h1
  refine (hfin_ZPhi.preimage hcast_inj.injOn).subset ?_
  intro k hk
  exact hmem_img k hk

/-- **Main Theorem (Unconditional Opposite-Parity Finiteness, ALL `C ≥ 1`):**
For EVERY integer `C ≥ 1`, there are only finitely many `k : ℕ` such that
`k² + C = F_i * F_j` for some `1 ≤ i ≤ j` with `i % 2 ≠ j % 2`. -/
theorem finite_opposite_parity_all (C : ℕ) (hC : 1 ≤ C) :
    {k : ℕ | ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ i % 2 ≠ j % 2 ∧
      k ^ 2 + C = Nat.fib i * Nat.fib j}.Finite := by
  refine ((finite_opposite_parity_sign hC (Or.inl rfl)).union
    (finite_opposite_parity_sign hC (Or.inr rfl))).subset ?_
  rintro k ⟨i, j, hi, hij, hpar, heq⟩
  have hodd : (i + j) % 2 = 1 := by omega
  rcases Nat.even_or_odd i with ⟨m, hm⟩ | ⟨m, hm⟩
  · left
    refine ⟨i, j, hi, hij, hodd, ?_, heq⟩
    rw [hm, ← two_mul, pow_mul]; norm_num
  · right
    refine ⟨i, j, hi, hij, hodd, ?_, heq⟩
    rw [hm, pow_succ, pow_mul]; norm_num

/-! ## Section 4 · Full Unconditional Finiteness for ALL `C ≥ 1` and OEIS A245046 -/

/-- **Main Theorem (Full Unconditional Finiteness for ALL `C ≥ 1`):**
For EVERY integer `C ≥ 1`, there are only finitely many non-Fibonacci natural numbers `k`
such that `k² + C = F_i * F_j` for some `1 ≤ i ≤ j`. -/
theorem finite_non_fib_all (C : ℕ) (hC : 1 ≤ C) :
    {k : ℕ | (∀ m : ℕ, k ≠ Nat.fib m) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ k ^ 2 + C = Nat.fib i * Nat.fib j}.Finite := by
  refine ((finite_non_fib_equal_parity C hC).union (finite_opposite_parity_all C hC)).subset ?_
  rintro k ⟨hk, i, j, hi, hij, heq⟩
  by_cases hpar : i % 2 = j % 2
  · exact Or.inl ⟨hk, i, j, hi, hij, hpar, heq⟩
  · exact Or.inr ⟨i, j, hi, hij, hpar, heq⟩

/-- **Main Theorem (OEIS A245046, `TwoBand.A245046.solutions`):**
For every `n ≥ 1`, `TwoBand.A245046.solutions n` is finite. -/
theorem finite_solutions_all (n : ℕ) (hn : 1 ≤ n) : (solutions n).Finite := by
  have hC : 1 ≤ (Nat.fib n) ^ 2 := by have := Nat.fib_pos.mpr hn; nlinarith
  exact finite_non_fib_all ((Nat.fib n) ^ 2) hC

/-- **Exact `OMA.S_oeis_a245046.main` Statement (Unconditional for ALL `n ≥ 1`):**
For every `n ≥ 1`, there are only finitely many non-Fibonacci `k : ℕ` such that
`k² + F_n² = F_i * F_j` for some Fibonacci numbers `F_i ≠ F_j`. -/
theorem oeis_a245046_main :
    ∀ n : ℕ, 1 ≤ n →
      {k : ℕ | (¬ ∃ m : ℕ, Nat.fib m = k) ∧
        ∃ i j : ℕ, Nat.fib i ≠ Nat.fib j ∧
          k ^ 2 + Nat.fib n ^ 2 = Nat.fib i * Nat.fib j}.Finite := by
  intro n hn
  refine (finite_solutions_all n hn).subset ?_
  rintro k ⟨hk, i, j, _hne, heq⟩
  have hfn_pos : 1 ≤ Nat.fib n := Nat.fib_pos.mpr hn
  have hprod_pos : 0 < Nat.fib i * Nat.fib j := by nlinarith
  have hi_pos : 1 ≤ i := by
    by_contra h0; push Not at h0
    have : i = 0 := by omega
    subst this; simp at hprod_pos
  have hj_pos : 1 ≤ j := by
    by_contra h0; push Not at h0
    have : j = 0 := by omega
    subst this; simp at hprod_pos
  have hk' : ∀ m : ℕ, k ≠ Nat.fib m := fun m h => hk ⟨m, h.symm⟩
  rcases le_total i j with hij | hji
  · exact ⟨hk', i, j, hi_pos, hij, heq⟩
  · exact ⟨hk', j, i, hj_pos, hji, by rw [Nat.mul_comm]; exact heq⟩

end TwoBand.A245046
