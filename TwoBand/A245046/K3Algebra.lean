import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic

/-!
# A245046 · Pure Algebraic Infrastructure for the Opposite-Parity Log-K3 Surface `S_{C, s, -1}`

Provides all Vojta-free commutative algebra and polynomial lemmas needed for Route 2B
(`OAI.NumberTheory.Vojta.Main.strong_bombieri_lang` on the affine surface
`5 k² = u - u⁻¹ - s (v - v⁻¹) - 5 C` over `ℤ[φ]`):

1. `QSqrt5` (`ℚ[X]/(X² - X - 1)`) and `ZPhi` (`ℤ[φ] ⊂ QSqrt5`), with `Algebra.FiniteType ℤ ZPhi`,
   `IsFractionRing ZPhi QSqrt5`, `(⊤ : IntermediateField ℚ QSqrt5).FG`, and the exact
   opposite-parity Binet identity in `ZPhi`.
2. `K3Ring B C s`: the affine coordinate ring
   `B[k, u, u', v, v'] / (u u' - 1, v v' - 1, 5 k² - u + u' + s (v - v') + 5 C)`,
   with `Algebra.FiniteType B (K3Ring B C s)`, `Algebra.FinitePresentation B (K3Ring B C s)`,
   base change `S ⊗[R] K3Ring R C s ≃ₐ[S] K3Ring S C s`, and `IsDomain (K3Ring K C s)` for
   EVERY field `K` of characteristic `0` (via odd `u`-degree 3).
3. Explicit unit-cover identity `Ideal.span {k, u + u', v + v'} = ⊤` in `K3Ring K C s` for `1 ≤ C`
   and `CharZero K`.
4. Monomial pullback odd-multiplicity root theorem `exists_odd_root_of_monomial_pullback`:
   for ANY algebraically closed field `L` of char `0`, ANY embedding `emb : QSqrt5 →+* L`,
   ANY opposite-parity `(i, j)` (`1 ≤ i ≤ j`, `(i + j) % 2 = 1`, `s = (-1)^i`), and ANY
   `(a, b) ≠ (0, 0)`, the polynomial
   `P(T) = T^N (u₀ T^a - u₀⁻¹ T^{-a} - s (v₀ T^b - v₀⁻¹ T^{-b}) - 5 C)`
   has `P(0) ≠ 0` and admits a root `t₀ ∈ L` with `t₀ ≠ 0` and `Odd (P.rootMultiplicity t₀)`.
-/

noncomputable section

open scoped TensorProduct

namespace TwoBand.A245046.K3

/-! ## Section 1 · `QSqrt5 = ℚ(φ)` and `ZPhi = ℤ[φ]` -/

/-- Any degree-2 polynomial over a field with no roots in the field is irreducible. -/
lemma irreducible_of_natDegree_two {F : Type*} [Field F] {p : Polynomial F}
    (hdeg : p.natDegree = 2) (hroot : ∀ x : F, p.eval x ≠ 0) : Irreducible p := by
  have hp_ne : p ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hdeg; norm_num at hdeg
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha_ne : a ≠ 0 := fun h => hp_ne (by rw [hab, h, zero_mul])
    have hb_ne : b ≠ 0 := fun h => hp_ne (by rw [hab, h, mul_zero])
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hdeg]
    by_cases ha0 : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
      exact (isUnit_iff_ne_zero.mpr (by
        intro h; exact ha_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero ha0, h, map_zero]))).map Polynomial.C
    · by_cases hb0 : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
        exact (isUnit_iff_ne_zero.mpr (by
          intro h; exact hb_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hb0, h, map_zero]))).map Polynomial.C
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hlc : a.coeff 1 ≠ 0 := by
          have := Polynomial.leadingCoeff_ne_zero.mpr ha_ne
          rwa [Polynomial.leadingCoeff, ha1] at this
        let r : F := -(a.coeff 0) / (a.coeff 1)
        have ha_eq : a = Polynomial.C (a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) := by
          ext n
          rcases n with _ | _ | n
          · simp
          · simp
          · have hlt : a.natDegree < n + 2 := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
            simp
        have har : a.eval r = 0 := by
          rw [ha_eq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
          field_simp [hlc]
          ring
        exact hroot r (by rw [hab, Polynomial.eval_mul, har, zero_mul])

def phiPoly : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.X - 1

lemma phiPoly_natDegree : phiPoly.natDegree = 2 := by
  unfold phiPoly; compute_degree!

lemma phiPoly_monic : phiPoly.Monic := by
  unfold phiPoly; monicity!

lemma phiPoly_ne_zero : phiPoly ≠ 0 := phiPoly_monic.ne_zero

lemma phiPoly_eval (q : ℚ) : phiPoly.eval q = q ^ 2 - q - 1 := by
  simp [phiPoly]

lemma phiPoly_no_rat_root (q : ℚ) : phiPoly.eval q ≠ 0 := by
  rw [phiPoly_eval]
  intro h
  have h5 : IsSquare (5 : ℚ) := ⟨2 * q - 1, by linarith⟩
  have h5n : IsSquare (5 : ℕ) := Rat.isSquare_natCast_iff.mp h5
  exact (by decide : Nat.Prime 5).not_isSquare h5n

lemma phiPoly_irreducible : Irreducible phiPoly :=
  irreducible_of_natDegree_two phiPoly_natDegree phiPoly_no_rat_root

/-- The quadratic number field `ℚ(√5) = ℚ[X] / (X² - X - 1)`. -/
abbrev QSqrt5 : Type := AdjoinRoot phiPoly

instance : Fact (Irreducible phiPoly) := ⟨phiPoly_irreducible⟩

instance : Field QSqrt5 := inferInstance

instance : CharZero QSqrt5 :=
  charZero_of_injective_algebraMap (algebraMap ℚ QSqrt5).injective

/-- The golden ratio `φ ∈ QSqrt5`. -/
def phi : QSqrt5 := AdjoinRoot.root phiPoly

lemma phi_sq : phi ^ 2 = phi + 1 := by
  have h := AdjoinRoot.eval₂_root phiPoly
  have h' : phi ^ 2 - phi - 1 = 0 := by
    change Polynomial.eval₂ (AdjoinRoot.of phiPoly) phi (Polynomial.X ^ 2 - Polynomial.X - 1) = 0 at h
    simpa only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one] using h
  linear_combination h'

lemma phi_mul_sub_one : phi * (phi - 1) = 1 := by
  linear_combination phi_sq

lemma phi_ne_zero : phi ≠ 0 := by
  intro h; have := phi_mul_sub_one; rw [h, zero_mul] at this; exact zero_ne_one this

lemma phi_inv : phi⁻¹ = phi - 1 :=
  inv_eq_of_mul_eq_one_right phi_mul_sub_one

lemma qSqrt5_basis_repr (x : QSqrt5) : ∃ a b : ℚ, x = algebraMap ℚ QSqrt5 a + algebraMap ℚ QSqrt5 b * phi := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  let r := p %ₘ phiPoly
  have hdiv := Polynomial.modByMonic_add_div p phiPoly
  have hmk : AdjoinRoot.mk phiPoly p = AdjoinRoot.mk phiPoly r := by
    rw [← hdiv, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  have hdeg : r.degree < (2 : WithBot ℕ) := by
    have := Polynomial.degree_modByMonic_lt p phiPoly_monic
    rwa [Polynomial.degree_eq_natDegree phiPoly_ne_zero, phiPoly_natDegree] at this
  have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · have hgt : r.degree < ((n + 2 : ℕ) : WithBot ℕ) :=
        lt_of_lt_of_le hdeg (by exact_mod_cast (show 2 ≤ n + 2 by omega))
      rw [Polynomial.coeff_eq_zero_of_degree_lt hgt]
      simp
  refine ⟨r.coeff 0, r.coeff 1, ?_⟩
  calc AdjoinRoot.mk phiPoly p
      = AdjoinRoot.mk phiPoly (Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X) := by
          rw [hmk]; exact congrArg (AdjoinRoot.mk phiPoly) hr_eq
    _ = algebraMap ℚ QSqrt5 (r.coeff 0) + algebraMap ℚ QSqrt5 (r.coeff 1) * phi := by
          rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C]; rfl

theorem qSqrt5_fg : (⊤ : IntermediateField ℚ QSqrt5).FG := by
  refine ⟨{phi}, ?_⟩
  ext x
  simp only [IntermediateField.mem_top, iff_true]
  obtain ⟨a, b, rfl⟩ := qSqrt5_basis_repr x
  have hphi : phi ∈ IntermediateField.adjoin ℚ (({phi} : Finset QSqrt5) : Set QSqrt5) :=
    IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self phi))
  exact add_mem (IntermediateField.algebraMap_mem _ a)
    (mul_mem (IntermediateField.algebraMap_mem _ b) hphi)

/-- The ring of integers `ℤ[φ] ⊂ ℚ(√5)`. -/
def ZPhi : Subring QSqrt5 := (Algebra.adjoin ℤ ({phi} : Set QSqrt5)).toSubring

instance : Algebra.FiniteType ℤ ZPhi := by
  have h : Algebra.FiniteType ℤ (Algebra.adjoin ℤ ({phi} : Set QSqrt5)) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton phi)
  exact h

instance : IsFractionRing ZPhi QSqrt5 where
  map_units := by
    rintro ⟨x, hx⟩
    exact isUnit_iff_ne_zero.mpr (by
      intro h
      exact mem_nonZeroDivisors_iff_ne_zero.mp hx (Subtype.ext h))
  surj := by
    intro x
    obtain ⟨a, b, rfl⟩ := qSqrt5_basis_repr x
    let d : ℕ := a.den * b.den
    have hd_pos : 0 < d := Nat.mul_pos a.den_pos b.den_pos
    have hda : (d : ℚ) * a = ((a.num * (b.den : ℤ) : ℤ) : ℚ) := by
      dsimp only [d]; push_cast
      have := Rat.mul_den_eq_num a
      calc (a.den : ℚ) * (b.den : ℚ) * a = (a * (a.den : ℚ)) * (b.den : ℚ) := by ring
        _ = (a.num : ℚ) * (b.den : ℚ) := by rw [this]
    have hdb : (d : ℚ) * b = ((b.num * (a.den : ℤ) : ℤ) : ℚ) := by
      dsimp only [d]; push_cast
      have := Rat.mul_den_eq_num b
      calc (a.den : ℚ) * (b.den : ℚ) * b = (b * (b.den : ℚ)) * (a.den : ℚ) := by ring
        _ = (b.num : ℚ) * (a.den : ℚ) := by rw [this]
    have hphi_mem : phi ∈ ZPhi := Algebra.subset_adjoin (Set.mem_singleton phi)
    let numZ : ZPhi := ⟨((a.num * (b.den : ℤ) : ℤ) : QSqrt5) +
        ((b.num * (a.den : ℤ) : ℤ) : QSqrt5) * phi,
      add_mem (intCast_mem ZPhi _) (mul_mem (intCast_mem ZPhi _) hphi_mem)⟩
    let denZ : ZPhi := ⟨(d : QSqrt5), natCast_mem ZPhi d⟩
    have hden_nzd : denZ ∈ nonZeroDivisors ZPhi := by
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h
      have h' : (d : QSqrt5) = 0 := congrArg Subtype.val h
      have : (d : ℕ) = 0 := by exact_mod_cast h'
      omega
    refine ⟨(numZ, ⟨denZ, hden_nzd⟩), ?_⟩
    change (algebraMap ℚ QSqrt5 a + algebraMap ℚ QSqrt5 b * phi) * (denZ : QSqrt5) = (numZ : QSqrt5)
    dsimp only [denZ, numZ]
    have hd_map : (d : QSqrt5) = algebraMap ℚ QSqrt5 (d : ℚ) := by simp
    rw [hd_map, add_mul, mul_comm (algebraMap ℚ QSqrt5 a), ← map_mul, hda,
      mul_right_comm, mul_comm (algebraMap ℚ QSqrt5 b), ← map_mul, hdb]
    simp
  exists_of_eq := by
    intro x y h
    exact ⟨⟨1, Submonoid.one_mem _⟩, by rw [one_mul, one_mul]; exact Subtype.ext h⟩

def phiZ : ZPhi := ⟨phi, Algebra.subset_adjoin (Set.mem_singleton phi)⟩

def phiZInv : ZPhi := ⟨phi - 1, sub_mem (Algebra.subset_adjoin (Set.mem_singleton phi)) (ZPhi.one_mem)⟩

lemma phiZ_sq : phiZ ^ 2 = phiZ + 1 := Subtype.ext phi_sq

lemma phiZ_mul_inv : phiZ * phiZInv = 1 := Subtype.ext phi_mul_sub_one

lemma phiZInv_mul : phiZInv * phiZ = 1 := by rw [mul_comm]; exact phiZ_mul_inv

def phiUnit : ZPhiˣ := ⟨phiZ, phiZInv, phiZ_mul_inv, phiZInv_mul⟩

lemma coe_phiUnit : (phiUnit : ZPhi) = phiZ := rfl
lemma coe_phiUnit_inv : ((phiUnit⁻¹ : ZPhiˣ) : ZPhi) = phiZInv := rfl

lemma binet_zPhi : ∀ n : ℕ,
    (phiZ : ZPhi) ^ n - (-phiZInv) ^ n = (2 * phiZ - 1) * (Nat.fib n : ZPhi)
  | 0 => by simp
  | 1 => by
      simp only [pow_one, Nat.fib_one, Nat.cast_one, mul_one]
      apply Subtype.ext
      change phi - -(phi - 1) = 2 * phi - 1
      ring
  | n + 2 => by
      have ih1 := binet_zPhi (n + 1)
      have ih2 := binet_zPhi n
      have hstep1 : phiZ ^ (n + 2) = phiZ ^ (n + 1) + phiZ ^ n := by
        calc phiZ ^ (n + 2) = phiZ ^ n * phiZ ^ 2 := by ring
          _ = phiZ ^ n * (phiZ + 1) := by rw [phiZ_sq]
          _ = phiZ ^ (n + 1) + phiZ ^ n := by ring
      have hstep2 : (-phiZInv) ^ (n + 2) = (-phiZInv) ^ (n + 1) + (-phiZInv) ^ n := by
        have hsq : (-phiZInv) ^ 2 = (-phiZInv) + 1 := by
          apply Subtype.ext
          change (-(phi - 1)) ^ 2 = -(phi - 1) + 1
          linear_combination phi_sq
        calc (-phiZInv) ^ (n + 2) = (-phiZInv) ^ n * (-phiZInv) ^ 2 := by ring
          _ = (-phiZInv) ^ n * ((-phiZInv) + 1) := by rw [hsq]
          _ = (-phiZInv) ^ (n + 1) + (-phiZInv) ^ n := by ring
      rw [Nat.fib_add_two, Nat.cast_add, hstep1, hstep2]
      linear_combination ih1 + ih2

lemma two_phiZ_sub_one_sq : (2 * phiZ - 1) ^ 2 = (5 : ZPhi) := by
  linear_combination 4 * phiZ_sq

lemma binet_product_opp_zPhi {i j k C : ℕ} {s : ℤ}
    (hij : i ≤ j) (hpar : (i + j) % 2 = 1) (hs : s = (-1 : ℤ) ^ i)
    (heq : k ^ 2 + C = Nat.fib i * Nat.fib j) :
    5 * (k : ZPhi) ^ 2 - (phiZ ^ (i + j)) + (phiZInv ^ (i + j)) +
      (s : ZPhi) * (phiZ ^ (j - i) - phiZInv ^ (j - i)) + 5 * (C : ZPhi) = 0 := by
  have h5 : (5 : ZPhi) * ((Nat.fib i : ZPhi) * (Nat.fib j : ZPhi)) =
      (phiZ ^ i - (-phiZInv) ^ i) * (phiZ ^ j - (-phiZInv) ^ j) := by
    rw [binet_zPhi i, binet_zPhi j]
    calc (5 : ZPhi) * ((Nat.fib i : ZPhi) * (Nat.fib j : ZPhi))
        = (2 * phiZ - 1) ^ 2 * ((Nat.fib i : ZPhi) * (Nat.fib j : ZPhi)) := by
            rw [two_phiZ_sub_one_sq]
      _ = ((2 * phiZ - 1) * (Nat.fib i : ZPhi)) * ((2 * phiZ - 1) * (Nat.fib j : ZPhi)) := by ring
  have hneg_pow (m : ℕ) : (-phiZInv) ^ m = ((-1 : ZPhi) ^ m) * phiZInv ^ m := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hprod_unit (m : ℕ) : phiZ ^ m * phiZInv ^ m = 1 := by
    rw [← mul_pow, phiZ_mul_inv, one_pow]
  have h_ij_odd : (-1 : ZPhi) ^ (i + j) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hpar)
  have h_j_split : phiZ ^ j = phiZ ^ i * phiZ ^ (j - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hij]
  have h_j_inv_split : phiZInv ^ j = phiZInv ^ i * phiZInv ^ (j - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hij]
  have h_s_cast : (s : ZPhi) = (-1 : ZPhi) ^ i := by
    rw [hs]; push_cast; rfl
  have h_pow_j : (-1 : ZPhi) ^ j = -((-1 : ZPhi) ^ i) := by
    have h1 : (-1 : ZPhi) ^ i * (-1 : ZPhi) ^ j = -1 := by rw [← pow_add, h_ij_odd]
    have h2 : (-1 : ZPhi) ^ i * (-1 : ZPhi) ^ i = 1 := by
      rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination ((-1 : ZPhi) ^ i) * h1 - ((-1 : ZPhi) ^ j) * h2
  have h5_exp : (5 : ZPhi) * ((Nat.fib i : ZPhi) * (Nat.fib j : ZPhi)) =
      phiZ ^ (i + j) - phiZInv ^ (i + j) - (s : ZPhi) * (phiZ ^ (j - i) - phiZInv ^ (j - i)) := by
    rw [h5, hneg_pow i, hneg_pow j, h_s_cast]
    have h1 : phiZ ^ i * phiZ ^ j = phiZ ^ (i + j) := (pow_add phiZ i j).symm
    have h2 : phiZInv ^ i * phiZInv ^ j = phiZInv ^ (i + j) := (pow_add phiZInv i j).symm
    have h3 : phiZ ^ i * phiZInv ^ j = phiZInv ^ (j - i) := by
      rw [h_j_inv_split, ← mul_assoc, hprod_unit i, one_mul]
    have h4 : phiZInv ^ i * phiZ ^ j = phiZ ^ (j - i) := by
      rw [h_j_split, ← mul_assoc, mul_comm (phiZInv ^ i), hprod_unit i, one_mul]
    have h_m1 : (-1 : ZPhi) ^ i * (-1 : ZPhi) ^ j = -1 := by rw [← pow_add, h_ij_odd]
    calc (phiZ ^ i - (-1 : ZPhi) ^ i * phiZInv ^ i) * (phiZ ^ j - (-1 : ZPhi) ^ j * phiZInv ^ j)
        = (phiZ ^ i * phiZ ^ j) - (-1 : ZPhi) ^ j * (phiZ ^ i * phiZInv ^ j)
          - (-1 : ZPhi) ^ i * (phiZInv ^ i * phiZ ^ j)
          + ((-1 : ZPhi) ^ i * (-1 : ZPhi) ^ j) * (phiZInv ^ i * phiZInv ^ j) := by ring
      _ = phiZ ^ (i + j) - (-((-1 : ZPhi) ^ i)) * phiZInv ^ (j - i)
          - (-1 : ZPhi) ^ i * phiZ ^ (j - i) + (-1) * phiZInv ^ (i + j) := by
          rw [h1, h2, h3, h4, h_m1, h_pow_j]
      _ = phiZ ^ (i + j) - phiZInv ^ (i + j) - (-1 : ZPhi) ^ i * (phiZ ^ (j - i) - phiZInv ^ (j - i)) := by ring
  have heqZ : (k : ZPhi) ^ 2 + (C : ZPhi) = (Nat.fib i : ZPhi) * (Nat.fib j : ZPhi) := by
    exact_mod_cast heq
  linear_combination 5 * heqZ + h5_exp

/-! ## Section 2 · The Affine Log-K3 Coordinate Ring `K3Ring B C s` -/

def k3Poly1 (B : Type*) [CommRing B] : MvPolynomial (Fin 5) B :=
  MvPolynomial.X 1 * MvPolynomial.X 2 - 1

def k3Poly2 (B : Type*) [CommRing B] : MvPolynomial (Fin 5) B :=
  MvPolynomial.X 3 * MvPolynomial.X 4 - 1

def k3Poly3 (B : Type*) [CommRing B] (C : ℕ) (s : ℤ) : MvPolynomial (Fin 5) B :=
  5 * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 + MvPolynomial.X 2 +
    (s : MvPolynomial (Fin 5) B) * (MvPolynomial.X 3 - MvPolynomial.X 4) +
    5 * (C : MvPolynomial (Fin 5) B)

def k3Ideal (B : Type*) [CommRing B] (C : ℕ) (s : ℤ) : Ideal (MvPolynomial (Fin 5) B) :=
  Ideal.span {k3Poly1 B, k3Poly2 B, k3Poly3 B C s}

/-- Affine coordinate ring of `S_{C, s, -1}^\circ` over `B`. -/
abbrev K3Ring (B : Type*) [CommRing B] (C : ℕ) (s : ℤ) : Type _ :=
  MvPolynomial (Fin 5) B ⧸ k3Ideal B C s

section K3RingAPI

variable {B : Type*} [CommRing B] {C : ℕ} {s : ℤ}

def kCoord : K3Ring B C s := Ideal.Quotient.mk _ (MvPolynomial.X 0)
def uCoord : K3Ring B C s := Ideal.Quotient.mk _ (MvPolynomial.X 1)
def uInvCoord : K3Ring B C s := Ideal.Quotient.mk _ (MvPolynomial.X 2)
def vCoord : K3Ring B C s := Ideal.Quotient.mk _ (MvPolynomial.X 3)
def vInvCoord : K3Ring B C s := Ideal.Quotient.mk _ (MvPolynomial.X 4)

lemma uCoord_mul_uInvCoord : (uCoord : K3Ring B C s) * uInvCoord = 1 := by
  have h : k3Poly1 B ∈ k3Ideal B C s := Ideal.subset_span (by simp)
  have h0 : Ideal.Quotient.mk (k3Ideal B C s) (k3Poly1 B) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr h
  simp only [k3Poly1, map_sub, map_mul, map_one] at h0
  exact sub_eq_zero.mp h0

lemma vCoord_mul_vInvCoord : (vCoord : K3Ring B C s) * vInvCoord = 1 := by
  have h : k3Poly2 B ∈ k3Ideal B C s := Ideal.subset_span (by simp)
  have h0 : Ideal.Quotient.mk (k3Ideal B C s) (k3Poly2 B) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr h
  simp only [k3Poly2, map_sub, map_mul, map_one] at h0
  exact sub_eq_zero.mp h0

lemma k3Ring_eq :
    5 * (kCoord : K3Ring B C s) ^ 2 - uCoord + uInvCoord +
      (s : K3Ring B C s) * (vCoord - vInvCoord) + 5 * (C : K3Ring B C s) = 0 := by
  have h : k3Poly3 B C s ∈ k3Ideal B C s := Ideal.subset_span (by simp)
  have h0 : Ideal.Quotient.mk (k3Ideal B C s) (k3Poly3 B C s) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr h
  simpa only [k3Poly3, kCoord, uCoord, uInvCoord, vCoord, vInvCoord,
    map_add, map_sub, map_mul, map_pow, map_ofNat, map_intCast, map_natCast] using h0

lemma isUnit_uCoord : IsUnit (uCoord : K3Ring B C s) :=
  isUnit_iff_exists_inv.mpr ⟨uInvCoord, uCoord_mul_uInvCoord⟩

lemma isUnit_vCoord : IsUnit (vCoord : K3Ring B C s) :=
  isUnit_iff_exists_inv.mpr ⟨vInvCoord, vCoord_mul_vInvCoord⟩

instance : Algebra.FiniteType B (K3Ring B C s) :=
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ B (k3Ideal B C s))
    Ideal.Quotient.mk_surjective

instance : Algebra.FinitePresentation B (K3Ring B C s) := by
  classical
  have hfg : (k3Ideal B C s).FG :=
    ⟨{k3Poly1 B, k3Poly2 B, k3Poly3 B C s}, by simp [k3Ideal]⟩
  exact Algebra.FinitePresentation.quotient (R := B) (A := MvPolynomial (Fin 5) B)
    (I := k3Ideal B C s) hfg

/-- Universal property of `K3Ring B C s`: any 5 elements of a `B`-algebra `T`
satisfying the 3 defining relations determine a `B`-algebra homomorphism. -/
def k3Eval {T : Type*} [CommRing T] [Algebra B T]
    (k₀ u₀ u₀' v₀ v₀' : T)
    (h1 : u₀ * u₀' = 1) (h2 : v₀ * v₀' = 1)
    (h3 : 5 * k₀ ^ 2 - u₀ + u₀' + (s : T) * (v₀ - v₀') + 5 * (C : T) = 0) :
    K3Ring B C s →ₐ[B] T :=
  Ideal.Quotient.liftₐ (k3Ideal B C s)
    (MvPolynomial.aeval ![k₀, u₀, u₀', v₀, v₀'])
    (by
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro q (rfl | rfl | rfl)
        · simp [k3Poly1, h1]
        · simp [k3Poly2, h2]
        · simp [k3Poly3, h3]
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro a x _ hx; simp [hx])

@[simp] lemma k3Eval_k {T : Type*} [CommRing T] [Algebra B T]
    {k₀ u₀ u₀' v₀ v₀' : T} {h1 h2 h3} :
    k3Eval (B := B) (C := C) (s := s) k₀ u₀ u₀' v₀ v₀' h1 h2 h3 kCoord = k₀ := by
  change (MvPolynomial.aeval ![k₀, u₀, u₀', v₀, v₀']) (MvPolynomial.X 0) = k₀; simp

@[simp] lemma k3Eval_u {T : Type*} [CommRing T] [Algebra B T]
    {k₀ u₀ u₀' v₀ v₀' : T} {h1 h2 h3} :
    k3Eval (B := B) (C := C) (s := s) k₀ u₀ u₀' v₀ v₀' h1 h2 h3 uCoord = u₀ := by
  change (MvPolynomial.aeval ![k₀, u₀, u₀', v₀, v₀']) (MvPolynomial.X 1) = u₀; simp

@[simp] lemma k3Eval_uInv {T : Type*} [CommRing T] [Algebra B T]
    {k₀ u₀ u₀' v₀ v₀' : T} {h1 h2 h3} :
    k3Eval (B := B) (C := C) (s := s) k₀ u₀ u₀' v₀ v₀' h1 h2 h3 uInvCoord = u₀' := by
  change (MvPolynomial.aeval ![k₀, u₀, u₀', v₀, v₀']) (MvPolynomial.X 2) = u₀'; simp

@[simp] lemma k3Eval_v {T : Type*} [CommRing T] [Algebra B T]
    {k₀ u₀ u₀' v₀ v₀' : T} {h1 h2 h3} :
    k3Eval (B := B) (C := C) (s := s) k₀ u₀ u₀' v₀ v₀' h1 h2 h3 vCoord = v₀ := by
  change (MvPolynomial.aeval ![k₀, u₀, u₀', v₀, v₀']) (MvPolynomial.X 3) = v₀; simp

@[simp] lemma k3Eval_vInv {T : Type*} [CommRing T] [Algebra B T]
    {k₀ u₀ u₀' v₀ v₀' : T} {h1 h2 h3} :
    k3Eval (B := B) (C := C) (s := s) k₀ u₀ u₀' v₀ v₀' h1 h2 h3 vInvCoord = v₀' := by
  change (MvPolynomial.aeval ![k₀, u₀, u₀', v₀, v₀']) (MvPolynomial.X 4) = v₀'; simp

/-- Two `B`-algebra homomorphisms from `K3Ring B C s` agree if they agree on all 5 coordinates. -/
lemma k3AlgHom_ext {T : Type*} [CommRing T] [Algebra B T]
    {f g : K3Ring B C s →ₐ[B] T}
    (hk : f kCoord = g kCoord) (hu : f uCoord = g uCoord)
    (hu' : f uInvCoord = g uInvCoord) (hv : f vCoord = g vCoord)
    (hv' : f vInvCoord = g vInvCoord) : f = g := by
  apply Ideal.Quotient.algHom_ext B
  apply MvPolynomial.algHom_ext
  intro idx
  fin_cases idx
  · exact hk
  · exact hu
  · exact hu'
  · exact hv
  · exact hv'

/-- Canonical `ZPhi`-point of `K3Ring ZPhi C s` associated to an opposite-parity solution
`k² + C = F_i * F_j`. -/
def k3SolHom {i j k C : ℕ} {s : ℤ}
    (hij : i ≤ j) (hpar : (i + j) % 2 = 1) (hs : s = (-1 : ℤ) ^ i)
    (heq : k ^ 2 + C = Nat.fib i * Nat.fib j) :
    K3Ring ZPhi C s →ₐ[ZPhi] ZPhi :=
  k3Eval (k : ZPhi) (phiZ ^ (i + j)) (phiZInv ^ (i + j)) (phiZ ^ (j - i)) (phiZInv ^ (j - i))
    (by rw [← mul_pow, phiZ_mul_inv, one_pow])
    (by rw [← mul_pow, phiZ_mul_inv, one_pow])
    (binet_product_opp_zPhi hij hpar hs heq)

end K3RingAPI

/-! ### Base change for `K3Ring` -/

/-- Canonical ring map `K3Ring R C s →+* K3Ring S C s` induced by `f : R →+* S`. -/
def k3RingMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (C : ℕ) (s : ℤ) :
    K3Ring R C s →+* K3Ring S C s :=
  Ideal.Quotient.lift (k3Ideal R C s)
    ((Ideal.Quotient.mk (k3Ideal S C s)).comp (MvPolynomial.map f))
    (by
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro q (rfl | rfl | rfl)
        · simp only [RingHom.comp_apply, k3Poly1, map_sub, map_mul, map_one, MvPolynomial.map_X]
          exact sub_eq_zero.mpr uCoord_mul_uInvCoord
        · simp only [RingHom.comp_apply, k3Poly2, map_sub, map_mul, map_one, MvPolynomial.map_X]
          exact sub_eq_zero.mpr vCoord_mul_vInvCoord
        · simp only [RingHom.comp_apply, k3Poly3, map_add, map_sub, map_mul, map_pow,
            map_ofNat, map_intCast, map_natCast, MvPolynomial.map_X]
          exact k3Ring_eq
      · simp only [map_zero]
      · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
      · intro a x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero])

@[simp] lemma k3RingMap_k {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (C : ℕ) (s : ℤ) :
    k3RingMap f C s kCoord = kCoord := by
  simp [k3RingMap, kCoord]

@[simp] lemma k3RingMap_u {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (C : ℕ) (s : ℤ) :
    k3RingMap f C s uCoord = uCoord := by
  simp [k3RingMap, uCoord]

@[simp] lemma k3RingMap_uInv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (C : ℕ) (s : ℤ) :
    k3RingMap f C s uInvCoord = uInvCoord := by
  simp [k3RingMap, uInvCoord]

@[simp] lemma k3RingMap_v {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (C : ℕ) (s : ℤ) :
    k3RingMap f C s vCoord = vCoord := by
  simp [k3RingMap, vCoord]

@[simp] lemma k3RingMap_vInv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (C : ℕ) (s : ℤ) :
    k3RingMap f C s vInvCoord = vInvCoord := by
  simp [k3RingMap, vInvCoord]

/-- Base change `S ⊗[R] K3Ring R C s ≃ₐ[S] K3Ring S C s` for any `R`-algebra `S`. -/
def k3RingTensorEquiv {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (C : ℕ) (s : ℤ) :
    (S ⊗[R] K3Ring R C s) ≃ₐ[S] K3Ring S C s := by
  let gR : K3Ring R C s →ₐ[R] K3Ring S C s :=
    { toRingHom := k3RingMap (algebraMap R S) C s
      commutes' := fun r => by
        show k3RingMap (algebraMap R S) C s (Ideal.Quotient.mk _ (MvPolynomial.C r)) =
          Ideal.Quotient.mk _ (MvPolynomial.C (algebraMap R S r))
        simp [k3RingMap, MvPolynomial.map_C] }
  let toFunAlg : (S ⊗[R] K3Ring R C s) →ₐ[S] K3Ring S C s :=
    Algebra.TensorProduct.lift (Algebra.ofId S (K3Ring S C s)) gR (fun _ _ => mul_comm _ _)
  let mkTHom : K3Ring R C s →+* (S ⊗[R] K3Ring R C s) :=
    (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := K3Ring R C s)).toRingHom
  let invFunAlg : K3Ring S C s →ₐ[S] (S ⊗[R] K3Ring R C s) :=
    k3Eval (B := S) (C := C) (s := s)
      (mkTHom kCoord) (mkTHom uCoord) (mkTHom uInvCoord) (mkTHom vCoord) (mkTHom vInvCoord)
      (by rw [← map_mul, uCoord_mul_uInvCoord, map_one])
      (by rw [← map_mul, vCoord_mul_vInvCoord, map_one])
      (by
        have h := congrArg mkTHom (k3Ring_eq (B := R) (C := C) (s := s))
        simpa only [map_zero, map_add, map_sub, map_mul, map_pow, map_ofNat, map_intCast, map_natCast] using h)
  have hto_tmul : ∀ y : K3Ring R C s, toFunAlg ((1 : S) ⊗ₜ[R] y) = k3RingMap (algebraMap R S) C s y := by
    intro y
    exact (Algebra.TensorProduct.lift_tmul (Algebra.ofId S (K3Ring S C s)) gR
      (fun _ _ => mul_comm _ _) 1 y).trans (by simp [gR])
  refine AlgEquiv.ofAlgHom toFunAlg invFunAlg ?_ ?_
  · apply k3AlgHom_ext
    · change toFunAlg (invFunAlg kCoord) = kCoord
      rw [show invFunAlg kCoord = (1 : S) ⊗ₜ[R] kCoord from k3Eval_k, hto_tmul, k3RingMap_k]
    · change toFunAlg (invFunAlg uCoord) = uCoord
      rw [show invFunAlg uCoord = (1 : S) ⊗ₜ[R] uCoord from k3Eval_u, hto_tmul, k3RingMap_u]
    · change toFunAlg (invFunAlg uInvCoord) = uInvCoord
      rw [show invFunAlg uInvCoord = (1 : S) ⊗ₜ[R] uInvCoord from k3Eval_uInv, hto_tmul, k3RingMap_uInv]
    · change toFunAlg (invFunAlg vCoord) = vCoord
      rw [show invFunAlg vCoord = (1 : S) ⊗ₜ[R] vCoord from k3Eval_v, hto_tmul, k3RingMap_v]
    · change toFunAlg (invFunAlg vInvCoord) = vInvCoord
      rw [show invFunAlg vInvCoord = (1 : S) ⊗ₜ[R] vInvCoord from k3Eval_vInv, hto_tmul, k3RingMap_vInv]
  · apply Algebra.TensorProduct.ext'
    intro x y
    change invFunAlg (toFunAlg (x ⊗ₜ[R] y)) = x ⊗ₜ[R] y
    have hxy : x ⊗ₜ[R] y = x • ((1 : S) ⊗ₜ[R] y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hxy, map_smul, map_smul, hto_tmul]
    congr 1
    change invFunAlg (k3RingMap (algebraMap R S) C s y) = mkTHom y
    have hcomp : (invFunAlg.toRingHom.comp (k3RingMap (algebraMap R S) C s)) = mkTHom := by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, k3RingMap,
          Ideal.Quotient.lift_mk, MvPolynomial.map_C]
        have h1 : Ideal.Quotient.mk (k3Ideal S C s) (MvPolynomial.C (algebraMap R S r)) =
            algebraMap S (K3Ring S C s) (algebraMap R S r) := rfl
        have h2 : Ideal.Quotient.mk (k3Ideal R C s) (MvPolynomial.C r) =
            algebraMap R (K3Ring R C s) r := rfl
        rw [h1, h2, AlgHom.commutes]
        change (algebraMap R S r) ⊗ₜ[R] (1 : K3Ring R C s) = (1 : S) ⊗ₜ[R] (algebraMap R (K3Ring R C s) r)
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
      · intro idx
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        fin_cases idx
        · exact (congrArg invFunAlg (k3RingMap_k (algebraMap R S) C s)).trans k3Eval_k
        · exact (congrArg invFunAlg (k3RingMap_u (algebraMap R S) C s)).trans k3Eval_u
        · exact (congrArg invFunAlg (k3RingMap_uInv (algebraMap R S) C s)).trans k3Eval_uInv
        · exact (congrArg invFunAlg (k3RingMap_v (algebraMap R S) C s)).trans k3Eval_v
        · exact (congrArg invFunAlg (k3RingMap_vInv (algebraMap R S) C s)).trans k3Eval_vInv
    exact RingHom.congr_fun hcomp y

/-! ## Section 3 · `K3Ring K C s` Is an Integral Domain Over Every Field `K` of Char `0` -/

section DomainProof

variable {K : Type*} [Field K] [CharZero K]

private abbrev Poly2 (K : Type*) [CommRing K] := MvPolynomial (Fin 2) K

private abbrev Laurent2 (K : Type*) [CommRing K] :=
  Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : Poly2 K)

omit [CharZero K] in
private lemma x0_mul_x1_ne_zero : (MvPolynomial.X 0 * MvPolynomial.X 1 : Poly2 K) ≠ 0 :=
  mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)

omit [CharZero K] in
private lemma x0_mul_x1_mem_nzd :
    (MvPolynomial.X 0 * MvPolynomial.X 1 : Poly2 K) ∈ nonZeroDivisors (Poly2 K) :=
  mem_nonZeroDivisors_of_ne_zero x0_mul_x1_ne_zero

private instance : IsDomain (Laurent2 K) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (R := Poly2 K) (S := Laurent2 K)
    (Submonoid.powers_le.mpr (x0_mul_x1_mem_nzd (K := K)))

private def laurentU : Laurent2 K := algebraMap (Poly2 K) (Laurent2 K) (MvPolynomial.X 0)
private def laurentV : Laurent2 K := algebraMap (Poly2 K) (Laurent2 K) (MvPolynomial.X 1)

omit [CharZero K] in
private lemma isUnit_laurentU : IsUnit (laurentU (K := K)) := by
  have hu : IsUnit (algebraMap (Poly2 K) (Laurent2 K) (MvPolynomial.X 0 * MvPolynomial.X 1)) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

omit [CharZero K] in
private lemma isUnit_laurentV : IsUnit (laurentV (K := K)) := by
  have hu : IsUnit (algebraMap (Poly2 K) (Laurent2 K) (MvPolynomial.X 0 * MvPolynomial.X 1)) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at hu
  exact isUnit_of_mul_isUnit_right hu

private def laurentUInv : Laurent2 K := ((isUnit_laurentU (K := K)).unit⁻¹ : (Laurent2 K)ˣ)
private def laurentVInv : Laurent2 K := ((isUnit_laurentV (K := K)).unit⁻¹ : (Laurent2 K)ˣ)

omit [CharZero K] in
private lemma laurentU_mul_inv : (laurentU (K := K)) * laurentUInv = 1 :=
  (isUnit_laurentU (K := K)).mul_val_inv

omit [CharZero K] in
private lemma laurentV_mul_inv : (laurentV (K := K)) * laurentVInv = 1 :=
  (isUnit_laurentV (K := K)).mul_val_inv

private def k3Rhs (C : ℕ) (s : ℤ) : Laurent2 K :=
  algebraMap (Poly2 K) (Laurent2 K) (MvPolynomial.C (5 : K)⁻¹) *
    (laurentU - laurentUInv - (s : Laurent2 K) * (laurentV - laurentVInv) - 5 * (C : Laurent2 K))

private lemma five_mul_k3Rhs (C : ℕ) (s : ℤ) :
    (5 : Laurent2 K) * k3Rhs (K := K) C s =
      laurentU - laurentUInv - (s : Laurent2 K) * (laurentV - laurentVInv) - 5 * (C : Laurent2 K) := by
  dsimp only [k3Rhs]
  rw [← mul_assoc]
  have h5 : (5 : Laurent2 K) * algebraMap (Poly2 K) (Laurent2 K) (MvPolynomial.C (5 : K)⁻¹) = 1 := by
    have h5' : (5 : Laurent2 K) = algebraMap (Poly2 K) (Laurent2 K) (MvPolynomial.C (5 : K)) := by
      rw [map_ofNat, map_ofNat]
    rw [h5', ← map_mul, ← map_mul, mul_inv_cancel₀ (by norm_num : (5 : K) ≠ 0), map_one, map_one]
  rw [h5, one_mul]

/-- Map `K3Ring K C s ≃+* Polynomial (Laurent2 K) ⧸ (X² - k3Rhs)`. -/
private def k3RingEquivQuad (C : ℕ) (s : ℤ) :
    K3Ring K C s ≃+* (Polynomial (Laurent2 K) ⧸
      Ideal.span {Polynomial.X ^ 2 - Polynomial.C (k3Rhs (K := K) C s)}) := by
  let Q := Polynomial (Laurent2 K) ⧸ Ideal.span {Polynomial.X ^ 2 - Polynomial.C (k3Rhs (K := K) C s)}
  let mkQ : Polynomial (Laurent2 K) →+* Q := Ideal.Quotient.mk _
  let cQ : Laurent2 K →+* Q := mkQ.comp Polynomial.C
  let kToL : K →+* Laurent2 K := (algebraMap (Poly2 K) (Laurent2 K)).comp MvPolynomial.C
  letI : Algebra K Q := @RingHom.toAlgebra K Q _ _ (cQ.comp kToL)
  have hq_rel : (mkQ Polynomial.X) ^ 2 = cQ (k3Rhs (K := K) C s) := by
    have hmem : Polynomial.X ^ 2 - Polynomial.C (k3Rhs (K := K) C s) ∈
        Ideal.span {Polynomial.X ^ 2 - Polynomial.C (k3Rhs (K := K) C s)} :=
      Ideal.subset_span (Set.mem_singleton _)
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simpa only [map_sub, map_pow] using sub_eq_zero.mp h0
  have h5_rel : 5 * (mkQ Polynomial.X) ^ 2 - cQ laurentU + cQ laurentUInv +
      (s : Q) * (cQ laurentV - cQ laurentVInv) + 5 * (C : Q) = 0 := by
    rw [hq_rel]
    have hc5 := congrArg cQ (five_mul_k3Rhs (K := K) C s)
    simp only [map_mul, map_sub, map_ofNat, map_intCast, map_natCast] at hc5
    linear_combination hc5
  let toQ : K3Ring K C s →+* Q :=
    (k3Eval (B := K) (C := C) (s := s) (mkQ Polynomial.X) (cQ laurentU) (cQ laurentUInv)
      (cQ laurentV) (cQ laurentVInv)
      (by rw [← map_mul, laurentU_mul_inv, map_one])
      (by rw [← map_mul, laurentV_mul_inv, map_one])
      h5_rel).toRingHom
  let poly2ToK3 : Poly2 K →+* K3Ring K C s :=
    (MvPolynomial.aeval ![uCoord, vCoord] : Poly2 K →ₐ[K] K3Ring K C s).toRingHom
  have h_unit_uv : IsUnit (poly2ToK3 (MvPolynomial.X 0 * MvPolynomial.X 1)) := by
    simp only [poly2ToK3, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact isUnit_uCoord.mul isUnit_vCoord
  let laurentToK3 : Laurent2 K →+* K3Ring K C s :=
    IsLocalization.Away.lift (MvPolynomial.X 0 * MvPolynomial.X 1) h_unit_uv
  have hlaurent_u : laurentToK3 laurentU = uCoord := by
    simp [laurentToK3, laurentU, poly2ToK3]
  have hlaurent_v : laurentToK3 laurentV = vCoord := by
    simp [laurentToK3, laurentV, poly2ToK3]
  have hlaurent_uInv : laurentToK3 laurentUInv = uInvCoord := by
    have h1 : (uCoord : K3Ring K C s) * laurentToK3 laurentUInv = 1 := by
      rw [← hlaurent_u, ← map_mul, laurentU_mul_inv, map_one]
    calc laurentToK3 laurentUInv = 1 * laurentToK3 laurentUInv := (one_mul _).symm
      _ = (uInvCoord * uCoord) * laurentToK3 laurentUInv := by rw [mul_comm uInvCoord, uCoord_mul_uInvCoord]
      _ = uInvCoord * (uCoord * laurentToK3 laurentUInv) := mul_assoc _ _ _
      _ = uInvCoord := by rw [h1, mul_one]
  have hlaurent_vInv : laurentToK3 laurentVInv = vInvCoord := by
    have h1 : (vCoord : K3Ring K C s) * laurentToK3 laurentVInv = 1 := by
      rw [← hlaurent_v, ← map_mul, laurentV_mul_inv, map_one]
    calc laurentToK3 laurentVInv = 1 * laurentToK3 laurentVInv := (one_mul _).symm
      _ = (vInvCoord * vCoord) * laurentToK3 laurentVInv := by rw [mul_comm vInvCoord, vCoord_mul_vInvCoord]
      _ = vInvCoord * (vCoord * laurentToK3 laurentVInv) := mul_assoc _ _ _
      _ = vInvCoord := by rw [h1, mul_one]
  let fromPoly : Polynomial (Laurent2 K) →+* K3Ring K C s :=
    Polynomial.eval₂RingHom laurentToK3 kCoord
  have h5_unit_K3 : IsUnit (5 : K3Ring K C s) := by
    have : (5 : K3Ring K C s) = algebraMap K (K3Ring K C s) 5 := (map_ofNat _ 5).symm
    rw [this]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (5 : K) ≠ 0)).map _
  have hfromPoly_rel : fromPoly (Polynomial.X ^ 2 - Polynomial.C (k3Rhs (K := K) C s)) = 0 := by
    have hX : fromPoly Polynomial.X = kCoord := Polynomial.eval₂_X _ _
    have hC : fromPoly (Polynomial.C (k3Rhs (K := K) C s)) = laurentToK3 (k3Rhs (K := K) C s) :=
      Polynomial.eval₂_C _ _
    rw [map_sub, map_pow, hX, hC]
    apply h5_unit_K3.mul_left_cancel
    rw [mul_zero, mul_sub]
    have hm := congrArg laurentToK3 (five_mul_k3Rhs (K := K) C s)
    simp only [map_mul, map_sub, map_ofNat, map_intCast, map_natCast,
      hlaurent_u, hlaurent_uInv, hlaurent_v, hlaurent_vInv] at hm
    rw [hm]
    linear_combination k3Ring_eq (B := K) (C := C) (s := s)
  let fromQ : Q →+* K3Ring K C s :=
    Ideal.Quotient.lift _ fromPoly (by
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro q rfl; exact hfromPoly_rel
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro a x _ hx; simp [hx])
  have hfromQ_mk : ∀ p : Polynomial (Laurent2 K), fromQ (mkQ p) = fromPoly p :=
    fun p => Ideal.Quotient.lift_mk _ _ _
  have hleft : fromQ.comp toQ = RingHom.id (K3Ring K C s) := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change fromQ (toQ (algebraMap K (K3Ring K C s) r)) = algebraMap K (K3Ring K C s) r
      simp only [toQ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
      change fromQ (mkQ (Polynomial.C (kToL r))) = algebraMap K (K3Ring K C s) r
      rw [hfromQ_mk]
      change Polynomial.eval₂ laurentToK3 kCoord (Polynomial.C (kToL r)) = _
      rw [Polynomial.eval₂_C]
      simp only [kToL, RingHom.comp_apply, laurentToK3, IsLocalization.Away.lift_eq,
        poly2ToK3, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
    · intro idx
      fin_cases idx
      · change fromQ (toQ kCoord) = kCoord
        rw [show toQ kCoord = mkQ Polynomial.X from k3Eval_k, hfromQ_mk]; exact Polynomial.eval₂_X _ _
      · change fromQ (toQ uCoord) = uCoord
        rw [show toQ uCoord = mkQ (Polynomial.C laurentU) from k3Eval_u, hfromQ_mk]
        exact (Polynomial.eval₂_C _ _).trans hlaurent_u
      · change fromQ (toQ uInvCoord) = uInvCoord
        rw [show toQ uInvCoord = mkQ (Polynomial.C laurentUInv) from k3Eval_uInv, hfromQ_mk]
        exact (Polynomial.eval₂_C _ _).trans hlaurent_uInv
      · change fromQ (toQ vCoord) = vCoord
        rw [show toQ vCoord = mkQ (Polynomial.C laurentV) from k3Eval_v, hfromQ_mk]
        exact (Polynomial.eval₂_C _ _).trans hlaurent_v
      · change fromQ (toQ vInvCoord) = vInvCoord
        rw [show toQ vInvCoord = mkQ (Polynomial.C laurentVInv) from k3Eval_vInv, hfromQ_mk]
        exact (Polynomial.eval₂_C _ _).trans hlaurent_vInv
  have hright : toQ.comp fromQ = RingHom.id Q := by
    apply Ideal.Quotient.ringHom_ext
    apply Polynomial.ringHom_ext'
    · apply IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 : Poly2 K))
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply]
        change toQ (fromQ (mkQ (Polynomial.C (kToL r)))) = cQ (kToL r)
        rw [hfromQ_mk]
        change toQ (Polynomial.eval₂ laurentToK3 kCoord (Polynomial.C (kToL r))) = _
        rw [Polynomial.eval₂_C]
        simp only [kToL, RingHom.comp_apply, laurentToK3, IsLocalization.Away.lift_eq,
          poly2ToK3, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
        exact (k3Eval (B := K) (C := C) (s := s) (mkQ Polynomial.X) (cQ laurentU) (cQ laurentUInv)
          (cQ laurentV) (cQ laurentVInv) _ _ _).commutes r
      · intro idx
        simp only [RingHom.comp_apply]
        fin_cases idx
        · change toQ (fromQ (mkQ (Polynomial.C laurentU))) = cQ laurentU
          rw [hfromQ_mk]; change toQ (Polynomial.eval₂ laurentToK3 kCoord (Polynomial.C laurentU)) = _
          rw [Polynomial.eval₂_C, hlaurent_u]; exact k3Eval_u
        · change toQ (fromQ (mkQ (Polynomial.C laurentV))) = cQ laurentV
          rw [hfromQ_mk]; change toQ (Polynomial.eval₂ laurentToK3 kCoord (Polynomial.C laurentV)) = _
          rw [Polynomial.eval₂_C, hlaurent_v]; exact k3Eval_v
    · simp only [RingHom.comp_apply]
      change toQ (fromQ (mkQ Polynomial.X)) = mkQ Polynomial.X
      rw [hfromQ_mk]; change toQ (Polynomial.eval₂ laurentToK3 kCoord Polynomial.X) = _
      rw [Polynomial.eval₂_X]; exact k3Eval_k
  exact
    { toFun := toQ
      invFun := fromQ
      left_inv := RingHom.congr_fun hleft
      right_inv := RingHom.congr_fun hright
      map_mul' := map_mul toQ
      map_add' := map_add toQ }

/-- The polynomial `5 u² v² (u - u⁻¹ - s (v - v⁻¹) - 5 C)` has odd `u`-degree `3`, hence
`k3Rhs C s` is never a square in `FractionRing (Laurent2 K)`. -/
private lemma k3Rhs_not_isSquare (C : ℕ) (s : ℤ) :
    ¬ IsSquare (algebraMap (Laurent2 K) (FractionRing (Laurent2 K)) (k3Rhs (K := K) C s)) := by
  let Kv := RatFunc K
  let Ku : Poly2 K →+* Polynomial Kv :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp RatFunc.C) ![Polynomial.X, Polynomial.C RatFunc.X]
  have hKu_inj : Function.Injective Ku := by
    intro a b hab
    let toPP : Poly2 K →+* Polynomial (Polynomial K) :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.X, Polynomial.C Polynomial.X]
    have hcomp : (Polynomial.mapRingHom (algebraMap (Polynomial K) Kv)).comp toPP = Ku := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, toPP, Ku, MvPolynomial.eval₂Hom_C,
          Polynomial.coe_mapRingHom, Polynomial.map_C]
        rfl
      · intro idx
        fin_cases idx
        · simp [toPP, Ku]
        · simp [toPP, Ku]
          exact RatFunc.algebraMap_X (K := K)
    have hmap_inj : Function.Injective (Polynomial.mapRingHom (algebraMap (Polynomial K) Kv)) :=
      Polynomial.map_injective _ (IsFractionRing.injective (Polynomial K) Kv)
    have htoPP_eq : toPP a = toPP b := hmap_inj (by
      change (Polynomial.mapRingHom (algebraMap (Polynomial K) Kv)).comp toPP a =
        (Polynomial.mapRingHom (algebraMap (Polynomial K) Kv)).comp toPP b
      rw [hcomp]; exact hab)
    let fromPP : Polynomial (Polynomial K) →+* Poly2 K :=
      Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1))
        (MvPolynomial.X 0)
    have hleft : fromPP.comp toPP = RingHom.id (Poly2 K) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [fromPP, toPP]
      · intro idx; fin_cases idx <;> simp [fromPP, toPP]
    have h := congrArg fromPP htoPP_eq
    change (fromPP.comp toPP) a = (fromPP.comp toPP) b at h
    simpa [hleft] using h
  let Kvu := RatFunc Kv
  let poly2ToKvu : Poly2 K →+* Kvu := (algebraMap (Polynomial Kv) Kvu).comp Ku
  have hpoly2ToKvu_inj : Function.Injective poly2ToKvu :=
    (IsFractionRing.injective (Polynomial Kv) Kvu).comp hKu_inj
  have h_unit_uv : IsUnit (poly2ToKvu (MvPolynomial.X 0 * MvPolynomial.X 1)) :=
    isUnit_iff_ne_zero.mpr (by
      intro h; exact x0_mul_x1_ne_zero (hpoly2ToKvu_inj (by rw [h, map_zero])))
  let laurentToKvu : Laurent2 K →+* Kvu :=
    IsLocalization.Away.lift (MvPolynomial.X 0 * MvPolynomial.X 1) h_unit_uv
  have hlaurentToKvu_inj : Function.Injective laurentToKvu := by
    intro x y hxy
    obtain ⟨⟨a₁, s₁⟩, h₁⟩ := IsLocalization.mk'_surjective
      (Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 : Poly2 K)) x
    obtain ⟨⟨a₂, s₂⟩, h₂⟩ := IsLocalization.mk'_surjective
      (Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 : Poly2 K)) y
    rw [← h₁, ← h₂] at hxy ⊢
    have h1 : laurentToKvu (algebraMap (Poly2 K) (Laurent2 K) (a₁ * s₂)) =
        laurentToKvu (algebraMap (Poly2 K) (Laurent2 K) (a₂ * s₁)) := by
      have hm1 := IsLocalization.mk'_spec (Laurent2 K) a₁ s₁
      have hm2 := IsLocalization.mk'_spec (Laurent2 K) a₂ s₂
      calc laurentToKvu (algebraMap (Poly2 K) (Laurent2 K) (a₁ * s₂))
          = laurentToKvu (algebraMap (Poly2 K) (Laurent2 K) a₁) *
              laurentToKvu (algebraMap (Poly2 K) (Laurent2 K) s₂) := by rw [map_mul, map_mul]
        _ = (laurentToKvu (IsLocalization.mk' (Laurent2 K) a₁ s₁) *
              laurentToKvu (algebraMap (Poly2 K) (Laurent2 K) s₁)) *
              laurentToKvu (algebraMap (Poly2 K) (Laurent2 K) s₂) := by rw [← hm1, map_mul]
        _ = (laurentToKvu (IsLocalization.mk' (Laurent2 K) a₂ s₂) *
              laurentToKvu (algebraMap (Poly2 K) (Laurent2 K) s₂)) *
              laurentToKvu (algebraMap (Poly2 K) (Laurent2 K) s₁) := by rw [hxy]; ring
        _ = laurentToKvu (algebraMap (Poly2 K) (Laurent2 K) (a₂ * s₁)) := by
              rw [← map_mul, hm2, ← map_mul, ← map_mul]
    simp only [laurentToKvu, IsLocalization.Away.lift_eq] at h1
    have heq : (s₂ : Poly2 K) * a₁ = (s₁ : Poly2 K) * a₂ := by
      have := hpoly2ToKvu_inj h1; linear_combination this
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap (Poly2 K) (Laurent2 K)) heq
  let fracToKvu : FractionRing (Laurent2 K) →+* Kvu :=
    IsFractionRing.lift hlaurentToKvu_inj
  rintro ⟨r, hr⟩
  have hsq : fracToKvu (algebraMap (Laurent2 K) (FractionRing (Laurent2 K)) (k3Rhs (K := K) C s)) =
      (fracToKvu r) ^ 2 := by rw [hr, sq, map_mul]
  rw [IsFractionRing.lift_algebraMap] at hsq
  let U : Polynomial Kv := Polynomial.X
  let V : Kv := RatFunc.X
  have hU_eq : laurentToKvu (laurentU (K := K)) = algebraMap (Polynomial Kv) Kvu U := by
    simp [laurentToKvu, laurentU, poly2ToKvu, Ku, U]
  have hV_eq : laurentToKvu (laurentV (K := K)) = algebraMap (Polynomial Kv) Kvu (Polynomial.C V) := by
    simp [laurentToKvu, laurentV, poly2ToKvu, Ku, V]
  have hU_ne : (algebraMap (Polynomial Kv) Kvu U : Kvu) ≠ 0 := by
    intro h
    have : U = 0 := IsFractionRing.injective (Polynomial Kv) Kvu (by rw [h, map_zero])
    exact Polynomial.X_ne_zero this
  have hV_ne : V ≠ 0 := RatFunc.X_ne_zero
  have hCV_ne : (algebraMap (Polynomial Kv) Kvu (Polynomial.C V) : Kvu) ≠ 0 := by
    intro h
    have : Polynomial.C V = 0 := IsFractionRing.injective (Polynomial Kv) Kvu (by rw [h, map_zero])
    exact hV_ne (Polynomial.C_eq_zero.mp this)
  have hUInv_eq : laurentToKvu (laurentUInv (K := K)) = (algebraMap (Polynomial Kv) Kvu U)⁻¹ :=
    (inv_eq_of_mul_eq_one_right (by rw [← hU_eq, ← map_mul, laurentU_mul_inv, map_one])).symm
  have hVInv_eq : laurentToKvu (laurentVInv (K := K)) = (algebraMap (Polynomial Kv) Kvu (Polynomial.C V))⁻¹ :=
    (inv_eq_of_mul_eq_one_right (by rw [← hV_eq, ← map_mul, laurentV_mul_inv, map_one])).symm
  let P3 : Polynomial Kv :=
    Polynomial.C (5 * V ^ 2) * Polynomial.X ^ 3 +
    Polynomial.C (5 * V * (-(s : Kv) * V ^ 2 - 5 * (C : Kv) * V + (s : Kv))) * Polynomial.X ^ 2 -
    Polynomial.C (5 * V ^ 2) * Polynomial.X
  have hP3_deg : P3.natDegree = 3 := by
    have hlc : (5 * V ^ 2 : Kv) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hV_ne)
    dsimp only [P3]
    compute_degree!
  have hP3_eq : algebraMap (Polynomial Kv) Kvu P3 =
      (5 * algebraMap (Polynomial Kv) Kvu U * algebraMap (Polynomial Kv) Kvu (Polynomial.C V) * fracToKvu r) ^ 2 := by
    have h5_kvu := congrArg laurentToKvu (five_mul_k3Rhs (K := K) C s)
    simp only [map_mul, map_sub, map_ofNat, map_intCast, map_natCast,
      hU_eq, hUInv_eq, hV_eq, hVInv_eq] at h5_kvu
    rw [hsq] at h5_kvu
    have h_alg_P3 : algebraMap (Polynomial Kv) Kvu P3 =
        5 * (algebraMap (Polynomial Kv) Kvu U) ^ 2 * (algebraMap (Polynomial Kv) Kvu (Polynomial.C V)) ^ 2 *
          (5 * (fracToKvu r) ^ 2) := by
      rw [h5_kvu]
      dsimp only [P3, U]
      have h5V : algebraMap (Polynomial Kv) Kvu (Polynomial.C (5 * V ^ 2)) =
          5 * (algebraMap (Polynomial Kv) Kvu (Polynomial.C V)) ^ 2 := by
        rw [map_mul, map_pow, map_ofNat, map_mul, map_pow, map_ofNat]
      have hmid : algebraMap (Polynomial Kv) Kvu
            (Polynomial.C (5 * V * (-(s : Kv) * V ^ 2 - 5 * (C : Kv) * V + (s : Kv)))) =
          5 * algebraMap (Polynomial Kv) Kvu (Polynomial.C V) *
            (-(s : Kvu) * (algebraMap (Polynomial Kv) Kvu (Polynomial.C V)) ^ 2 -
              5 * (C : Kvu) * algebraMap (Polynomial Kv) Kvu (Polynomial.C V) + (s : Kvu)) := by
        have hs_eq : algebraMap (Polynomial Kv) Kvu (Polynomial.C (s : Kv)) = (s : Kvu) := by
          rw [map_intCast (Polynomial.C : Kv →+* Polynomial Kv), map_intCast]
        simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat, map_natCast, hs_eq]
      have hterm1 : algebraMap (Polynomial Kv) Kvu (Polynomial.C (5 * V ^ 2) * Polynomial.X ^ 3) =
          5 * (algebraMap (Polynomial Kv) Kvu (Polynomial.C V)) ^ 2 * (algebraMap (Polynomial Kv) Kvu Polynomial.X) ^ 3 := by
        rw [map_mul, h5V, map_pow]
      have hterm2 : algebraMap (Polynomial Kv) Kvu
            (Polynomial.C (5 * V * (-(s : Kv) * V ^ 2 - 5 * (C : Kv) * V + (s : Kv))) * Polynomial.X ^ 2) =
          5 * algebraMap (Polynomial Kv) Kvu (Polynomial.C V) *
            (-(s : Kvu) * (algebraMap (Polynomial Kv) Kvu (Polynomial.C V)) ^ 2 -
              5 * (C : Kvu) * algebraMap (Polynomial Kv) Kvu (Polynomial.C V) + (s : Kvu)) *
            (algebraMap (Polynomial Kv) Kvu Polynomial.X) ^ 2 := by
        rw [map_mul, hmid, map_pow]
      have hterm3 : algebraMap (Polynomial Kv) Kvu (Polynomial.C (5 * V ^ 2) * Polynomial.X) =
          5 * (algebraMap (Polynomial Kv) Kvu (Polynomial.C V)) ^ 2 * algebraMap (Polynomial Kv) Kvu Polynomial.X := by
        rw [map_mul, h5V]
      rw [map_sub, map_add, hterm1, hterm2, hterm3]
      dsimp only [U] at hU_ne
      have hu1 : algebraMap (Polynomial Kv) Kvu Polynomial.X * (algebraMap (Polynomial Kv) Kvu Polynomial.X)⁻¹ = 1 :=
        mul_inv_cancel₀ hU_ne
      have hv1 : algebraMap (Polynomial Kv) Kvu (Polynomial.C V) * (algebraMap (Polynomial Kv) Kvu (Polynomial.C V))⁻¹ = 1 :=
        mul_inv_cancel₀ hCV_ne
      linear_combination
        5 * algebraMap (Polynomial Kv) Kvu Polynomial.X * (algebraMap (Polynomial Kv) Kvu (Polynomial.C V)) ^ 2 * hu1 -
        5 * (s : Kvu) * (algebraMap (Polynomial Kv) Kvu Polynomial.X) ^ 2 * algebraMap (Polynomial Kv) Kvu (Polynomial.C V) * hv1
    rw [h_alg_P3]; ring
  set w : Kvu := 5 * algebraMap (Polynomial Kv) Kvu U * algebraMap (Polynomial Kv) Kvu (Polynomial.C V) * fracToKvu r
  obtain ⟨num, den, hden_nzd, hw⟩ := IsFractionRing.div_surjective (A := Polynomial Kv) w
  have hden_ne : den ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hden_nzd
  have hden_alg_ne : (algebraMap (Polynomial Kv) Kvu den : Kvu) ≠ 0 := by
    intro h; exact hden_ne (IsFractionRing.injective (Polynomial Kv) Kvu (by rw [h, map_zero]))
  have hpoly_eq : P3 * den ^ 2 = num ^ 2 := by
    apply IsFractionRing.injective (Polynomial Kv) Kvu
    rw [map_mul, map_pow, map_pow, hP3_eq, ← hw, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hden_alg_ne)]
  have hP3_ne : P3 ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hP3_deg; norm_num at hP3_deg
  have hnum_ne : num ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at hpoly_eq
    exact mul_ne_zero hP3_ne (pow_ne_zero 2 hden_ne) hpoly_eq
  have hdeg := congrArg Polynomial.natDegree hpoly_eq
  rw [Polynomial.natDegree_mul hP3_ne (pow_ne_zero 2 hden_ne),
    Polynomial.natDegree_pow, Polynomial.natDegree_pow, hP3_deg] at hdeg
  omega

/-- Over ANY field `K` of characteristic `0`, `K3Ring K C s` is an integral domain. -/
theorem k3Ring_isDomain (C : ℕ) (s : ℤ) : IsDomain (K3Ring K C s) := by
  let L := Laurent2 K
  let F := FractionRing L
  let pL : Polynomial L := Polynomial.X ^ 2 - Polynomial.C (k3Rhs (K := K) C s)
  let pF : Polynomial F := Polynomial.X ^ 2 - Polynomial.C (algebraMap L F (k3Rhs (K := K) C s))
  have hpL_monic : pL.Monic := by dsimp only [pL]; monicity!
  have hpF_deg : pF.natDegree = 2 := by dsimp only [pF]; compute_degree!
  have hpF_irred : Irreducible pF := by
    refine irreducible_of_natDegree_two hpF_deg fun x hx => ?_
    simp only [pF, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hx
    exact k3Rhs_not_isSquare (K := K) C s ⟨x, by linear_combination -hx⟩
  have : Ideal.IsMaximal (Ideal.span {pF}) :=
    PrincipalIdealRing.isMaximal_of_irreducible hpF_irred
  let QF := Polynomial F ⧸ Ideal.span {pF}
  let : Field QF := Ideal.Quotient.field _
  let φ : Polynomial L ⧸ Ideal.span {pL} →+* QF :=
    Ideal.Quotient.lift (Ideal.span {pL})
      ((Ideal.Quotient.mk (Ideal.span {pF})).comp (Polynomial.mapRingHom (algebraMap L F)))
      (by
        intro q hq
        rw [Ideal.mem_span_singleton] at hq
        obtain ⟨r, rfl⟩ := hq
        rw [RingHom.comp_apply, map_mul, map_mul]
        have hp_map : Polynomial.mapRingHom (algebraMap L F) pL = pF := by
          simp [pL, pF]
        rw [hp_map]
        have h0 : Ideal.Quotient.mk (Ideal.span {pF}) pF = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        rw [h0, zero_mul])
  have hφ_inj : Function.Injective φ := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro x hx
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hdiv := Polynomial.modByMonic_add_div q pL
    let rem := q %ₘ pL
    have hrem_deg : rem.degree < pL.degree := Polynomial.degree_modByMonic_lt q hpL_monic
    have hmk_eq : Ideal.Quotient.mk (Ideal.span {pL}) q = Ideal.Quotient.mk (Ideal.span {pL}) rem := by
      let mkL : Polynomial L →+* Polynomial L ⧸ Ideal.span {pL} := Ideal.Quotient.mk (Ideal.span {pL})
      have h0 : mkL pL = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      calc mkL q = mkL (rem + pL * (q /ₘ pL)) := congrArg mkL hdiv.symm
        _ = mkL rem + mkL pL * mkL (q /ₘ pL) := by rw [map_add, map_mul]
        _ = mkL rem := by
          rw [h0]
          exact (congrArg (mkL rem + ·) (MulZeroClass.zero_mul _)).trans (add_zero _)
    rw [hmk_eq] at hx ⊢
    have hrem_mem : Polynomial.map (algebraMap L F) rem ∈ Ideal.span {pF} :=
      Ideal.Quotient.eq_zero_iff_mem.mp hx
    rw [Ideal.mem_span_singleton] at hrem_mem
    obtain ⟨t, ht⟩ := hrem_mem
    have hrem_map_deg : (Polynomial.map (algebraMap L F) rem).degree < pF.degree := by
      have hpL_deg : pL.degree = 2 := by
        rw [Polynomial.degree_eq_natDegree hpL_monic.ne_zero]
        have : pL.natDegree = 2 := by dsimp only [pL]; compute_degree!
        rw [this]; rfl
      have hpF_deg' : pF.degree = 2 := by
        have hne : pF ≠ 0 := (show pF.Monic by dsimp only [pF]; monicity!).ne_zero
        rw [Polynomial.degree_eq_natDegree hne, hpF_deg]; rfl
      calc (Polynomial.map (algebraMap L F) rem).degree
          ≤ rem.degree := Polynomial.degree_map_le
        _ < pL.degree := hrem_deg
        _ = pF.degree := by rw [hpL_deg, hpF_deg']
    have hmap_zero : Polynomial.map (algebraMap L F) rem = 0 := by
      by_contra hne
      have ht_ne : t ≠ 0 := fun h => hne (by rw [ht, h, mul_zero])
      have hle : pF.degree ≤ (pF * t).degree := Polynomial.degree_le_mul_left pF ht_ne
      rw [← ht] at hle
      exact hrem_map_deg.not_ge hle
    have hrem_zero : rem = 0 :=
      Polynomial.map_injective (algebraMap L F) (IsFractionRing.injective L F)
        (by rw [hmap_zero, Polynomial.map_zero])
    rw [hrem_zero, map_zero]
  have : IsDomain (Polynomial L ⧸ Ideal.span {pL}) :=
    Function.Injective.isDomain φ hφ_inj
  exact (k3RingEquivQuad (K := K) C s).toMulEquiv.isDomain _

end DomainProof

/-! ## Section 4 · Explicit Smoothness Cover Identity in `K3Ring` -/

/-- Explicit algebraic identity in ANY commutative ring `R` showing that
`25 C² (25 C² + 16)` lies in the ideal generated by `k`, `u + u⁻¹`, and `v + v⁻¹`. -/
theorem smooth_cover_identity {R : Type*} [CommRing R] {C : ℕ} {s : ℤ}
    (hs : s = 1 ∨ s = -1) {k u u' v v' : R}
    (hu : u * u' = 1) (hv : v * v' = 1)
    (heq : 5 * k ^ 2 - u + u' + (s : R) * (v - v') + 5 * (C : R) = 0) :
    ((25 * C ^ 2 * (25 * C ^ 2 + 16) : ℕ) : R) ∈
      Ideal.span ({k, u + u', v + v'} : Set R) := by
  let A : R := u + u'
  let B : R := v + v'
  let U : R := u - u'
  let V : R := v - v'
  have hs2 : (s : R) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hU2 : U ^ 2 = A ^ 2 - 4 := by
    dsimp only [U, A]; linear_combination -4 * hu
  have hV2 : V ^ 2 = B ^ 2 - 4 := by
    dsimp only [V, B]; linear_combination -4 * hv
  have hUV : U - (s : R) * V = 5 * k ^ 2 + 5 * (C : R) := by
    dsimp only [U, V]; linear_combination -heq
  have hstep1 : (5 * k ^ 2 + 5 * (C : R)) ^ 2 + 8 - A ^ 2 - B ^ 2 = -2 * (s : R) * U * V := by
    linear_combination (-(U - (s : R) * V) - (5 * k ^ 2 + 5 * (C : R))) * hUV +
      hU2 + (s : R) ^ 2 * hV2 + (B ^ 2 - 4) * hs2
  have hstep2 : ((5 * k ^ 2 + 5 * (C : R)) ^ 2 + 8 - A ^ 2 - B ^ 2) ^ 2 -
      (4 * A ^ 2 * B ^ 2 - 16 * A ^ 2 - 16 * B ^ 2 + 64) = 0 := by
    have h1 := congrArg (· ^ 2) hstep1
    have h2 : (-2 * (s : R) * U * V) ^ 2 = 4 * (A ^ 2 - 4) * (B ^ 2 - 4) := by
      linear_combination 4 * U ^ 2 * V ^ 2 * hs2 + 4 * V ^ 2 * hU2 + 4 * (A ^ 2 - 4) * hV2
    linear_combination h1 + h2
  let Pk : R := -((5 * k ^ 2 + 5 * (C : R)) ^ 2 + 8 - A ^ 2 - B ^ 2 + (25 * (C : R) ^ 2 + 8 - A ^ 2 - B ^ 2)) *
    (25 * k ^ 3 + 50 * (C : R) * k)
  let PA : R := A * ((25 * (C : R) ^ 2 + 8 - A ^ 2 - B ^ 2) + (25 * (C : R) ^ 2 + 8 - B ^ 2)) +
    (4 * A * B ^ 2 - 16 * A)
  let PB : R := B * ((25 * (C : R) ^ 2 + 8 - B ^ 2) + (25 * (C : R) ^ 2 + 8)) - 16 * B
  have hid : ((25 * C ^ 2 * (25 * C ^ 2 + 16) : ℕ) : R) = k * Pk + A * PA + B * PB := by
    push_cast
    dsimp only [Pk, PA, PB]
    linear_combination hstep2
  rw [hid]
  have hk_mem : k ∈ Ideal.span ({k, A, B} : Set R) := Ideal.subset_span (by simp)
  have hA_mem : A ∈ Ideal.span ({k, A, B} : Set R) := Ideal.subset_span (by simp)
  have hB_mem : B ∈ Ideal.span ({k, A, B} : Set R) := Ideal.subset_span (by simp)
  exact add_mem (add_mem (Ideal.mul_mem_right _ _ hk_mem) (Ideal.mul_mem_right _ _ hA_mem))
    (Ideal.mul_mem_right _ _ hB_mem)

theorem k3Ring_smooth_span_eq_top {K : Type*} [Field K] [CharZero K] {C : ℕ} {s : ℤ}
    (hC : 1 ≤ C) (hs : s = 1 ∨ s = -1) :
    Ideal.span ({kCoord, uCoord + uInvCoord, vCoord + vInvCoord} : Set (K3Ring K C s)) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have hmem := smooth_cover_identity (R := K3Ring K C s) (C := C) hs
    uCoord_mul_uInvCoord vCoord_mul_vInvCoord k3Ring_eq
  set N : ℕ := 25 * C ^ 2 * (25 * C ^ 2 + 16)
  have hN_pos : 0 < N := by positivity
  have hN_unit : IsUnit (N : K3Ring K C s) := by
    have : (N : K3Ring K C s) = algebraMap K (K3Ring K C s) (N : K) := by simp
    rw [this]
    exact (isUnit_iff_ne_zero.mpr (by exact_mod_cast hN_pos.ne')).map _
  obtain ⟨u, hu⟩ := hN_unit
  have h1 : (1 : K3Ring K C s) = (N : K3Ring K C s) * (u⁻¹ : (K3Ring K C s)ˣ) := by
    rw [← hu]; exact (Units.mul_inv u).symm
  rw [h1]
  exact Ideal.mul_mem_right _ _ hmem

/-! ## Section 5 · Pure-Algebra Non-Squareness & Odd-Multiplicity Root Theorem -/

/-- If `P ∈ ℝ[T]` has `P(0) ≠ 0` and `P = c * G²` in `ℂ[T]`, then `P.leadingCoeff * P.eval 0 > 0`. -/
lemma real_poly_lc_mul_eval_zero_pos_of_complex_sq {P : Polynomial ℝ}
    (hP0 : P.eval 0 ≠ 0) {c : ℂ} {G : Polynomial ℂ}
    (hsq : P.map (algebraMap ℝ ℂ) = Polynomial.C c * G ^ 2) :
    0 < P.leadingCoeff * P.eval 0 := by
  have hP_ne : P ≠ 0 := fun h => hP0 (by rw [h, Polynomial.eval_zero])
  have hPm_ne : P.map (algebraMap ℝ ℂ) ≠ 0 := by
    intro h
    exact hP_ne (Polynomial.map_injective _ Complex.ofReal_injective (by rw [h, Polynomial.map_zero]))
  have hG_ne : G ≠ 0 := fun h => hPm_ne (by rw [hsq, h, zero_pow (by norm_num), mul_zero])
  let lcG := G.leadingCoeff
  have hlcG_ne : lcG ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hG_ne
  let H : Polynomial ℂ := Polynomial.C lcG⁻¹ * G
  have hH_monic : H.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlcG_ne]
  have hG_eq : G = Polynomial.C lcG * H := by
    dsimp only [H]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hlcG_ne, map_one, one_mul]
  let c' : ℂ := c * lcG ^ 2
  have hsqH : P.map (algebraMap ℝ ℂ) = Polynomial.C c' * H ^ 2 := by
    rw [hsq, hG_eq, mul_pow, ← mul_assoc, ← map_pow, ← map_mul]
  have hc'_eq : c' = (P.leadingCoeff : ℂ) := by
    have h1 := congrArg Polynomial.leadingCoeff hsqH
    rw [Polynomial.leadingCoeff_map_of_injective Complex.ofReal_injective,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      (hH_monic.pow 2).leadingCoeff, mul_one] at h1
    exact h1.symm
  have hP_lc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hP_lc_C_ne : (P.leadingCoeff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP_lc_ne
  let Q : Polynomial ℝ := Polynomial.C P.leadingCoeff⁻¹ * P
  have hH2_eq : H ^ 2 = Q.map (algebraMap ℝ ℂ) := by
    have h1 : Polynomial.C (P.leadingCoeff : ℂ) * H ^ 2 = P.map (algebraMap ℝ ℂ) := by
      rw [← hc'_eq, ← hsqH]
    calc H ^ 2 = Polynomial.C (P.leadingCoeff : ℂ)⁻¹ * (Polynomial.C (P.leadingCoeff : ℂ) * H ^ 2) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hP_lc_C_ne, map_one, one_mul]
      _ = Polynomial.C (P.leadingCoeff : ℂ)⁻¹ * P.map (algebraMap ℝ ℂ) := by rw [h1]
      _ = Q.map (algebraMap ℝ ℂ) := by
          dsimp only [Q]
          rw [Polynomial.map_mul, Polynomial.map_C]
          simp
  let Hbar : Polynomial ℂ := H.map (starRingEnd ℂ)
  have hHbar_sq : Hbar ^ 2 = H ^ 2 := by
    rw [← Polynomial.map_pow, hH2_eq, Polynomial.map_map]
    have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
      ext r; simp
    rw [hcomp]
  have hHbar_eq : Hbar = H := by
    have hfac : (Hbar - H) * (Hbar + H) = 0 := by linear_combination hHbar_sq
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · exact sub_eq_zero.mp hsub
    · exfalso
      have hdeg := congrArg (fun f : Polynomial ℂ => f.coeff H.natDegree) hadd
      simp only [Polynomial.coeff_add, Polynomial.coeff_zero, Hbar, Polynomial.coeff_map] at hdeg
      have hlc : H.coeff H.natDegree = 1 := hH_monic.leadingCoeff
      rw [hlc, map_one] at hdeg
      norm_num at hdeg
  have hH0_conj : starRingEnd ℂ (H.eval 0) = H.eval 0 := by
    calc starRingEnd ℂ (H.eval 0)
        = starRingEnd ℂ (H.coeff 0) := by rw [Polynomial.coeff_zero_eq_eval_zero]
      _ = Hbar.coeff 0 := (Polynomial.coeff_map (starRingEnd ℂ) 0).symm
      _ = H.coeff 0 := congrArg (fun f : Polynomial ℂ => f.coeff 0) hHbar_eq
      _ = H.eval 0 := Polynomial.coeff_zero_eq_eval_zero H
  have hH0_real : (H.eval 0).im = 0 := by
    have := congrArg Complex.im hH0_conj
    simp only [Complex.conj_im] at this
    linarith
  let r0 : ℝ := (H.eval 0).re
  have hH0_eq : H.eval 0 = (r0 : ℂ) := Complex.ext rfl (by simp [hH0_real])
  have heval0 : ((P.eval 0 : ℝ) : ℂ) = (P.leadingCoeff : ℂ) * (r0 : ℂ) ^ 2 := by
    have h := congrArg (Polynomial.eval 0) hsqH
    have hL : (P.map (algebraMap ℝ ℂ)).eval 0 = ((P.eval 0 : ℝ) : ℂ) := by
      rw [← map_zero (algebraMap ℝ ℂ), Polynomial.eval_map_apply]; rfl
    rw [hL, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hc'_eq, hH0_eq] at h
    exact h
  have heval0_R : P.eval 0 = P.leadingCoeff * r0 ^ 2 := by exact_mod_cast heval0
  have hr0_ne : r0 ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num), mul_zero] at heval0_R; exact hP0 heval0_R
  rw [heval0_R]
  have hprod : P.leadingCoeff * (P.leadingCoeff * r0 ^ 2) = (P.leadingCoeff * r0) ^ 2 := by ring
  rw [hprod]
  exact sq_pos_of_ne_zero (mul_ne_zero hP_lc_ne hr0_ne)

lemma phi_zpow_sum_even (m : ℕ) :
    (phi : QSqrt5) ^ (2 * m) + phi⁻¹ ^ (2 * m) - 2 * (-1 : QSqrt5) ^ m =
      5 * (Nat.fib m : QSqrt5) ^ 2 := by
  have hb := congrArg (ZPhi.subtype : ZPhi →+* QSqrt5) (binet_zPhi m)
  have h5 := congrArg (ZPhi.subtype : ZPhi →+* QSqrt5) two_phiZ_sub_one_sq
  have hinv_eq : ZPhi.subtype phiZInv = phi⁻¹ := phi_inv.symm
  have hphi_eq : ZPhi.subtype phiZ = phi := rfl
  simp only [map_sub, map_pow, map_neg, map_mul, map_natCast, map_ofNat, map_one,
    hphi_eq, hinv_eq] at hb h5
  have hmul : phi ^ m * (-phi⁻¹) ^ m = (-1 : QSqrt5) ^ m := by
    rw [← mul_pow, mul_neg, mul_inv_cancel₀ phi_ne_zero]
  have heven : (-phi⁻¹) ^ (2 * m) = phi⁻¹ ^ (2 * m) := by
    rw [pow_mul, pow_mul, neg_sq]
  have h2m_1 : (phi ^ m) ^ 2 = phi ^ (2 * m) := by rw [← pow_mul, mul_comm]
  have h2m_2 : ((-phi⁻¹) ^ m) ^ 2 = phi⁻¹ ^ (2 * m) := by rw [← pow_mul, mul_comm, heven]
  calc phi ^ (2 * m) + phi⁻¹ ^ (2 * m) - 2 * (-1 : QSqrt5) ^ m
      = (phi ^ m - (-phi⁻¹) ^ m) ^ 2 := by
          rw [sub_sq, h2m_1, h2m_2, mul_assoc 2, hmul]; ring
    _ = ((2 * phi - 1) * (Nat.fib m : QSqrt5)) ^ 2 := congrArg (· ^ 2) hb
    _ = (2 * phi - 1) ^ 2 * (Nat.fib m : QSqrt5) ^ 2 := mul_pow _ _ 2
    _ = 5 * (Nat.fib m : QSqrt5) ^ 2 := by rw [h5]

/-- The cleared polynomial `P(T) = T^N (u₀ T^a - u₀⁻¹ T^{-a} - s (v₀ T^b - v₀⁻¹ T^{-b}) - 5 C)`. -/
def monomialPullbackPoly {L : Type*} [Field L] (C : ℕ) (s : ℤ) (u₀ v₀ : L) (a b : ℤ) :
    Polynomial L :=
  let N : ℕ := max a.natAbs b.natAbs
  Polynomial.C u₀ * Polynomial.X ^ (N + a).toNat -
    Polynomial.C u₀⁻¹ * Polynomial.X ^ (N - a).toNat -
    Polynomial.C (s : L) * (Polynomial.C v₀ * Polynomial.X ^ (N + b).toNat -
      Polynomial.C v₀⁻¹ * Polynomial.X ^ (N - b).toNat) -
    Polynomial.C (5 * (C : L)) * Polynomial.X ^ N

private lemma degree_C_mul_X_pow_lt {R : Type*} [CommRing R] (c : R) {k n : ℕ} (hkn : k < n) :
    (Polynomial.C c * Polynomial.X ^ k).degree < (n : WithBot ℕ) :=
  lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le k c) (by exact_mod_cast hkn)

private lemma leadingCoeff_C_mul_X_pow_add {R : Type*} [CommRing R] [Nontrivial R]
    {c : R} (hc : c ≠ 0) {n : ℕ} {q : Polynomial R} (hq : q.degree < (n : WithBot ℕ)) :
    (Polynomial.C c * Polynomial.X ^ n + q).leadingCoeff = c := by
  have hdeg : (Polynomial.C c * Polynomial.X ^ n).degree = (n : WithBot ℕ) :=
    Polynomial.degree_C_mul_X_pow n hc
  rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt (by rwa [hdeg]),
    Polynomial.leadingCoeff_C_mul_X_pow]

/-- Real embedding `QSqrt5 →+* ℝ` sending `phi ↦ (1 + √5) / 2`. -/
def qSqrt5ToReal : QSqrt5 →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) ((1 + Real.sqrt 5) / 2) (by
    simp only [phiPoly, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith)

lemma qSqrt5ToReal_phi : qSqrt5ToReal phi = (1 + Real.sqrt 5) / 2 :=
  AdjoinRoot.lift_root _

lemma qSqrt5ToReal_phi_gt_one : 1 < qSqrt5ToReal phi := by
  rw [qSqrt5ToReal_phi]
  have : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

private lemma monomialPullbackPoly_real_eval0_ne {C i j : ℕ} {s : ℤ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hs : s = 1 ∨ s = -1) {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) :
    (monomialPullbackPoly C s (qSqrt5ToReal (phi ^ (i + j)))
      (qSqrt5ToReal (phi ^ (j - i))) a b).eval 0 ≠ 0 := by
  set u := qSqrt5ToReal (phi ^ (i + j))
  set v := qSqrt5ToReal (phi ^ (j - i))
  set N : ℕ := max a.natAbs b.natAbs with hN_def
  have hN_pos : 1 ≤ N := by
    rcases hab with ha | hb
    · exact Nat.le_trans (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha)) (le_max_left _ _)
    · exact Nat.le_trans (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hb)) (le_max_right _ _)
  have hu_gt_v : v < u := by
    dsimp only [u, v]; rw [map_pow, map_pow]
    exact pow_lt_pow_right₀ qSqrt5ToReal_phi_gt_one (by omega)
  have hv_ge1 : 1 ≤ v := by
    dsimp only [v]; rw [map_pow]; exact one_le_pow₀ qSqrt5ToReal_phi_gt_one.le
  have hu_gt1 : 1 < u := lt_of_le_of_lt hv_ge1 hu_gt_v
  have huInv_pos : 0 < u⁻¹ := inv_pos.mpr (by linarith)
  have hvInv_pos : 0 < v⁻¹ := inv_pos.mpr (by linarith)
  have huInv_lt_vInv : u⁻¹ < v⁻¹ := inv_strictAnti₀ (by linarith) hu_gt_v
  have huInv_lt1 : u⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu_gt1
  have hvInv_le1 : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv_ge1
  unfold monomialPullbackPoly
  dsimp only
  rw [← hN_def]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega : N ≠ 0), mul_zero, sub_zero]
  by_cases hgt : b.natAbs < a.natAbs
  · have hN_eq : N = a.natAbs := max_eq_left hgt.le
    rw [zero_pow (by omega : (N + b).toNat ≠ 0), zero_pow (by omega : (N - b).toNat ≠ 0)]
    rcases lt_or_gt_of_ne (show a ≠ 0 by omega) with ha_neg | ha_pos
    · rw [show (N + a).toNat = 0 by omega, zero_pow (by omega : (N - a).toNat ≠ 0)]
      norm_num; linarith
    · rw [zero_pow (by omega : (N + a).toNat ≠ 0), show (N - a).toNat = 0 by omega]
      norm_num; linarith
  · by_cases hlt : a.natAbs < b.natAbs
    · have hN_eq : N = b.natAbs := max_eq_right hlt.le
      rw [zero_pow (by omega : (N + a).toNat ≠ 0), zero_pow (by omega : (N - a).toNat ≠ 0)]
      rcases lt_or_gt_of_ne (show b ≠ 0 by omega) with hb_neg | hb_pos
      · rw [show (N + b).toNat = 0 by omega, zero_pow (by omega : (N - b).toNat ≠ 0)]
        rcases hs with rfl | rfl <;> norm_num <;> linarith
      · rw [zero_pow (by omega : (N + b).toNat ≠ 0), show (N - b).toNat = 0 by omega]
        rcases hs with rfl | rfl <;> norm_num <;> linarith
    · have hab_eq : a.natAbs = b.natAbs := by omega
      have hN_eq : N = a.natAbs := max_eq_left hab_eq.symm.le
      have habs : |a| = |b| := by
        rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, hab_eq]
      rcases abs_eq_abs.mp habs with rfl | h_neg
      · rcases lt_or_gt_of_ne (show a ≠ 0 by omega) with ha_neg | ha_pos
        · rw [show (N + a).toNat = 0 by omega, zero_pow (by omega : (N - a).toNat ≠ 0)]
          rcases hs with rfl | rfl <;> norm_num <;> linarith
        · rw [zero_pow (by omega : (N + a).toNat ≠ 0), show (N - a).toNat = 0 by omega]
          rcases hs with rfl | rfl <;> norm_num <;> linarith
      · rw [h_neg] at hab_eq hN_eq ⊢
        rcases lt_or_gt_of_ne (show b ≠ 0 by omega) with hb_neg | hb_pos
        · rw [zero_pow (by omega : (N + -b).toNat ≠ 0), show (N - -b).toNat = 0 by omega,
            show (N + b).toNat = 0 by omega, zero_pow (by omega : (N - b).toNat ≠ 0)]
          rcases hs with rfl | rfl <;> norm_num <;> linarith
        · rw [show (N + -b).toNat = 0 by omega, zero_pow (by omega : (N - -b).toNat ≠ 0),
            zero_pow (by omega : (N + b).toNat ≠ 0), show (N - b).toNat = 0 by omega]
          rcases hs with rfl | rfl <;> norm_num <;> linarith

/-- Case `|a| ≠ |b|`: `PR.leadingCoeff * PR.eval 0 = -1 < 0`, contradicting `real_poly_lc_mul_eval_zero_pos_of_complex_sq`. -/
private lemma monomialPullbackPoly_unbalanced_lc_mul_eval0_neg {C i j : ℕ} {s : ℤ}
    (hs : s = 1 ∨ s = -1) {a b : ℤ} (hne : a.natAbs ≠ b.natAbs) :
    let u := qSqrt5ToReal (phi ^ (i + j))
    let v := qSqrt5ToReal (phi ^ (j - i))
    let PR := monomialPullbackPoly C s u v a b
    PR.leadingCoeff * PR.eval 0 = -1 := by
  intro u v PR
  set N : ℕ := max a.natAbs b.natAbs
  have hu_pos : 0 < u := by
    dsimp only [u]; rw [map_pow]; exact pow_pos (by linarith [qSqrt5ToReal_phi_gt_one]) _
  have hv_pos : 0 < v := by
    dsimp only [v]; rw [map_pow]; exact pow_pos (by linarith [qSqrt5ToReal_phi_gt_one]) _
  have hs2 : (s : ℝ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hdeg_tail (k₁ k₂ k₃ : ℕ) (c₁ c₂ c₃ c₄ : ℝ) (h1 : k₁ < 2 * N) (h2 : k₂ < 2 * N) (h3 : k₃ < 2 * N) (hN : 1 ≤ N) :
      (Polynomial.C c₁ * Polynomial.X ^ k₁ + Polynomial.C c₂ * Polynomial.X ^ k₂ +
        Polynomial.C c₃ * Polynomial.X ^ k₃ + Polynomial.C c₄).degree < ((2 * N : ℕ) : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · exact degree_C_mul_X_pow_lt c₁ h1
        · exact degree_C_mul_X_pow_lt c₂ h2
      · exact degree_C_mul_X_pow_lt c₃ h3
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (show 0 < 2 * N by omega))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `a.natAbs < b.natAbs = N`
    have hN_eq : N = b.natAbs := max_eq_right hlt.le
    have hN_pos : 1 ≤ N := by omega
    rcases lt_or_gt_of_ne (show b ≠ 0 by omega) with hb_neg | hb_pos
    · have hPR : PR = Polynomial.C ((s : ℝ) * v⁻¹) * Polynomial.X ^ (2 * N) +
          (Polynomial.C u * Polynomial.X ^ (N + a).toNat +
            Polynomial.C (-u⁻¹) * Polynomial.X ^ (N - a).toNat +
            Polynomial.C (-(5 * (C : ℝ))) * Polynomial.X ^ N +
            Polynomial.C (-(s : ℝ) * v)) := by
        dsimp only [PR, monomialPullbackPoly]
        rw [show (N + b).toNat = 0 by omega, show (N - b).toNat = 2 * N by omega]
        simp only [pow_zero, mul_one, map_neg, map_mul]; ring
      have hlc : PR.leadingCoeff = (s : ℝ) * v⁻¹ := by
        rw [hPR]
        exact leadingCoeff_C_mul_X_pow_add
          (by rcases hs with rfl | rfl <;> simp [hv_pos.ne'])
          (hdeg_tail _ _ _ _ _ _ _ (by omega) (by omega) (by omega) hN_pos)
      have hev0 : PR.eval 0 = -(s : ℝ) * v := by
        rw [hPR]
        simp [zero_pow (by omega : 2 * N ≠ 0), zero_pow (by omega : (N + a).toNat ≠ 0),
          zero_pow (by omega : (N - a).toNat ≠ 0), zero_pow (by omega : N ≠ 0)]
      rw [hlc, hev0]
      calc (s : ℝ) * v⁻¹ * (-(s : ℝ) * v) = -(s : ℝ) ^ 2 * (v⁻¹ * v) := by ring
        _ = -1 := by rw [hs2, inv_mul_cancel₀ hv_pos.ne']; ring
    · have hPR : PR = Polynomial.C (-(s : ℝ) * v) * Polynomial.X ^ (2 * N) +
          (Polynomial.C u * Polynomial.X ^ (N + a).toNat +
            Polynomial.C (-u⁻¹) * Polynomial.X ^ (N - a).toNat +
            Polynomial.C (-(5 * (C : ℝ))) * Polynomial.X ^ N +
            Polynomial.C ((s : ℝ) * v⁻¹)) := by
        dsimp only [PR, monomialPullbackPoly]
        rw [show (N + b).toNat = 2 * N by omega, show (N - b).toNat = 0 by omega]
        simp only [pow_zero, mul_one, map_neg, map_mul]; ring
      have hlc : PR.leadingCoeff = -(s : ℝ) * v := by
        rw [hPR]
        exact leadingCoeff_C_mul_X_pow_add
          (by rcases hs with rfl | rfl <;> norm_num <;> linarith)
          (hdeg_tail _ _ _ _ _ _ _ (by omega) (by omega) (by omega) hN_pos)
      have hev0 : PR.eval 0 = (s : ℝ) * v⁻¹ := by
        rw [hPR]
        simp [zero_pow (by omega : 2 * N ≠ 0), zero_pow (by omega : (N + a).toNat ≠ 0),
          zero_pow (by omega : (N - a).toNat ≠ 0), zero_pow (by omega : N ≠ 0)]
      rw [hlc, hev0]
      calc -(s : ℝ) * v * ((s : ℝ) * v⁻¹) = -(s : ℝ) ^ 2 * (v * v⁻¹) := by ring
        _ = -1 := by rw [hs2, mul_inv_cancel₀ hv_pos.ne']; ring
  · -- `b.natAbs < a.natAbs = N`
    have hN_eq : N = a.natAbs := max_eq_left hgt.le
    have hN_pos : 1 ≤ N := by omega
    rcases lt_or_gt_of_ne (show a ≠ 0 by omega) with ha_neg | ha_pos
    · have hPR : PR = Polynomial.C (-u⁻¹) * Polynomial.X ^ (2 * N) +
          (Polynomial.C (-(s : ℝ) * v) * Polynomial.X ^ (N + b).toNat +
            Polynomial.C ((s : ℝ) * v⁻¹) * Polynomial.X ^ (N - b).toNat +
            Polynomial.C (-(5 * (C : ℝ))) * Polynomial.X ^ N +
            Polynomial.C u) := by
        dsimp only [PR, monomialPullbackPoly]
        rw [show (N + a).toNat = 0 by omega, show (N - a).toNat = 2 * N by omega]
        simp only [pow_zero, mul_one, map_neg, map_mul]; ring
      have hlc : PR.leadingCoeff = -u⁻¹ := by
        rw [hPR]
        exact leadingCoeff_C_mul_X_pow_add (neg_ne_zero.mpr (inv_ne_zero hu_pos.ne'))
          (hdeg_tail _ _ _ _ _ _ _ (by omega) (by omega) (by omega) hN_pos)
      have hev0 : PR.eval 0 = u := by
        rw [hPR]
        simp [zero_pow (by omega : 2 * N ≠ 0), zero_pow (by omega : (N + b).toNat ≠ 0),
          zero_pow (by omega : (N - b).toNat ≠ 0), zero_pow (by omega : N ≠ 0)]
      rw [hlc, hev0, neg_mul, inv_mul_cancel₀ hu_pos.ne']
    · have hPR : PR = Polynomial.C u * Polynomial.X ^ (2 * N) +
          (Polynomial.C (-(s : ℝ) * v) * Polynomial.X ^ (N + b).toNat +
            Polynomial.C ((s : ℝ) * v⁻¹) * Polynomial.X ^ (N - b).toNat +
            Polynomial.C (-(5 * (C : ℝ))) * Polynomial.X ^ N +
            Polynomial.C (-u⁻¹)) := by
        dsimp only [PR, monomialPullbackPoly]
        rw [show (N + a).toNat = 2 * N by omega, show (N - a).toNat = 0 by omega]
        simp only [pow_zero, mul_one, map_neg, map_mul]; ring
      have hlc : PR.leadingCoeff = u := by
        rw [hPR]
        exact leadingCoeff_C_mul_X_pow_add hu_pos.ne'
          (hdeg_tail _ _ _ _ _ _ _ (by omega) (by omega) (by omega) hN_pos)
      have hev0 : PR.eval 0 = -u⁻¹ := by
        rw [hPR]
        simp [zero_pow (by omega : 2 * N ≠ 0), zero_pow (by omega : (N + b).toNat ≠ 0),
          zero_pow (by omega : (N - b).toNat ≠ 0), zero_pow (by omega : N ≠ 0)]
      rw [hlc, hev0, mul_neg, mul_inv_cancel₀ hu_pos.ne']

/-- Case `|a| = |b| ≥ 1`: `A X^(2N) - 5 C X^N + B` cannot be `c * G²` in `ℂ[X]` when
`A ≠ 0, B ≠ 0, (5 C)² ≠ 4 A B`. -/
private lemma quad_trinomial_not_sq_complex {N C : ℕ} (hN : 1 ≤ N) {A B : ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hdisc : (5 * (C : ℝ)) ^ 2 ≠ 4 * A * B)
    {c : ℂ} {G : Polynomial ℂ}
    (hsq : (Polynomial.C A * Polynomial.X ^ (2 * N) - Polynomial.C (5 * (C : ℝ)) * Polynomial.X ^ N +
        Polynomial.C B).map (algebraMap ℝ ℂ) = Polynomial.C c * G ^ 2) : False := by
  have hP_C : Polynomial.C (A : ℂ) * Polynomial.X ^ (2 * N) -
      Polynomial.C (5 * (C : ℂ)) * Polynomial.X ^ N + Polynomial.C (B : ℂ) =
      Polynomial.C c * G ^ 2 := by
    simpa [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow] using hsq
  have hA_C : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  have hP_deg : (Polynomial.C c * G ^ 2).natDegree = 2 * N := by
    rw [← hP_C]
    have hlt1 : (Polynomial.C (5 * (C : ℂ)) * Polynomial.X ^ N).degree < ((2 * N : ℕ) : WithBot ℕ) :=
      degree_C_mul_X_pow_lt _ (by omega)
    have hlt2 : (Polynomial.C (B : ℂ)).degree < ((2 * N : ℕ) : WithBot ℕ) :=
      lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (show 0 < 2 * N by omega))
    have htail : (-Polynomial.C (5 * (C : ℂ)) * Polynomial.X ^ N + Polynomial.C (B : ℂ)).degree <
        ((2 * N : ℕ) : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ hlt2)
      rwa [neg_mul, Polynomial.degree_neg]
    have hdeg_lead : (Polynomial.C (A : ℂ) * Polynomial.X ^ (2 * N)).degree = ((2 * N : ℕ) : WithBot ℕ) :=
      Polynomial.degree_C_mul_X_pow (2 * N) hA_C
    have hdeg_eq : (Polynomial.C (A : ℂ) * Polynomial.X ^ (2 * N) -
        Polynomial.C (5 * (C : ℂ)) * Polynomial.X ^ N + Polynomial.C (B : ℂ)).degree =
        ((2 * N : ℕ) : WithBot ℕ) := by
      have hrew : Polynomial.C (A : ℂ) * Polynomial.X ^ (2 * N) -
          Polynomial.C (5 * (C : ℂ)) * Polynomial.X ^ N + Polynomial.C (B : ℂ) =
          Polynomial.C (A : ℂ) * Polynomial.X ^ (2 * N) +
            (-Polynomial.C (5 * (C : ℂ)) * Polynomial.X ^ N + Polynomial.C (B : ℂ)) := by ring
      rw [hrew, Polynomial.degree_add_eq_left_of_degree_lt (by rwa [hdeg_lead]), hdeg_lead]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq
  have hc_ne : c ≠ 0 := by
    intro h; rw [h, map_zero, zero_mul, Polynomial.natDegree_zero] at hP_deg; omega
  have hG_ne : G ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num), mul_zero, Polynomial.natDegree_zero] at hP_deg; omega
  have hG_deg_pos : 0 < G.natDegree := by
    rw [Polynomial.natDegree_C_mul hc_ne, Polynomial.natDegree_pow] at hP_deg
    have : 2 * G.natDegree = 2 * N := hP_deg
    omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root G (by
    rw [Polynomial.degree_eq_natDegree hG_ne]; exact_mod_cast hG_deg_pos.ne')
  have hval : (A : ℂ) * z ^ (2 * N) - (5 * (C : ℂ)) * z ^ N + (B : ℂ) = 0 := by
    have := congrArg (Polynomial.eval z) hP_C
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hz.eq_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at this
    exact this
  have hder : (A : ℂ) * ((2 * N : ℕ) : ℂ) * z ^ (2 * N - 1) -
      (5 * (C : ℂ)) * (N : ℂ) * z ^ (N - 1) = 0 := by
    have hd := congrArg (fun f => (Polynomial.derivative f).eval z) hP_C
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
      Polynomial.derivative_C, Polynomial.derivative_pow,
      add_zero, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hz.eq_zero] at hd
    simpa [mul_assoc] using hd
  have hz_ne : z ≠ 0 := by
    intro h; subst h
    rw [zero_pow (by omega : 2 * N ≠ 0), zero_pow (by omega : N ≠ 0)] at hval
    simp [Complex.ofReal_ne_zero.mpr hB] at hval
  have h2Az : 2 * (A : ℂ) * z ^ N = 5 * (C : ℂ) := by
    have hpow1 : z ^ (2 * N - 1) * z = z ^ (2 * N) := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hpow2 : z ^ (N - 1) * z = z ^ N := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hN_C : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hzN_ne : z ^ N ≠ 0 := pow_ne_zero N hz_ne
    have hfac : ((N : ℂ) * z ^ N) * (2 * (A : ℂ) * z ^ N - 5 * (C : ℂ)) = 0 := by
      have h2N : ((2 * N : ℕ) : ℂ) = 2 * (N : ℂ) := by push_cast; ring
      have hpow_sq : z ^ (2 * N) = z ^ N * z ^ N := by rw [← pow_add, two_mul]
      calc ((N : ℂ) * z ^ N) * (2 * (A : ℂ) * z ^ N - 5 * (C : ℂ))
          = (A : ℂ) * ((2 * N : ℕ) : ℂ) * (z ^ (2 * N - 1) * z) -
              (5 * (C : ℂ)) * (N : ℂ) * (z ^ (N - 1) * z) := by
            rw [h2N, hpow1, hpow2, hpow_sq]; ring
        _ = ((A : ℂ) * ((2 * N : ℕ) : ℂ) * z ^ (2 * N - 1) -
              (5 * (C : ℂ)) * (N : ℂ) * z ^ (N - 1)) * z := by ring
        _ = 0 := by rw [hder, zero_mul]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hN_C hzN_ne))
  have hdisc_C : (5 * (C : ℂ)) ^ 2 = 4 * (A : ℂ) * (B : ℂ) := by
    have hpow_sq : z ^ (2 * N) = (z ^ N) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [hpow_sq] at hval
    linear_combination (2 * (A : ℂ) * z ^ N - 5 * (C : ℂ)) * h2Az - 4 * (A : ℂ) * hval
  exact hdisc (by exact_mod_cast hdisc_C)

private lemma monomialPullbackPoly_balanced_not_sq {C i j : ℕ} {s : ℤ}
    (hC : 1 ≤ C) (hi : 1 ≤ i) (hij : i ≤ j) (hpar : (i + j) % 2 = 1)
    (hs : s = (-1 : ℤ) ^ i) {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) (heq_abs : a.natAbs = b.natAbs)
    {c : ℂ} {G : Polynomial ℂ}
    (hsq : (monomialPullbackPoly C s (qSqrt5ToReal (phi ^ (i + j)))
      (qSqrt5ToReal (phi ^ (j - i))) a b).map (algebraMap ℝ ℂ) = Polynomial.C c * G ^ 2) : False := by
  set u := qSqrt5ToReal (phi ^ (i + j))
  set v := qSqrt5ToReal (phi ^ (j - i))
  set N : ℕ := max a.natAbs b.natAbs
  have hN_eq : N = a.natAbs := max_eq_left heq_abs.symm.le
  have hN_pos : 1 ≤ N := by
    rcases hab with ha | hb
    · exact Nat.le_trans (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha)) (le_max_left _ _)
    · exact Nat.le_trans (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hb)) (le_max_right _ _)
  have hs_cases : s = 1 ∨ s = -1 := by rw [hs]; exact neg_one_pow_eq_or ℤ i
  have hu_gt_v : v < u := by
    dsimp only [u, v]; rw [map_pow, map_pow]
    exact pow_lt_pow_right₀ qSqrt5ToReal_phi_gt_one (by omega)
  have hv_ge1 : 1 ≤ v := by
    dsimp only [v]; rw [map_pow]; exact one_le_pow₀ qSqrt5ToReal_phi_gt_one.le
  have hu_gt1 : 1 < u := lt_of_le_of_lt hv_ge1 hu_gt_v
  have huInv_pos : 0 < u⁻¹ := inv_pos.mpr (by linarith)
  have hvInv_pos : 0 < v⁻¹ := inv_pos.mpr (by linarith)
  have huInv_lt_vInv : u⁻¹ < v⁻¹ := inv_strictAnti₀ (by linarith) hu_gt_v
  have huInv_lt1 : u⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu_gt1
  have hvInv_le1 : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv_ge1
  have h25_ne_20 (m : ℕ) : (5 * (C : ℝ)) ^ 2 ≠ 20 * (Nat.fib m : ℝ) ^ 2 := by
    intro h
    have hq : (5 : ℚ) * (C : ℚ) ^ 2 = 4 * (Nat.fib m : ℚ) ^ 2 := by
      have hR : (5 : ℝ) * (C : ℝ) ^ 2 = 4 * (Nat.fib m : ℝ) ^ 2 := by linarith
      exact_mod_cast hR
    have hC_ne : (C : ℚ) ≠ 0 := by exact_mod_cast (by omega : C ≠ 0)
    have h5sq : IsSquare (5 : ℚ) := ⟨2 * (Nat.fib m : ℚ) / C, by field_simp [hC_ne]; linarith⟩
    exact (by decide : Nat.Prime 5).not_isSquare (Rat.isSquare_natCast_iff.mp h5sq)
  have h_u_div_v : u / v = qSqrt5ToReal (phi ^ (2 * i)) := by
    dsimp only [u, v]
    rw [← map_div₀, show phi ^ (i + j) / phi ^ (j - i) = phi ^ (2 * i) by
      rw [div_eq_iff (pow_ne_zero _ phi_ne_zero), ← pow_add]; congr 1; omega]
  have h_u_mul_v : u * v = qSqrt5ToReal (phi ^ (2 * j)) := by
    dsimp only [u, v]; rw [← map_mul, ← pow_add]; congr 2; omega
  have h_sum_2i : qSqrt5ToReal (phi ^ (2 * i)) + (qSqrt5ToReal (phi ^ (2 * i)))⁻¹ =
      5 * (Nat.fib i : ℝ) ^ 2 + 2 * (s : ℝ) := by
    have h := congrArg qSqrt5ToReal (phi_zpow_sum_even i)
    simp only [map_sub, map_add, map_mul, map_inv₀, map_ofNat, map_natCast, map_neg, map_one,
      map_pow] at h
    have hs_r : (s : ℝ) = (-1 : ℝ) ^ i := by rw [hs]; push_cast; rfl
    rw [map_pow, ← inv_pow, hs_r]
    linarith
  have h_sum_2j : qSqrt5ToReal (phi ^ (2 * j)) + (qSqrt5ToReal (phi ^ (2 * j)))⁻¹ =
      5 * (Nat.fib j : ℝ) ^ 2 - 2 * (s : ℝ) := by
    have h := congrArg qSqrt5ToReal (phi_zpow_sum_even j)
    simp only [map_sub, map_add, map_mul, map_inv₀, map_ofNat, map_natCast, map_neg, map_one,
      map_pow] at h
    have hs_r : (s : ℝ) = (-1 : ℝ) ^ i := by rw [hs]; push_cast; rfl
    have hj_par : (-1 : ℝ) ^ j = -((-1 : ℝ) ^ i) := by
      have h1 : (-1 : ℝ) ^ i * (-1 : ℝ) ^ j = -1 := by
        rw [← pow_add]; exact Odd.neg_one_pow (Nat.odd_iff.mpr hpar)
      have h2 : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
        rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
      calc (-1 : ℝ) ^ j = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) * (-1 : ℝ) ^ j := by rw [h2, one_mul]
        _ = (-1 : ℝ) ^ i * ((-1 : ℝ) ^ i * (-1 : ℝ) ^ j) := mul_assoc _ _ _
        _ = -((-1 : ℝ) ^ i) := by rw [h1, mul_neg_one]
    rw [map_pow, ← inv_pow, hs_r]
    rw [hj_par] at h
    linarith
  have habs : |a| = |b| := by
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, heq_abs]
  rcases abs_eq_abs.mp habs with rfl | h_neg
  · have hAB_prod : 4 * (u - (s : ℝ) * v) * (-(u⁻¹ - (s : ℝ) * v⁻¹)) =
        4 * ((s : ℝ) * (qSqrt5ToReal (phi ^ (2 * i)) + (qSqrt5ToReal (phi ^ (2 * i)))⁻¹) - 2) := by
      have hs2 : (s : ℝ) ^ 2 = 1 := by rcases hs_cases with rfl | rfl <;> norm_num
      have h1 : u * v⁻¹ = qSqrt5ToReal (phi ^ (2 * i)) := by rw [← div_eq_mul_inv, h_u_div_v]
      have h2 : u⁻¹ * v = (qSqrt5ToReal (phi ^ (2 * i)))⁻¹ := by rw [← h_u_div_v, inv_div, div_eq_inv_mul]
      calc 4 * (u - (s : ℝ) * v) * (-(u⁻¹ - (s : ℝ) * v⁻¹))
          = 4 * ((s : ℝ) * (u * v⁻¹ + u⁻¹ * v) - (u * u⁻¹ + (s : ℝ) ^ 2 * (v * v⁻¹))) := by ring
        _ = 4 * ((s : ℝ) * (qSqrt5ToReal (phi ^ (2 * i)) + (qSqrt5ToReal (phi ^ (2 * i)))⁻¹) - 2) := by
            rw [h1, h2, hs2, mul_inv_cancel₀ (by linarith), mul_inv_cancel₀ (by linarith)]; ring
    have hdisc_ba : (5 * (C : ℝ)) ^ 2 ≠ 4 * (u - (s : ℝ) * v) * (-(u⁻¹ - (s : ℝ) * v⁻¹)) := by
      rw [hAB_prod, h_sum_2i]
      rcases hs_cases with rfl | rfl
      · intro h; push_cast at h; exact h25_ne_20 i (by linarith)
      · intro h; push_cast at h; nlinarith
    rcases lt_or_gt_of_ne (show a ≠ 0 by omega) with ha_neg | ha_pos
    · refine quad_trinomial_not_sq_complex hN_pos (A := -(u⁻¹ - (s : ℝ) * v⁻¹)) (B := u - (s : ℝ) * v)
        (by rcases hs_cases with rfl | rfl <;> norm_num <;> linarith)
        (by rcases hs_cases with rfl | rfl <;> norm_num <;> linarith)
        (by convert hdisc_ba using 1; ring) (c := c) (G := G) ?_
      convert hsq using 2
      dsimp only [monomialPullbackPoly]
      change _ = Polynomial.C u * Polynomial.X ^ (N + a).toNat - Polynomial.C u⁻¹ * Polynomial.X ^ (N - a).toNat -
        Polynomial.C (s : ℝ) * (Polynomial.C v * Polynomial.X ^ (N + a).toNat - Polynomial.C v⁻¹ * Polynomial.X ^ (N - a).toNat) -
        Polynomial.C (5 * (C : ℝ)) * Polynomial.X ^ N
      rw [show (N + a).toNat = 0 by omega, show (N - a).toNat = 2 * N by omega]
      simp only [pow_zero, mul_one, map_neg, map_sub, map_mul]; ring
    · refine quad_trinomial_not_sq_complex hN_pos (A := u - (s : ℝ) * v) (B := -(u⁻¹ - (s : ℝ) * v⁻¹))
        (by rcases hs_cases with rfl | rfl <;> norm_num <;> linarith)
        (by rcases hs_cases with rfl | rfl <;> norm_num <;> linarith)
        hdisc_ba (c := c) (G := G) ?_
      convert hsq using 2
      dsimp only [monomialPullbackPoly]
      change _ = Polynomial.C u * Polynomial.X ^ (N + a).toNat - Polynomial.C u⁻¹ * Polynomial.X ^ (N - a).toNat -
        Polynomial.C (s : ℝ) * (Polynomial.C v * Polynomial.X ^ (N + a).toNat - Polynomial.C v⁻¹ * Polynomial.X ^ (N - a).toNat) -
        Polynomial.C (5 * (C : ℝ)) * Polynomial.X ^ N
      rw [show (N + a).toNat = 2 * N by omega, show (N - a).toNat = 0 by omega]
      simp only [pow_zero, mul_one, map_neg, map_sub, map_mul]; ring
  · rw [h_neg] at heq_abs hN_eq hsq
    have hAB_prod : 4 * (u + (s : ℝ) * v⁻¹) * (-(u⁻¹ + (s : ℝ) * v)) =
        4 * (-(s : ℝ) * (qSqrt5ToReal (phi ^ (2 * j)) + (qSqrt5ToReal (phi ^ (2 * j)))⁻¹) - 2) := by
      have hs2 : (s : ℝ) ^ 2 = 1 := by rcases hs_cases with rfl | rfl <;> norm_num
      have h1 : u⁻¹ * v⁻¹ = (qSqrt5ToReal (phi ^ (2 * j)))⁻¹ := by rw [← mul_inv, h_u_mul_v]
      calc 4 * (u + (s : ℝ) * v⁻¹) * (-(u⁻¹ + (s : ℝ) * v))
          = 4 * (-(s : ℝ) * (u * v + u⁻¹ * v⁻¹) - (u * u⁻¹ + (s : ℝ) ^ 2 * (v⁻¹ * v))) := by ring
        _ = 4 * (-(s : ℝ) * (qSqrt5ToReal (phi ^ (2 * j)) + (qSqrt5ToReal (phi ^ (2 * j)))⁻¹) - 2) := by
            rw [h_u_mul_v, h1, hs2, mul_inv_cancel₀ (by linarith), inv_mul_cancel₀ (by linarith)]; ring
    have hdisc_ab : (5 * (C : ℝ)) ^ 2 ≠ 4 * (u + (s : ℝ) * v⁻¹) * (-(u⁻¹ + (s : ℝ) * v)) := by
      rw [hAB_prod, h_sum_2j]
      rcases hs_cases with rfl | rfl
      · intro h; push_cast at h; nlinarith
      · intro h; push_cast at h; exact h25_ne_20 j (by linarith)
    have hN_def' : max (-b).natAbs b.natAbs = N := by rw [← h_neg]
    rcases lt_or_gt_of_ne (show b ≠ 0 by omega) with hb_neg | hb_pos
    · refine quad_trinomial_not_sq_complex hN_pos (A := u + (s : ℝ) * v⁻¹) (B := -(u⁻¹ + (s : ℝ) * v))
        (by rcases hs_cases with rfl | rfl <;> norm_num <;> linarith)
        (by rcases hs_cases with rfl | rfl <;> norm_num <;> linarith)
        hdisc_ab (c := c) (G := G) ?_
      convert hsq using 2
      dsimp only [monomialPullbackPoly]
      rw [hN_def']
      rw [show (N + -b).toNat = 2 * N by omega, show (N - -b).toNat = 0 by omega,
        show (N + b).toNat = 0 by omega, show (N - b).toNat = 2 * N by omega]
      simp only [pow_zero, mul_one, map_neg, map_add, map_mul]; ring
    · refine quad_trinomial_not_sq_complex hN_pos (A := -(u⁻¹ + (s : ℝ) * v)) (B := u + (s : ℝ) * v⁻¹)
        (by rcases hs_cases with rfl | rfl <;> norm_num <;> linarith)
        (by rcases hs_cases with rfl | rfl <;> norm_num <;> linarith)
        (by convert hdisc_ab using 1; ring) (c := c) (G := G) ?_
      convert hsq using 2
      dsimp only [monomialPullbackPoly]
      rw [hN_def']
      rw [show (N + -b).toNat = 0 by omega, show (N - -b).toNat = 2 * N by omega,
        show (N + b).toNat = 2 * N by omega, show (N - b).toNat = 0 by omega]
      simp only [pow_zero, mul_one, map_neg, map_add, map_mul]; ring

private lemma monomialPullbackPoly_map {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (f : F₁ →+* F₂) (C : ℕ) (s : ℤ) (u₀ v₀ : F₁) (a b : ℤ) :
    (monomialPullbackPoly C s u₀ v₀ a b).map f = monomialPullbackPoly C s (f u₀) (f v₀) a b := by
  unfold monomialPullbackPoly
  dsimp only
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, map_inv₀ f, map_intCast f, map_mul f, map_ofNat f, map_natCast f]

/-- **Key Curve-Exclusion Algebra Theorem:**
Over ANY algebraically closed field `L` of char `0`, for ANY ring hom `emb : QSqrt5 →+* L`,
ANY `C ≥ 1`, ANY opposite-parity `(i, j)` (`1 ≤ i ≤ j`, `(i + j) % 2 = 1`, `s = (-1)^i`),
and ANY `(a, b) ≠ (0, 0)`, the polynomial
`P = monomialPullbackPoly C s (emb (phi ^ (i + j))) (emb (phi ^ (j - i))) a b`
satisfies `P.eval 0 ≠ 0` and has at least one root `t₀ ∈ L` with `t₀ ≠ 0` and
`Odd (P.rootMultiplicity t₀)`. -/
theorem exists_odd_root_of_monomial_pullback
    {L : Type*} [Field L] [IsAlgClosed L] [CharZero L]
    (emb : QSqrt5 →+* L) {C i j : ℕ} {s : ℤ}
    (hC : 1 ≤ C) (hi : 1 ≤ i) (hij : i ≤ j) (hpar : (i + j) % 2 = 1)
    (hs : s = (-1 : ℤ) ^ i) {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) :
    let u₀ := emb (phi ^ (i + j))
    let v₀ := emb (phi ^ (j - i))
    let P := monomialPullbackPoly C s u₀ v₀ a b
    P.eval 0 ≠ 0 ∧ ∃ t₀ : L, t₀ ≠ 0 ∧ Odd (P.rootMultiplicity t₀) := by
  intro u₀ v₀ P
  let uQ : QSqrt5 := phi ^ (i + j)
  let vQ : QSqrt5 := phi ^ (j - i)
  let P0 : Polynomial QSqrt5 := monomialPullbackPoly C s uQ vQ a b
  have hP_map : P = P0.map emb := (monomialPullbackPoly_map emb C s uQ vQ a b).symm
  have hs_cases : s = 1 ∨ s = -1 := by rw [hs]; exact neg_one_pow_eq_or ℤ i
  let PR : Polynomial ℝ := P0.map qSqrt5ToReal
  have hPR_eq : PR = monomialPullbackPoly C s (qSqrt5ToReal uQ) (qSqrt5ToReal vQ) a b :=
    monomialPullbackPoly_map qSqrt5ToReal C s uQ vQ a b
  have hPR_eval0_ne : PR.eval 0 ≠ 0 := by
    rw [hPR_eq]; exact monomialPullbackPoly_real_eval0_ne hi hij hs_cases hab
  have hP0_eval0_ne : P0.eval 0 ≠ 0 := by
    intro h
    apply hPR_eval0_ne
    have := congrArg qSqrt5ToReal h
    simpa only [PR, Polynomial.eval_map, Polynomial.eval₂_at_zero, map_zero,
      Polynomial.coeff_zero_eq_eval_zero] using this
  have hP_eval0_ne : P.eval 0 ≠ 0 := by
    rw [hP_map]
    intro h
    apply hP0_eval0_ne
    apply emb.injective
    simpa only [Polynomial.eval_map, Polynomial.eval₂_at_zero, map_zero,
      Polynomial.coeff_zero_eq_eval_zero] using h
  -- Prove `PR.map (algebraMap ℝ ℂ)` is not `C c * G²`
  have hnot_sq_C : ¬ ∃ (c : ℂ) (G : Polynomial ℂ),
      PR.map (algebraMap ℝ ℂ) = Polynomial.C c * G ^ 2 := by
    rintro ⟨c, G, hsq⟩
    by_cases hne : a.natAbs ≠ b.natAbs
    · have hpos := real_poly_lc_mul_eval_zero_pos_of_complex_sq hPR_eval0_ne hsq
      have hneg := monomialPullbackPoly_unbalanced_lc_mul_eval0_neg (C := C) (i := i) (j := j) hs_cases hne
      rw [hPR_eq] at hpos
      linarith
    · push Not at hne
      rw [hPR_eq] at hsq
      exact monomialPullbackPoly_balanced_not_sq hC hi hij hpar hs hab hne hsq
  -- Lift `AlgebraicClosure QSqrt5` into both `L` and `ℂ`
  refine ⟨hP_eval0_ne, ?_⟩
  classical
  let AC := AlgebraicClosure QSqrt5
  let : Algebra QSqrt5 L := emb.toAlgebra
  let toL : AC →ₐ[QSqrt5] L := IsAlgClosed.lift (R := QSqrt5) (S := AC) (M := L)
  let qToC : QSqrt5 →+* ℂ := (algebraMap ℝ ℂ).comp qSqrt5ToReal
  let : Algebra QSqrt5 ℂ := qToC.toAlgebra
  let toC : AC →ₐ[QSqrt5] ℂ := IsAlgClosed.lift (R := QSqrt5) (S := AC) (M := ℂ)
  let PAC : Polynomial AC := P0.map (algebraMap QSqrt5 AC)
  have hPAC_ne : PAC ≠ 0 := by
    intro h
    apply hP0_eval0_ne
    have : P0 = 0 := Polynomial.map_injective _ (algebraMap QSqrt5 AC).injective
      (h.trans (Polynomial.map_zero _).symm)
    rw [this, Polynomial.eval_zero]
  have hsplit := IsAlgClosed.splits PAC
  have hprod_eq := hsplit.eq_prod_roots
  have hP_eq_toL : P = PAC.map toL.toRingHom := by
    rw [hP_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun x => (toL.commutes x).symm
  have hP_roots_eq : P.roots = PAC.roots.map toL := by
    have hP_prod : P = Polynomial.C (toL PAC.leadingCoeff) *
        (PAC.roots.map (fun r => Polynomial.X - Polynomial.C (toL r))).prod := by
      rw [hP_eq_toL]
      conv_lhs => rw [hprod_eq]
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
      congr 1
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => ?_)
      simp
    have hlc_ne : toL PAC.leadingCoeff ≠ 0 :=
      (map_ne_zero toL).mpr (Polynomial.leadingCoeff_ne_zero.mpr hPAC_ne)
    rw [hP_prod, Polynomial.roots_C_mul _ hlc_ne,
      Polynomial.roots_multiset_prod _ (by
        intro h0
        obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp h0
        exact Polynomial.X_sub_C_ne_zero _ hr)]
    simp only [Multiset.bind_map, Polynomial.roots_X_sub_C]
    simp
  by_contra hno
  push Not at hno
  have heven_AC : ∀ r : AC, Even (PAC.rootMultiplicity r) := by
    intro r
    have hmult_eq : P.rootMultiplicity (toL r) = PAC.rootMultiplicity r := by
      rw [← Polynomial.count_roots, ← Polynomial.count_roots, hP_roots_eq]
      exact Multiset.count_map_eq_count' (⇑toL) PAC.roots toL.injective r
    by_cases h0 : toL r = 0
    · have hr0 : r = 0 := toL.injective (by rwa [map_zero])
      subst hr0
      have hroot0 : ¬ PAC.IsRoot 0 := by
        intro h
        have hL : P.eval 0 = 0 := by
          rw [hP_eq_toL, ← map_zero toL.toRingHom, Polynomial.eval_map_apply, h, map_zero]
        exact hP_eval0_ne hL
      rw [Polynomial.rootMultiplicity_eq_zero hroot0]
      exact Even.zero
    · rw [← hmult_eq]
      exact Nat.not_odd_iff_even.mp (hno (toL r) h0)
  let G_AC : Polynomial AC :=
    (PAC.roots.toFinset).prod fun r => (Polynomial.X - Polynomial.C r) ^ (PAC.rootMultiplicity r / 2)
  have hPAC_sq : PAC = Polynomial.C PAC.leadingCoeff * G_AC ^ 2 := by
    conv_lhs => rw [hprod_eq]
    congr 1
    dsimp only [G_AC]
    rw [← Finset.prod_pow]
    have h_mset : PAC.roots = PAC.roots.toFinset.val.bind (fun r => Multiset.replicate (PAC.rootMultiplicity r) r) := by
      ext r
      rw [Multiset.count_bind]
      by_cases hr : r ∈ PAC.roots
      · have hr' : r ∈ PAC.roots.toFinset := Multiset.mem_toFinset.mpr hr
        rw [← Finset.sum_eq_multiset_sum, Finset.sum_eq_single r]
        · simp [Polynomial.count_roots]
        · intro x _ hne; simp [Multiset.count_replicate, hne]
        · intro h; exact absurd hr' h
      · have hzero : PAC.roots.count r = 0 := Multiset.count_eq_zero.mpr hr
        rw [hzero, ← Finset.sum_eq_multiset_sum]
        symm
        apply Finset.sum_eq_zero
        intro x hx
        have hne : x ≠ r := fun h => hr (h ▸ Multiset.mem_toFinset.mp hx)
        simp [Multiset.count_replicate, hne]
    conv_lhs => rw [h_mset, Multiset.map_bind, Multiset.prod_bind]
    rw [← Finset.prod_eq_multiset_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Multiset.map_replicate, Multiset.prod_replicate, ← pow_mul]
    congr 1
    obtain ⟨m, hm⟩ := heven_AC r
    omega
  have hPR_C_sq : PR.map (algebraMap ℝ ℂ) =
      Polynomial.C (toC PAC.leadingCoeff) * (G_AC.map toC.toRingHom) ^ 2 := by
    have hcomp : PR.map (algebraMap ℝ ℂ) = PAC.map toC.toRingHom := by
      dsimp only [PR, PAC]
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1; exact RingHom.ext fun x => (toC.commutes x).symm
    conv_lhs => rw [hcomp, hPAC_sq]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow]
    rfl
  exact hnot_sq_C ⟨toC PAC.leadingCoeff, G_AC.map toC.toRingHom, hPR_C_sq⟩

end TwoBand.A245046.K3
