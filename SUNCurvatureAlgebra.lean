/-
Copyright 2026 Elias Oulad Brahim and ToposLang / PLQ Authors.
Licensed under the Apache License, Version 2.0.

SUNCurvatureAlgebra.lean
Unconditional, sorry-free construction of `LieBasisData (SUN N) (N ^ 2 - 1)` and
`CurvaturePolynomialAlgebra (SUN N)` for ALL `N ≥ 2`.

Implements Track 2 Part B:
  1. Canonical Ad-invariant inner product `⟨X, Y⟩ = -2 * Re(Tr(X Y))` on `LieSU N` and
     explicit orthonormal Gell-Mann–type basis `sunBasis N : Fin (N ^ 2 - 1) → LieSU N`
     consisting of:
       - `N * (N - 1) / 2` real antisymmetric off-diagonal generators `(1/2)(E_{ij} - E_{ji})` (`i < j`),
       - `N * (N - 1) / 2` imaginary symmetric off-diagonal generators `(i/2)(E_{ij} + E_{ji})` (`i < j`),
       - `N - 1` traceless diagonal Cartan generators
         `(i / √(2 k (k + 1))) diag(1, …, 1, -k, 0, …, 0)` (`1 ≤ k ≤ N - 1`).
     Proves `orthonormal`, `expand`, `lie_inner_pos`, `lie_inner_ad_inv`, `lie_inner_ad_skew`,
     and `Module.finrank ℝ (LieSU N) = N ^ 2 - 1`.
  2. Minimal `𝔰𝔲(2)`-triple normalization: top-left `(0, 1)` triple with `⟨X, X⟩ = 1` and
     universal spectral lower bound `1 ≤ ⟨X', X'⟩` for every nonzero `𝔰𝔲(2)`-triple in `LieSU N`.
  3. Adjoint Casimir identity `Tr(ad_X ∘ ad_Y) = -N * ⟨X, Y⟩` via exact real-basis trace
     comparison on `M_N(ℂ) = LieSU N ⊕ I • LieSU N ⊕ ℝ • 1 ⊕ ℝ • (I • 1)` vs `{E_{ij}, I • E_{ij}}`.
  4. Local homeomorphism and one-parameter subgroup bijection for `sunExp N : LieSU N → SUN N`.
  5. `sunLieBasisData N : LieBasisData (SUN N) (N ^ 2 - 1)` and
     `sunCurvaturePolynomialAlgebra N : CurvaturePolynomialAlgebra (SUN N)` via
     `CurvatureJetConstructive.buildCurvaturePolynomialAlgebra`.
-/

import Mathlib
import MillenniumYangMills
import CompactLieGroupsSimplicity
import SUNCompactSimpleLieGroup
import CurvatureJetAlgebraConstructive

noncomputable section

open scoped Matrix BigOperators Classical ContDiff
open YangMills YangMills.LieGroups YangMills.SUNGroup YangMills.CurvatureJetConstructive

namespace YangMills.SUNCurvature

/-! ============================================================================
    SECTION 1: CANONICAL AD-INVARIANT INNER PRODUCT ON `LieSU N`
    ============================================================================ -/

/-- Inner product function on `LieSU N`: `⟨X, Y⟩ = -2 * Re(Tr(X Y))`. -/
def sunInnerFun (N : ℕ) (X Y : LieSU N) : ℝ :=
  -2 * (Matrix.trace (X.1 * Y.1)).re

/-- Canonical Ad-invariant real bilinear inner product on `LieSU N`. -/
def sunInner (N : ℕ) : LieSU N →ₗ[ℝ] LieSU N →ₗ[ℝ] ℝ where
  toFun X :=
    { toFun := fun Y => sunInnerFun N X Y
      map_add' := fun Y Z => by
        simp only [sunInnerFun, Submodule.coe_add, Matrix.trace_add,
          Complex.add_re, mul_add]
      map_smul' := fun c Y => by
        simp only [sunInnerFun, SetLike.val_smul, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, RingHom.id_apply]
        ring }
  map_add' X₁ X₂ := by
    ext Y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, sunInnerFun,
      Submodule.coe_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re, mul_add]
  map_smul' c X := by
    ext Y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply, sunInnerFun, SetLike.val_smul, Matrix.smul_mul, Matrix.trace_smul,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring

theorem sunInner_symm (N : ℕ) (X Y : LieSU N) : sunInner N X Y = sunInner N Y X := by
  simp only [sunInner, LinearMap.coe_mk, AddHom.coe_mk, sunInnerFun]
  rw [Matrix.trace_mul_comm]

theorem sunInner_self_eq_sum_sq (N : ℕ) (X : LieSU N) :
    sunInner N X X = 2 * ∑ i : Fin N, ∑ j : Fin N, ‖X.1 i j‖ ^ 2 := by
  have h_skew : star X.1 = -X.1 := X.2.1
  simp only [sunInner, LinearMap.coe_mk, AddHom.coe_mk, sunInnerFun]
  have h_eq : Matrix.trace (X.1 * X.1) = - Matrix.trace (star X.1 * X.1) := by
    calc Matrix.trace (X.1 * X.1)
        = Matrix.trace (-(-X.1) * X.1) := by rw [neg_neg]
      _ = Matrix.trace (-star X.1 * X.1) := by rw [h_skew]
      _ = - Matrix.trace (star X.1 * X.1) := by rw [Matrix.neg_mul, Matrix.trace_neg]
  rw [h_eq, Complex.neg_re]
  have h_lhs : -2 * -(Matrix.trace (star X.1 * X.1)).re =
      2 * (Matrix.trace (star X.1 * X.1)).re := by ring
  rw [h_lhs]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, RCLike.star_def,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem sunInner_pos (N : ℕ) (X : LieSU N) (hX : X ≠ 0) : 0 < sunInner N X X := by
  rw [sunInner_self_eq_sum_sq]
  have h_val : X.1 ≠ 0 := fun h => hX (Subtype.ext h)
  have h_ex : ∃ i j : Fin N, X.1 i j ≠ 0 := by
    by_contra h_all
    push Not at h_all
    exact h_val (Matrix.ext fun i j => h_all i j)
  obtain ⟨i₀, j₀, hij⟩ := h_ex
  have h_pos_ij : 0 < ‖X.1 i₀ j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hij)
  have h_inner : ‖X.1 i₀ j₀‖ ^ 2 ≤ ∑ j : Fin N, ‖X.1 i₀ j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖X.1 i₀ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j₀)
  have h_outer : ∑ j : Fin N, ‖X.1 i₀ j‖ ^ 2 ≤ ∑ i : Fin N, ∑ j : Fin N, ‖X.1 i j‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ∑ j : Fin N, ‖X.1 i j‖ ^ 2)
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i₀)
  linarith

theorem sunInner_ad_inv (N : ℕ) (g : SUN N) (X Y : LieSU N) :
    sunInner N (sunAdjointLin N g X) (sunAdjointLin N g Y) = sunInner N X Y := by
  simp only [sunInner, LinearMap.coe_mk, AddHom.coe_mk, sunInnerFun, sunAdjointLin, sunAdjoint]
  have hg_u : star g.1 * g.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  have h_tr : Matrix.trace ((g.1 * X.1 * star g.1) * (g.1 * Y.1 * star g.1)) =
      Matrix.trace (X.1 * Y.1) := by
    calc Matrix.trace ((g.1 * X.1 * star g.1) * (g.1 * Y.1 * star g.1))
        = Matrix.trace (g.1 * (X.1 * ((star g.1 * g.1) * (Y.1 * star g.1)))) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (g.1 * (X.1 * (Y.1 * star g.1))) := by rw [hg_u, Matrix.one_mul]
      _ = Matrix.trace (X.1 * (Y.1 * star g.1) * g.1) := by rw [Matrix.trace_mul_comm]
      _ = Matrix.trace (X.1 * (Y.1 * (star g.1 * g.1))) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (X.1 * Y.1) := by rw [hg_u, Matrix.mul_one]
  rw [h_tr]

theorem sunInner_ad_skew (N : ℕ) (Y X Z : LieSU N) :
    sunInner N ⁅Y, X⁆ Z + sunInner N X ⁅Y, Z⁆ = 0 := by
  simp only [sunInner, LinearMap.coe_mk, AddHom.coe_mk, sunInnerFun]
  have h_tr : Matrix.trace ((Y.1 * X.1 - X.1 * Y.1) * Z.1) +
      Matrix.trace (X.1 * (Y.1 * Z.1 - Z.1 * Y.1)) = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
    have h1 : Matrix.trace (Y.1 * X.1 * Z.1) = Matrix.trace (X.1 * (Z.1 * Y.1)) := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm Y.1, Matrix.mul_assoc]
    have h2 : Matrix.trace (X.1 * Y.1 * Z.1) = Matrix.trace (X.1 * (Y.1 * Z.1)) := by
      rw [Matrix.mul_assoc]
    rw [h1, h2]
    ring
  have h_re := congrArg Complex.re h_tr
  simp only [Complex.add_re, Complex.zero_re] at h_re
  change -2 * (Matrix.trace ((Y.1 * X.1 - X.1 * Y.1) * Z.1)).re +
      -2 * (Matrix.trace (X.1 * (Y.1 * Z.1 - Z.1 * Y.1))).re = 0
  linarith

/-! ============================================================================
    SECTION 2: ORTHONORMAL GELL-MANN–TYPE BASIS FOR `LieSU N`
    ============================================================================ -/

/-- Canonical index type for the `N^2 - 1` orthonormal Gell-Mann generators of `LieSU N`. -/
inductive SUNIdx (N : ℕ) : Type where
  | realOff (p : { q : Fin N × Fin N // q.1 < q.2 })
  | imagOff (p : { q : Fin N × Fin N // q.1 < q.2 })
  | cartan (k : Fin (N - 1))
  deriving DecidableEq

/-- Explicit equivalence `SUNIdx N ≃ {q | q.1 < q.2} ⊕ {q | q.1 < q.2} ⊕ Fin (N - 1)`. -/
def sunIdxSumEquiv (N : ℕ) :
    SUNIdx N ≃ { q : Fin N × Fin N // q.1 < q.2 } ⊕ { q : Fin N × Fin N // q.1 < q.2 } ⊕ Fin (N - 1) where
  toFun
    | .realOff p => Sum.inl p
    | .imagOff p => Sum.inr (Sum.inl p)
    | .cartan k => Sum.inr (Sum.inr k)
  invFun
    | Sum.inl p => .realOff p
    | Sum.inr (Sum.inl p) => .imagOff p
    | Sum.inr (Sum.inr k) => .cartan k
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | (_ | _) <;> rfl

instance (N : ℕ) : Fintype (SUNIdx N) :=
  Fintype.ofEquiv _ (sunIdxSumEquiv N).symm

theorem card_sunIdx (N : ℕ) [Fact (2 ≤ N)] : Fintype.card (SUNIdx N) = N ^ 2 - 1 := by
  have hN : 2 ≤ N := Fact.out
  have h_sum : Fintype.card (SUNIdx N) =
      2 * Fintype.card { q : Fin N × Fin N // q.1 < q.2 } + (N - 1) := by
    rw [Fintype.card_congr (sunIdxSumEquiv N), Fintype.card_sum, Fintype.card_sum,
      Fintype.card_fin]
    ring
  have h_gt : Fintype.card { q : Fin N × Fin N // q.2 < q.1 } =
      Fintype.card { q : Fin N × Fin N // q.1 < q.2 } :=
    Fintype.card_congr
      { toFun := fun ⟨(a, b), h⟩ => ⟨(b, a), h⟩
        invFun := fun ⟨(a, b), h⟩ => ⟨(b, a), h⟩
        left_inv := fun ⟨(_, _), _⟩ => rfl
        right_inv := fun ⟨(_, _), _⟩ => rfl }
  have h_eq : Fintype.card { q : Fin N × Fin N // q.1 = q.2 } = N := by
    have e : { q : Fin N × Fin N // q.1 = q.2 } ≃ Fin N :=
      { toFun := fun ⟨(a, _), _⟩ => a
        invFun := fun a => ⟨(a, a), rfl⟩
        left_inv := fun ⟨(a, b), h⟩ => by
          dsimp only at h ⊢
          subst h; rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  have h_part : Fintype.card (Fin N × Fin N) =
      Fintype.card { q : Fin N × Fin N // q.1 < q.2 } +
      Fintype.card { q : Fin N × Fin N // q.2 < q.1 } +
      Fintype.card { q : Fin N × Fin N // q.1 = q.2 } := by
    have e : Fin N × Fin N ≃
        { q : Fin N × Fin N // q.1 < q.2 } ⊕
        { q : Fin N × Fin N // q.2 < q.1 } ⊕
        { q : Fin N × Fin N // q.1 = q.2 } :=
      { toFun := fun q =>
          if h1 : q.1 < q.2 then Sum.inl ⟨q, h1⟩
          else if h2 : q.2 < q.1 then Sum.inr (Sum.inl ⟨q, h2⟩)
          else Sum.inr (Sum.inr ⟨q, le_antisymm (not_lt.mp h2) (not_lt.mp h1)⟩)
        invFun := fun
          | Sum.inl ⟨q, _⟩ => q
          | Sum.inr (Sum.inl ⟨q, _⟩) => q
          | Sum.inr (Sum.inr ⟨q, _⟩) => q
        left_inv := fun q => by dsimp only; split_ifs <;> rfl
        right_inv := fun x => by
          rcases x with ⟨q, h1⟩ | (⟨q, h2⟩ | ⟨q, h3⟩)
          · simp [h1]
          · simp [not_lt_of_gt h2, h2]
          · simp [h3] }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, add_assoc]
  rw [Fintype.card_prod, Fintype.card_fin, h_gt, h_eq] at h_part
  rw [h_sum]
  have hsq : N ^ 2 = N * N := sq N
  omega

/-- Canonical equivalence `SUNIdx N ≃ Fin (N ^ 2 - 1)`. -/
def sunIdxEquiv (N : ℕ) [Fact (2 ≤ N)] : SUNIdx N ≃ Fin (N ^ 2 - 1) :=
  Fintype.equivFinOfCardEq (card_sunIdx N)

/-- Normalization scalar `1 / √(2 m (m + 1))` for Cartan generator with `m = k + 1`. -/
def cartanScale (m : ℕ) : ℝ :=
  1 / Real.sqrt (2 * (m : ℝ) * ((m : ℝ) + 1))

theorem cartanScale_sq (m : ℕ) (hm : 1 ≤ m) :
    cartanScale m ^ 2 = 1 / (2 * (m : ℝ) * ((m : ℝ) + 1)) := by
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) * ((m : ℝ) + 1) := by positivity
  unfold cartanScale
  rw [div_pow, one_pow, Real.sq_sqrt hm_pos.le]

theorem cartanScale_pos (m : ℕ) (hm : 1 ≤ m) : 0 < cartanScale m := by
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) * ((m : ℝ) + 1) := by positivity
  exact div_pos one_pos (Real.sqrt_pos.mpr hm_pos)

/-- Diagonal entry function of the `k`-th Cartan generator (`m = k + 1`). -/
def cartanDiag (N : ℕ) (k : Fin (N - 1)) (r : Fin N) : ℝ :=
  let m : ℕ := k.val + 1
  let c : ℝ := cartanScale m
  if r.val < m then c else if r.val = m then -(m : ℝ) * c else 0

/-- Matrix realizing a Gell-Mann generator in `LieSU N`. -/
def sunBasisMat (N : ℕ) : SUNIdx N → Matrix (Fin N) (Fin N) ℂ
  | .realOff ⟨(i, j), _⟩ =>
      Matrix.of fun r c =>
        if r = i ∧ c = j then (1 / 2 : ℂ)
        else if r = j ∧ c = i then (-1 / 2 : ℂ)
        else 0
  | .imagOff ⟨(i, j), _⟩ =>
      Matrix.of fun r c =>
        if r = i ∧ c = j then Complex.I / 2
        else if r = j ∧ c = i then Complex.I / 2
        else 0
  | .cartan k =>
      Matrix.diagonal fun r => (cartanDiag N k r : ℂ) * Complex.I

theorem sunBasisMat_mem (N : ℕ) (idx : SUNIdx N) : sunBasisMat N idx ∈ LieSU N := by
  cases idx with
  | realOff p =>
    rcases p with ⟨⟨i, j⟩, hij⟩
    have hne : i ≠ j := ne_of_lt hij
    refine ⟨?_, ?_⟩
    · ext r c
      change star (sunBasisMat N (.realOff ⟨(i, j), hij⟩) c r) =
        -sunBasisMat N (.realOff ⟨(i, j), hij⟩) r c
      by_cases hri : r = i <;> by_cases hrj : r = j <;>
        by_cases hci : c = i <;> by_cases hcj : c = j <;>
        simp [sunBasisMat, hri, hrj, hci, hcj, hne, hne.symm]
      all_goals norm_num
    · simp only [sunBasisMat, Matrix.trace, Matrix.diag, Matrix.of_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hri : r = i
      · simp [hri, hne]
      · by_cases hrj : r = j <;> simp [hri, hrj, hne.symm]
  | imagOff p =>
    rcases p with ⟨⟨i, j⟩, hij⟩
    have hne : i ≠ j := ne_of_lt hij
    refine ⟨?_, ?_⟩
    · ext r c
      change star (sunBasisMat N (.imagOff ⟨(i, j), hij⟩) c r) =
        -sunBasisMat N (.imagOff ⟨(i, j), hij⟩) r c
      by_cases hri : r = i <;> by_cases hrj : r = j <;>
        by_cases hci : c = i <;> by_cases hcj : c = j <;>
        simp [sunBasisMat, hri, hrj, hci, hcj, hne, hne.symm, Complex.conj_I]
      all_goals ring
    · simp only [sunBasisMat, Matrix.trace, Matrix.diag, Matrix.of_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hri : r = i
      · simp [hri, hne]
      · by_cases hrj : r = j <;> simp [hri, hrj, hne.symm]
  | cartan k =>
    let m : ℕ := k.val + 1
    have hm_lt : m < N := by omega
    refine ⟨?_, ?_⟩
    · ext r c
      change star (sunBasisMat N (.cartan k) c r) = -sunBasisMat N (.cartan k) r c
      by_cases hrc : r = c
      · subst hrc
        simp [sunBasisMat, Complex.conj_ofReal, Complex.conj_I]
      · simp [sunBasisMat, hrc, Ne.symm hrc]
    · simp only [sunBasisMat, Matrix.trace_diagonal]
      have h_sum_real : ∑ r : Fin N, cartanDiag N k r = 0 := by
        let fm : Fin N := ⟨m, hm_lt⟩
        have h_lt_card : (Finset.univ.filter fun r : Fin N => r.val < m).card = m := by
          have e : ↥(Finset.univ.filter fun r : Fin N => r.val < m) ≃ Fin m :=
            { toFun := fun ⟨r, hr⟩ => ⟨r.val, (Finset.mem_filter.mp hr).2⟩
              invFun := fun x => ⟨⟨x.val, lt_trans x.isLt hm_lt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun _ => rfl }
          rw [← Fintype.card_coe]
          exact (Fintype.card_congr e).trans (Fintype.card_fin m)
        have h_split : ∑ r : Fin N, cartanDiag N k r =
            (∑ _ ∈ Finset.univ.filter (fun r : Fin N => r.val < m), cartanScale m) +
            cartanDiag N k fm := by
          have h_rest : ∀ r : Fin N, r ≠ fm → ¬ r.val < m → cartanDiag N k r = 0 := by
            intro r hrf hnl
            have hne : r.val ≠ m := fun h => hrf (Fin.ext h)
            simp [cartanDiag, m, hnl, hne]
          have h_mem_lt : ∀ r : Fin N, r.val < m → cartanDiag N k r = cartanScale m := by
            intro r hr; simp [cartanDiag, m, hr]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin N => r.val < m)]
          congr 1
          · refine Finset.sum_congr rfl fun r hr =>
              h_mem_lt r (Finset.mem_filter.mp hr).2
          · rw [Finset.sum_eq_single fm]
            · intro r hr hrf
              exact h_rest r hrf (Finset.mem_filter.mp hr).2
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ fm, by simp [fm]⟩) h
        rw [h_split, Finset.sum_const, h_lt_card, nsmul_eq_mul]
        simp only [cartanDiag, fm, m, lt_self_iff_false, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        ring
      have h_eq : (∑ r : Fin N, (cartanDiag N k r : ℂ) * Complex.I) =
          ((∑ r : Fin N, cartanDiag N k r : ℝ) : ℂ) * Complex.I := by
        rw [Complex.ofReal_sum, Finset.sum_mul]
      rw [h_eq, h_sum_real, Complex.ofReal_zero, zero_mul]

/-- The `SUNIdx N`-indexed orthonormal Gell-Mann generator in `LieSU N`. -/
def sunBasisElem (N : ℕ) (idx : SUNIdx N) : LieSU N :=
  ⟨sunBasisMat N idx, sunBasisMat_mem N idx⟩

/-- Helper: inner product with `realOff (i, j)` extracts `2 * (X_{ij}).re`? Check sign!
    `X_{ij} = a + bi`, `X_{ji} = -a + bi`.
    `Tr(X * (1/2)(E_{ij} - E_{ji})) = (1/2)(X_{ji} - X_{ij}) = -a`.
    So `-2 * Re Tr(...) = 2 * a = 2 * (X_{ij}).re`. -/
theorem sunInner_realOff (N : ℕ) (X : LieSU N) (i j : Fin N) (hij : i < j) :
    sunInner N X (sunBasisElem N (.realOff ⟨(i, j), hij⟩)) = 2 * (X.1 i j).re := by
  have hne : i ≠ j := ne_of_lt hij
  have h_skew : star (X.1 j i) = -X.1 i j := by
    have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) X.2.1
    simpa [Matrix.star_apply] using h
  have h_ji_re : (X.1 j i).re = -(X.1 i j).re := by
    have h := congrArg Complex.re h_skew; simp at h; linarith
  simp only [sunInner, LinearMap.coe_mk, AddHom.coe_mk, sunInnerFun, sunBasisElem,
    sunBasisMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
  have h_sum : ∑ r : Fin N, ∑ c : Fin N,
      X.1 r c * (if c = i ∧ r = j then (1 / 2 : ℂ) else if c = j ∧ r = i then (-1 / 2 : ℂ) else 0) =
      X.1 j i * (1 / 2 : ℂ) + X.1 i j * (-1 / 2 : ℂ) := by
    rw [Fintype.sum_eq_add j i hne.symm]
    · congr 1
      · rw [Finset.sum_eq_single i]
        · simp
        · intro c _ hci; simp [hci, hne.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [Finset.sum_eq_single j]
        · simp [hne.symm, hne]
        · intro c _ hcj; simp [hcj, hne]
        · intro h; exact absurd (Finset.mem_univ j) h
    · intro r hr
      refine Finset.sum_eq_zero fun c _ => by simp [hr.1, hr.2]
  rw [h_sum]
  simp [h_ji_re]
  ring

/-- Helper: inner product with `imagOff (i, j)` extracts `2 * (X_{ij}).im`.
    `Tr(X * (I/2)(E_{ij} + E_{ji})) = (I/2)(X_{ji} + X_{ij}) = (I/2)(2bi) = -b`.
    So `-2 * Re Tr(...) = 2 * b = 2 * (X_{ij}).im`. -/
theorem sunInner_imagOff (N : ℕ) (X : LieSU N) (i j : Fin N) (hij : i < j) :
    sunInner N X (sunBasisElem N (.imagOff ⟨(i, j), hij⟩)) = 2 * (X.1 i j).im := by
  have hne : i ≠ j := ne_of_lt hij
  have h_skew : star (X.1 j i) = -X.1 i j := by
    have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) X.2.1
    simpa [Matrix.star_apply] using h
  have h_ji_im : (X.1 j i).im = (X.1 i j).im := by
    have h := congrArg Complex.im h_skew; simp at h; linarith
  simp only [sunInner, LinearMap.coe_mk, AddHom.coe_mk, sunInnerFun, sunBasisElem,
    sunBasisMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
  have h_sum : ∑ r : Fin N, ∑ c : Fin N,
      X.1 r c * (if c = i ∧ r = j then Complex.I / 2 else if c = j ∧ r = i then Complex.I / 2 else 0) =
      X.1 j i * (Complex.I / 2) + X.1 i j * (Complex.I / 2) := by
    rw [Fintype.sum_eq_add j i hne.symm]
    · congr 1
      · rw [Finset.sum_eq_single i]
        · simp
        · intro c _ hci; simp [hci, hne.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [Finset.sum_eq_single j]
        · simp [hne.symm, hne]
        · intro c _ hcj; simp [hcj, hne]
        · intro h; exact absurd (Finset.mem_univ j) h
    · intro r hr
      refine Finset.sum_eq_zero fun c _ => by simp [hr.1, hr.2]
  rw [h_sum]
  simp [h_ji_im]
  ring

/-- Helper: inner product with `cartan k` extracts `2 * ∑ r, (X_{rr}).im * cartanDiag N k r`. -/
theorem sunInner_cartan (N : ℕ) (X : LieSU N) (k : Fin (N - 1)) :
    sunInner N X (sunBasisElem N (.cartan k)) =
      2 * ∑ r : Fin N, (X.1 r r).im * cartanDiag N k r := by
  simp only [sunInner, LinearMap.coe_mk, AddHom.coe_mk, sunInnerFun, sunBasisElem,
    sunBasisMat, Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum]
  have h_each : ∀ r : Fin N,
      (X.1 r r * ((cartanDiag N k r : ℂ) * Complex.I)).re =
        -((X.1 r r).im * cartanDiag N k r) := fun r => by
    simp [Complex.mul_re, Complex.mul_im]
  simp_rw [h_each, Finset.sum_neg_distrib]
  ring

private theorem cartan_sum_mul_eq (N : ℕ) (k₁ k₂ : Fin (N - 1)) :
    ∑ r : Fin N, cartanDiag N k₁ r * cartanDiag N k₂ r = if k₁ = k₂ then 1 / 2 else 0 := by
  let m₁ := k₁.val + 1
  let m₂ := k₂.val + 1
  have hm1_pos : 1 ≤ m₁ := by omega
  have hm1_lt : m₁ < N := by omega
  have hm2_lt : m₂ < N := by omega
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [↓reduceIte]
    let fm : Fin N := ⟨m₁, hm1_lt⟩
    have h_lt_card : (Finset.univ.filter fun r : Fin N => r.val < m₁).card = m₁ := by
      have e : ↥(Finset.univ.filter fun r : Fin N => r.val < m₁) ≃ Fin m₁ :=
        { toFun := fun ⟨r, hr⟩ => ⟨r.val, (Finset.mem_filter.mp hr).2⟩
          invFun := fun x => ⟨⟨x.val, lt_trans x.isLt hm1_lt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.card_coe]
      exact (Fintype.card_congr e).trans (Fintype.card_fin m₁)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin N => r.val < m₁)]
    have h_left : ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < m₁),
        cartanDiag N k₁ r * cartanDiag N k₁ r = (m₁ : ℝ) * cartanScale m₁ ^ 2 := by
      calc ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < m₁),
            cartanDiag N k₁ r * cartanDiag N k₁ r
          = ∑ _ ∈ Finset.univ.filter (fun r : Fin N => r.val < m₁), cartanScale m₁ ^ 2 := by
              refine Finset.sum_congr rfl fun r hr => ?_
              have hlt : r.val < m₁ := (Finset.mem_filter.mp hr).2
              simp [cartanDiag, m₁, hlt, sq]
        _ = (m₁ : ℝ) * cartanScale m₁ ^ 2 := by rw [Finset.sum_const, h_lt_card, nsmul_eq_mul]
    have h_right : ∑ r ∈ Finset.univ.filter (fun r : Fin N => ¬ r.val < m₁),
        cartanDiag N k₁ r * cartanDiag N k₁ r = (m₁ : ℝ) ^ 2 * cartanScale m₁ ^ 2 := by
      rw [Finset.sum_eq_single fm]
      · simp [cartanDiag, fm, m₁]; ring
      · intro r hr hrf
        have hne : r.val ≠ m₁ := fun h => hrf (Fin.ext h)
        simp [cartanDiag, m₁, (Finset.mem_filter.mp hr).2, hne]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ fm, by simp [fm]⟩) h
    rw [h_left, h_right]
    have h_sq := cartanScale_sq m₁ hm1_pos
    have h_fac : (m₁ : ℝ) * cartanScale m₁ ^ 2 + (m₁ : ℝ) ^ 2 * cartanScale m₁ ^ 2 =
        (m₁ : ℝ) * ((m₁ : ℝ) + 1) * cartanScale m₁ ^ 2 := by ring
    rw [h_fac, h_sq]
    have hm1_ne : (m₁ : ℝ) * ((m₁ : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hm1_ne]
  · simp only [hk, ↓reduceIte]
    have h_ne_m : m₁ ≠ m₂ := fun h => hk (Fin.ext (by omega))
    wlog hlt : m₁ < m₂ generalizing k₁ k₂ m₁ m₂
    · have hgt : m₂ < m₁ := lt_of_le_of_ne (not_lt.mp hlt) h_ne_m.symm
      have hm2_pos : 1 ≤ m₂ := by omega
      simpa [mul_comm] using this k₂ k₁ hm2_pos hm2_lt hm1_lt (Ne.symm hk) h_ne_m.symm hgt
    let fm : Fin N := ⟨m₁, hm1_lt⟩
    have h_lt_card : (Finset.univ.filter fun r : Fin N => r.val < m₁).card = m₁ := by
      have e : ↥(Finset.univ.filter fun r : Fin N => r.val < m₁) ≃ Fin m₁ :=
        { toFun := fun ⟨r, hr⟩ => ⟨r.val, (Finset.mem_filter.mp hr).2⟩
          invFun := fun x => ⟨⟨x.val, lt_trans x.isLt hm1_lt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.card_coe]
      exact (Fintype.card_congr e).trans (Fintype.card_fin m₁)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin N => r.val < m₁)]
    have h_left : ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < m₁),
        cartanDiag N k₁ r * cartanDiag N k₂ r = (m₁ : ℝ) * (cartanScale m₁ * cartanScale m₂) := by
      calc ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < m₁),
            cartanDiag N k₁ r * cartanDiag N k₂ r
          = ∑ _ ∈ Finset.univ.filter (fun r : Fin N => r.val < m₁),
              cartanScale m₁ * cartanScale m₂ := by
              refine Finset.sum_congr rfl fun r hr => ?_
              have hr1 : r.val < m₁ := (Finset.mem_filter.mp hr).2
              have hr2 : r.val < m₂ := lt_trans hr1 hlt
              simp [cartanDiag, m₁, m₂, hr1, hr2]
        _ = (m₁ : ℝ) * (cartanScale m₁ * cartanScale m₂) := by
              rw [Finset.sum_const, h_lt_card, nsmul_eq_mul]
    have h_right : ∑ r ∈ Finset.univ.filter (fun r : Fin N => ¬ r.val < m₁),
        cartanDiag N k₁ r * cartanDiag N k₂ r = -(m₁ : ℝ) * (cartanScale m₁ * cartanScale m₂) := by
      rw [Finset.sum_eq_single fm]
      · simp [cartanDiag, fm, m₁, m₂, hlt]; ring
      · intro r hr hrf
        have hne : r.val ≠ m₁ := fun h => hrf (Fin.ext h)
        simp [cartanDiag, m₁, (Finset.mem_filter.mp hr).2, hne]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ fm, by simp [fm]⟩) h
    rw [h_left, h_right]; ring

theorem sunBasisElem_orthonormal (N : ℕ) (a b : SUNIdx N) :
    sunInner N (sunBasisElem N a) (sunBasisElem N b) = if a = b then 1 else 0 := by
  cases b with
  | realOff p =>
    rcases p with ⟨⟨i, j⟩, hij⟩
    rw [sunInner_realOff]
    cases a with
    | realOff q =>
      rcases q with ⟨⟨u, v⟩, huv⟩
      have hne_uv : u ≠ v := ne_of_lt huv
      have h_no_flip : ¬ (i = v ∧ j = u) := fun ⟨h1, h2⟩ =>
        lt_asymm hij (by rwa [h1, h2])
      by_cases h_eq : u = i ∧ v = j
      · rcases h_eq with ⟨rfl, rfl⟩
        simp [sunBasisElem, sunBasisMat]
      · have hne_ab : (SUNIdx.realOff ⟨(u, v), huv⟩ : SUNIdx N) ≠ .realOff ⟨(i, j), hij⟩ := by
          intro h; cases h; exact h_eq ⟨rfl, rfl⟩
        have h_n1 : ¬ (i = u ∧ j = v) := fun ⟨h1, h2⟩ => h_eq ⟨h1.symm, h2.symm⟩
        simp [sunBasisElem, sunBasisMat, h_n1, h_no_flip, hne_ab]
    | imagOff q =>
      rcases q with ⟨⟨u, v⟩, huv⟩
      by_cases h1 : i = u ∧ j = v <;> by_cases h2 : i = v ∧ j = u <;>
        simp [sunBasisElem, sunBasisMat, h1, h2]
    | cartan k =>
      have hne : i ≠ j := ne_of_lt hij
      simp [sunBasisElem, sunBasisMat, hne]
  | imagOff p =>
    rcases p with ⟨⟨i, j⟩, hij⟩
    rw [sunInner_imagOff]
    cases a with
    | realOff q =>
      rcases q with ⟨⟨u, v⟩, huv⟩
      have h_no_flip : ¬ (i = v ∧ j = u) := fun ⟨h1, h2⟩ =>
        lt_asymm hij (by rwa [h1, h2])
      by_cases h1 : i = u ∧ j = v <;> simp [sunBasisElem, sunBasisMat, h1, h_no_flip]
    | imagOff q =>
      rcases q with ⟨⟨u, v⟩, huv⟩
      have h_no_flip : ¬ (i = v ∧ j = u) := fun ⟨h1, h2⟩ =>
        lt_asymm hij (by rwa [h1, h2])
      by_cases h_eq : u = i ∧ v = j
      · rcases h_eq with ⟨rfl, rfl⟩
        simp [sunBasisElem, sunBasisMat]
      · have hne_ab : (SUNIdx.imagOff ⟨(u, v), huv⟩ : SUNIdx N) ≠ .imagOff ⟨(i, j), hij⟩ := by
          intro h; cases h; exact h_eq ⟨rfl, rfl⟩
        have h_n1 : ¬ (i = u ∧ j = v) := fun ⟨h1, h2⟩ => h_eq ⟨h1.symm, h2.symm⟩
        simp [sunBasisElem, sunBasisMat, h_n1, h_no_flip, hne_ab]
    | cartan k =>
      have hne : i ≠ j := ne_of_lt hij
      simp [sunBasisElem, sunBasisMat, hne]
  | cartan k₂ =>
    rw [sunInner_cartan]
    cases a with
    | realOff q =>
      rcases q with ⟨⟨u, v⟩, huv⟩
      have hne : u ≠ v := ne_of_lt huv
      have h_zero : ∀ r : Fin N, ((sunBasisElem N (.realOff ⟨(u, v), huv⟩)).1 r r).im = 0 := by
        intro r
        by_cases hru : r = u
        · simp [sunBasisElem, sunBasisMat, hru, hne]
        · by_cases hrv : r = v <;> simp [sunBasisElem, sunBasisMat, hru, hrv, hne.symm]
      simp [h_zero]
    | imagOff q =>
      rcases q with ⟨⟨u, v⟩, huv⟩
      have hne : u ≠ v := ne_of_lt huv
      have h_zero : ∀ r : Fin N, ((sunBasisElem N (.imagOff ⟨(u, v), huv⟩)).1 r r).im = 0 := by
        intro r
        by_cases hru : r = u
        · simp [sunBasisElem, sunBasisMat, hru, hne]
        · by_cases hrv : r = v <;> simp [sunBasisElem, sunBasisMat, hru, hrv, hne.symm]
      simp [h_zero]
    | cartan k₁ =>
      have h_im : ∀ r : Fin N, ((sunBasisElem N (.cartan k₁)).1 r r).im = cartanDiag N k₁ r := by
        intro r; simp [sunBasisElem, sunBasisMat]
      simp_rw [h_im]
      rw [cartan_sum_mul_eq N k₁ k₂]
      by_cases hk : k₁ = k₂ <;> simp [hk]

/-- `Fin (N ^ 2 - 1)`-indexed orthonormal Gell-Mann basis of `LieSU N`. -/
def sunBasis (N : ℕ) [Fact (2 ≤ N)] (a : Fin (N ^ 2 - 1)) : LieSU N :=
  sunBasisElem N ((sunIdxEquiv N).symm a)

theorem sunBasis_orthonormal (N : ℕ) [Fact (2 ≤ N)] (a b : Fin (N ^ 2 - 1)) :
    sunInner N (sunBasis N a) (sunBasis N b) = if a = b then 1 else 0 := by
  simp only [sunBasis, sunBasisElem_orthonormal]
  by_cases h : a = b
  · simp [h]
  · have h' : (sunIdxEquiv N).symm a ≠ (sunIdxEquiv N).symm b :=
      (sunIdxEquiv N).symm.injective.ne h
    simp [h, h']

/-- Any `X ∈ LieSU N` orthogonal to every `sunBasisElem N idx` is zero. -/
private theorem sun_eq_zero_of_orth (N : ℕ) [Fact (2 ≤ N)] (X : LieSU N)
    (h : ∀ idx : SUNIdx N, sunInner N X (sunBasisElem N idx) = 0) : X = 0 := by
  have hN : 2 ≤ N := Fact.out
  have h_skew : ∀ i j : Fin N, star (X.1 j i) = -X.1 i j := fun i j => by
    have he := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) X.2.1
    simpa [Matrix.star_apply] using he
  have h_off_lt : ∀ i j : Fin N, i < j → X.1 i j = 0 := fun i j hij => by
    have hr := h (.realOff ⟨(i, j), hij⟩)
    rw [sunInner_realOff] at hr
    have hi := h (.imagOff ⟨(i, j), hij⟩)
    rw [sunInner_imagOff] at hi
    exact Complex.ext (by simp; linarith) (by simp; linarith)
  have h_off : ∀ i j : Fin N, i ≠ j → X.1 i j = 0 := fun i j hne => by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h_off_lt i j hlt
    · have hs := h_skew i j
      rw [h_off_lt j i hgt, star_zero] at hs
      exact neg_eq_zero.mp hs.symm
  let y : Fin N → ℝ := fun r => (X.1 r r).im
  have hy_re : ∀ r : Fin N, (X.1 r r).re = 0 := fun r => by
    have he := congrArg Complex.re (h_skew r r); simp at he; linarith
  have hy_sum : ∑ r : Fin N, y r = 0 := by
    have htr := congrArg Complex.im X.2.2
    simpa [Matrix.trace, Matrix.diag, Complex.im_sum, y] using htr
  let S : ℕ → ℝ := fun m => ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < m), y r
  have hS_step : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmN : m < N),
      S m = (m : ℝ) * y ⟨m, hmN⟩ := fun m hm1 hmN => by
    let k : Fin (N - 1) := ⟨m - 1, by omega⟩
    have hm_eq : k.val + 1 = m := by dsimp [k]; omega
    have hk := h (.cartan k)
    rw [sunInner_cartan] at hk
    have h_sum0 : ∑ r : Fin N, y r * cartanDiag N k r = 0 := by linarith
    let fm : Fin N := ⟨m, hmN⟩
    have h_split : ∑ r : Fin N, y r * cartanDiag N k r =
        cartanScale m * (S m - (m : ℝ) * y fm) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin N => r.val < m)]
      have h_l : ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < m),
          y r * cartanDiag N k r = cartanScale m * S m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hlt : r.val < m := (Finset.mem_filter.mp hr).2
        simp [cartanDiag, hm_eq, hlt, mul_comm]
      have h_r : ∑ r ∈ Finset.univ.filter (fun r : Fin N => ¬ r.val < m),
          y r * cartanDiag N k r = -((m : ℝ) * cartanScale m * y fm) := by
        rw [Finset.sum_eq_single fm]
        · simp [cartanDiag, hm_eq, fm]; ring
        · intro r hr hrf
          have hne : r.val ≠ m := fun he => hrf (Fin.ext he)
          simp [cartanDiag, hm_eq, (Finset.mem_filter.mp hr).2, hne]
        · intro hf; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ fm, by simp [fm]⟩) hf
      rw [h_l, h_r]; ring
    rw [h_split] at h_sum0
    have hc_pos : 0 < cartanScale m := cartanScale_pos m hm1
    have h_sub : S m - (m : ℝ) * y fm = 0 := (mul_eq_zero.mp h_sum0).resolve_left hc_pos.ne'
    linarith
  have hS_succ : ∀ (m : ℕ) (hmN : m < N), S (m + 1) = S m + y ⟨m, hmN⟩ := fun m hmN => by
    let fm : Fin N := ⟨m, hmN⟩
    have h_set : Finset.univ.filter (fun r : Fin N => r.val < m + 1) =
        insert fm (Finset.univ.filter (fun r : Fin N => r.val < m)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, fm]
      constructor
      · intro hlt
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with heq | hlt'
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr hlt'
      · rintro (rfl | hlt')
        · simp
        · exact Nat.lt_succ_of_lt hlt'
    have h_not_mem : fm ∉ Finset.univ.filter (fun r : Fin N => r.val < m) := by
      simp [fm]
    dsimp [S]
    rw [h_set, Finset.sum_insert h_not_mem, add_comm]
  have hS_N : S N = 0 := by
    dsimp [S]
    have h_all : Finset.univ.filter (fun r : Fin N => r.val < N) = Finset.univ := by
      ext r; simp
    rw [h_all, hy_sum]
  have hS_zero : ∀ d : ℕ, d < N → S (N - d) = 0 := by
    intro d
    induction d with
    | zero => intro _; simpa using hS_N
    | succ d ih =>
      intro hd
      have h_prev : S (N - d) = 0 := ih (by omega)
      let m := N - (d + 1)
      have hm1 : 1 ≤ m := by omega
      have hmN : m < N := by omega
      have hm_succ : m + 1 = N - d := by omega
      have h1 : S m + y ⟨m, hmN⟩ = 0 := by
        rw [← hS_succ m hmN, hm_succ, h_prev]
      have h2 : S m = (m : ℝ) * y ⟨m, hmN⟩ := hS_step m hm1 hmN
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hy0 : y ⟨m, hmN⟩ = 0 := by
        have : ((m : ℝ) + 1) * y ⟨m, hmN⟩ = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hm_pos.ne'
      change S m = 0
      linarith
  have hy_zero : ∀ r : Fin N, y r = 0 := fun r => by
    by_cases hr0 : r.val = 0
    · have hS1 : S 1 = 0 := by
        have := hS_zero (N - 1) (by omega)
        have hsub : N - (N - 1) = 1 := by omega
        rwa [hsub] at this
      have h_eq : S 1 = y ⟨0, by omega⟩ := by
        rw [hS_succ 0 (by omega)]
        have hS0 : S 0 = 0 := by simp [S]
        rw [hS0, zero_add]
      have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hr_eq, ← h_eq, hS1]
    · have hm1 : 1 ≤ r.val := by omega
      have hSm_succ : S (r.val + 1) = 0 := by
        have := hS_zero (N - (r.val + 1)) (by omega)
        have hsub : N - (N - (r.val + 1)) = r.val + 1 := by omega
        rwa [hsub] at this
      have h1 : S r.val + y r = 0 := by
        rw [← hS_succ r.val r.isLt, hSm_succ]
      have h2 : S r.val = (r.val : ℝ) * y r := hS_step r.val hm1 r.isLt
      have hpos : (0 : ℝ) < (r.val : ℝ) + 1 := by positivity
      have : ((r.val : ℝ) + 1) * y r = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hpos.ne'
  apply Subtype.ext; ext i j
  by_cases hij : i = j
  · subst hij
    exact Complex.ext (hy_re i) (hy_zero i)
  · exact h_off i j hij

theorem sun_expand (N : ℕ) [Fact (2 ≤ N)] (X : LieSU N) :
    X = ∑ a : Fin (N ^ 2 - 1), sunInner N X (sunBasis N a) • sunBasis N a := by
  have h_orth : ∀ idx : SUNIdx N,
      sunInner N (X - ∑ a : Fin (N ^ 2 - 1), sunInner N X (sunBasis N a) • sunBasis N a)
        (sunBasisElem N idx) = 0 := fun idx => by
    let b := sunIdxEquiv N idx
    have hb : sunBasis N b = sunBasisElem N idx := by simp [sunBasis, b]
    rw [← hb, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, sunBasis_orthonormal,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
  exact sub_eq_zero.mp (sun_eq_zero_of_orth N _ h_orth)

/-- `Module.Basis` object built from `sunBasis N`. -/
def sunBasisObj (N : ℕ) [Fact (2 ≤ N)] : Module.Basis (Fin (N ^ 2 - 1)) ℝ (LieSU N) :=
  Module.Basis.mk
    (Fintype.linearIndependent_iff.mpr fun c hc a => by
      have h0 : sunInner N (∑ b : Fin (N ^ 2 - 1), c b • sunBasis N b) (sunBasis N a) = 0 := by
        rw [hc, map_zero, LinearMap.zero_apply]
      simp only [map_sum, map_smul, LinearMap.coe_sum, LinearMap.smul_apply,
        Finset.sum_apply, smul_eq_mul, sunBasis_orthonormal, mul_ite, mul_one, mul_zero] at h0
      simpa using h0)
    (fun X _ => by
      rw [sun_expand N X]
      exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a)))

theorem sunBasisObj_apply (N : ℕ) [Fact (2 ≤ N)] (a : Fin (N ^ 2 - 1)) :
    sunBasisObj N a = sunBasis N a := by
  simp [sunBasisObj]

theorem sun_lieSU_finrank_eq (N : ℕ) [Fact (2 ≤ N)] :
    Module.finrank ℝ (LieSU N) = N ^ 2 - 1 := by
  rw [Module.finrank_eq_card_basis (sunBasisObj N), Fintype.card_fin]

/-! ============================================================================
    SECTION 3: MINIMAL `𝔰𝔲(2)`-TRIPLE NORMALIZATION
    ============================================================================ -/

theorem sun_su2_triple (N : ℕ) [Fact (2 ≤ N)] :
    ∃ (X Y Z : LieSU N),
      ⁅X, Y⁆ = Z ∧ ⁅Y, Z⁆ = X ∧ ⁅Z, X⁆ = Y ∧ sunInner N X X = 1 ∧
      ∀ X' Y' Z' : LieSU N, X' ≠ 0 → ⁅X', Y'⁆ = Z' → ⁅Y', Z'⁆ = X' → ⁅Z', X'⁆ = Y' →
        1 ≤ sunInner N X' X' := by
  have hN : 2 ≤ N := Fact.out
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 < i1 := by show (0 : ℕ) < 1; omega
  have hne : i0 ≠ i1 := ne_of_lt h01
  let k0 : Fin (N - 1) := ⟨0, by omega⟩
  let X : LieSU N := sunBasisElem N (.realOff ⟨(i0, i1), h01⟩)
  let Y : LieSU N := sunBasisElem N (.imagOff ⟨(i0, i1), h01⟩)
  let Z : LieSU N := sunBasisElem N (.cartan k0)
  have hZ_apply : ∀ r c : Fin N, Z.1 r c =
      if r = i0 ∧ c = i0 then Complex.I / 2
      else if r = i1 ∧ c = i1 then -(Complex.I / 2)
      else 0 := fun r c => by
    have hc0 : cartanScale 1 = 1 / 2 := by
      unfold cartanScale
      norm_num
    by_cases hrc : r = c
    · subst hrc
      by_cases hr0 : r = i0
      · subst hr0; simp [Z, sunBasisElem, sunBasisMat, cartanDiag, k0, i0, hc0]; ring
      · by_cases hr1 : r = i1
        · subst hr1; simp [Z, sunBasisElem, sunBasisMat, cartanDiag, k0, i0, i1, hc0]; ring
        · have hv0 : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
          have hv1 : r.val ≠ 1 := fun h => hr1 (Fin.ext h)
          simp [Z, sunBasisElem, sunBasisMat, cartanDiag, k0, hr0, hr1, hv0, hv1]
    · by_cases hr0 : r = i0
      · subst hr0; simp [Z, sunBasisElem, sunBasisMat, hrc, Ne.symm hrc, hne]
      · by_cases hr1 : r = i1
        · subst hr1; simp [Z, sunBasisElem, sunBasisMat, hrc, Ne.symm hrc, hne.symm]
        · simp [Z, sunBasisElem, sunBasisMat, hrc, hr0, hr1]
  have h_sum_01 : ∀ f : Fin N → ℂ, (∀ t : Fin N, t ≠ i0 → t ≠ i1 → f t = 0) →
      ∑ t : Fin N, f t = f i0 + f i1 := fun f hf =>
    Fintype.sum_eq_add i0 i1 hne (fun t ht => hf t ht.1 ht.2)
  refine ⟨X, Y, Z, ?_, ?_, ?_, ?_, ?_⟩
  · -- ⁅X, Y⁆ = Z
    apply Subtype.ext
    change X.1 * Y.1 - Y.1 * X.1 = Z.1
    ext r c
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, hZ_apply r c]
    have hX_zero : ∀ a b : Fin N, a ≠ i0 → a ≠ i1 → X.1 a b = 0 := by
      intro a b h0 h1; simp [X, sunBasisElem, sunBasisMat, h0, h1]
    have hY_zero : ∀ a b : Fin N, a ≠ i0 → a ≠ i1 → Y.1 a b = 0 := by
      intro a b h0 h1; simp [Y, sunBasisElem, sunBasisMat, h0, h1]
    by_cases hr0 : r = i0
    · rw [h_sum_01 _ (fun t h0 h1 => by simp [Y, sunBasisElem, sunBasisMat, h0, h1]),
          h_sum_01 _ (fun t h0 h1 => by simp [X, sunBasisElem, sunBasisMat, h0, h1])]
      by_cases hc0 : c = i0
      · subst hr0 hc0; simp [X, Y, sunBasisElem, sunBasisMat, hne, hne.symm]; ring
      · by_cases hc1 : c = i1
        · subst hr0 hc1; simp [X, Y, sunBasisElem, sunBasisMat, hne, hne.symm]
        · subst hr0; simp [X, Y, sunBasisElem, sunBasisMat, hc0, hc1, hne, hne.symm]
    · by_cases hr1 : r = i1
      · rw [h_sum_01 _ (fun t h0 h1 => by simp [Y, sunBasisElem, sunBasisMat, h0, h1]),
            h_sum_01 _ (fun t h0 h1 => by simp [X, sunBasisElem, sunBasisMat, h0, h1])]
        by_cases hc0 : c = i0
        · subst hr1 hc0; simp [X, Y, sunBasisElem, sunBasisMat, hne, hne.symm]
        · by_cases hc1 : c = i1
          · subst hr1 hc1; simp [X, Y, sunBasisElem, sunBasisMat, hne, hne.symm]; ring
          · subst hr1; simp [X, Y, sunBasisElem, sunBasisMat, hc0, hc1, hne, hne.symm]
      · simp [hr0, hr1, hX_zero r _ hr0 hr1, hY_zero r _ hr0 hr1]
  · -- ⁅Y, Z⁆ = X
    apply Subtype.ext
    change Y.1 * Z.1 - Z.1 * Y.1 = X.1
    ext r c
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hY_zero : ∀ a b : Fin N, a ≠ i0 → a ≠ i1 → Y.1 a b = 0 := by
      intro a b h0 h1; simp [Y, sunBasisElem, sunBasisMat, h0, h1]
    have hZ_zero : ∀ a b : Fin N, a ≠ i0 → a ≠ i1 → Z.1 a b = 0 := by
      intro a b h0 h1; simp [hZ_apply, h0, h1]
    by_cases hr0 : r = i0
    · rw [h_sum_01 _ (fun t h0 h1 => by simp [hZ_apply, h0, h1]),
          h_sum_01 _ (fun t h0 h1 => by simp [Y, sunBasisElem, sunBasisMat, h0, h1])]
      by_cases hc0 : c = i0
      · subst hr0 hc0; simp [X, Y, hZ_apply, sunBasisElem, sunBasisMat, hne, hne.symm]
      · by_cases hc1 : c = i1
        · subst hr0 hc1; simp [X, Y, hZ_apply, sunBasisElem, sunBasisMat, hne, hne.symm]
          calc -(Complex.I / 2 * (Complex.I / 2)) - Complex.I / 2 * (Complex.I / 2)
              = -(Complex.I * Complex.I) / 2 := by ring
            _ = (2 : ℂ)⁻¹ := by rw [Complex.I_mul_I]; norm_num
        · subst hr0; simp [X, Y, hZ_apply, sunBasisElem, sunBasisMat, hc0, hc1, hne, hne.symm]
    · by_cases hr1 : r = i1
      · rw [h_sum_01 _ (fun t h0 h1 => by simp [hZ_apply, h0, h1]),
            h_sum_01 _ (fun t h0 h1 => by simp [Y, sunBasisElem, sunBasisMat, h0, h1])]
        by_cases hc0 : c = i0
        · subst hr1 hc0; simp [X, Y, hZ_apply, sunBasisElem, sunBasisMat, hne, hne.symm]
          calc Complex.I / 2 * (Complex.I / 2) + Complex.I / 2 * (Complex.I / 2)
              = (Complex.I * Complex.I) / 2 := by ring
            _ = -1 / 2 := by rw [Complex.I_mul_I]
        · by_cases hc1 : c = i1
          · subst hr1 hc1; simp [X, Y, hZ_apply, sunBasisElem, sunBasisMat, hne, hne.symm]
          · subst hr1; simp [X, Y, hZ_apply, sunBasisElem, sunBasisMat, hc0, hc1, hne, hne.symm]
      · simp [X, sunBasisElem, sunBasisMat, hr0, hr1, hY_zero r _ hr0 hr1, hZ_zero r _ hr0 hr1]
  · -- ⁅Z, X⁆ = Y
    apply Subtype.ext
    change Z.1 * X.1 - X.1 * Z.1 = Y.1
    ext r c
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hX_zero : ∀ a b : Fin N, a ≠ i0 → a ≠ i1 → X.1 a b = 0 := by
      intro a b h0 h1; simp [X, sunBasisElem, sunBasisMat, h0, h1]
    have hZ_zero : ∀ a b : Fin N, a ≠ i0 → a ≠ i1 → Z.1 a b = 0 := by
      intro a b h0 h1; simp [hZ_apply, h0, h1]
    by_cases hr0 : r = i0
    · rw [h_sum_01 _ (fun t h0 h1 => by simp [X, sunBasisElem, sunBasisMat, h0, h1]),
          h_sum_01 _ (fun t h0 h1 => by simp [hZ_apply, h0, h1])]
      by_cases hc0 : c = i0
      · subst hr0 hc0; simp [X, Y, hZ_apply, sunBasisElem, sunBasisMat, hne, hne.symm]
      · by_cases hc1 : c = i1
        · subst hr0 hc1; simp [X, Y, hZ_apply, sunBasisElem, sunBasisMat, hne, hne.symm]; ring
        · subst hr0; simp [X, Y, hZ_apply, sunBasisElem, sunBasisMat, hc0, hc1, hne, hne.symm]
    · by_cases hr1 : r = i1
      · rw [h_sum_01 _ (fun t h0 h1 => by simp [X, sunBasisElem, sunBasisMat, h0, h1]),
            h_sum_01 _ (fun t h0 h1 => by simp [hZ_apply, h0, h1])]
        by_cases hc0 : c = i0
        · subst hr1 hc0; simp [X, Y, hZ_apply, sunBasisElem, sunBasisMat, hne, hne.symm]; ring
        · by_cases hc1 : c = i1
          · subst hr1 hc1; simp [X, Y, hZ_apply, sunBasisElem, sunBasisMat, hne, hne.symm]
          · subst hr1; simp [X, Y, hZ_apply, sunBasisElem, sunBasisMat, hc0, hc1, hne, hne.symm]
      · simp [Y, sunBasisElem, sunBasisMat, hr0, hr1, hX_zero r _ hr0 hr1, hZ_zero r _ hr0 hr1]
  · -- sunInner N X X = 1
    simpa [X] using sunBasisElem_orthonormal N (.realOff ⟨(i0, i1), h01⟩) (.realOff ⟨(i0, i1), h01⟩)
  · -- Universal spectral lower bound 1 ≤ sunInner N X' X'
    intro X' Y' Z' hX'_ne hXY hYZ hZX
    let H : Matrix (Fin N) (Fin N) ℂ := Complex.I • X'.1
    have hH : H.IsHermitian := by
      rw [Matrix.IsHermitian]
      change star (Complex.I • X'.1) = Complex.I • X'.1
      rw [star_smul, Complex.star_def, Complex.conj_I, X'.2.1, neg_smul, smul_neg, neg_neg]
    let W : Matrix (Fin N) (Fin N) ℂ := Y'.1 + Complex.I • Z'.1
    have hW_ne : W ≠ 0 := by
      intro hW0
      have hY_eq : Y'.1 = -(Complex.I • Z'.1) := eq_neg_of_add_eq_zero_left hW0
      have hX_val : X'.1 = 0 := by
        have h1 : X'.1 = Y'.1 * Z'.1 - Z'.1 * Y'.1 := congrArg Subtype.val hYZ.symm
        rw [h1, hY_eq]
        noncomm_ring
      exact hX'_ne (Subtype.ext hX_val)
    have hHW : H * W - W * H = W := by
      have h1 : X'.1 * Y'.1 - Y'.1 * X'.1 = Z'.1 := congrArg Subtype.val hXY
      have h2 : Z'.1 * X'.1 - X'.1 * Z'.1 = Y'.1 := congrArg Subtype.val hZX
      have h2' : X'.1 * Z'.1 - Z'.1 * X'.1 = -Y'.1 := by rw [← h2]; abel
      calc H * W - W * H
          = Complex.I • (X'.1 * Y'.1 - Y'.1 * X'.1) +
              (Complex.I * Complex.I) • (X'.1 * Z'.1 - Z'.1 * X'.1) := by
            simp only [H, W, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, smul_sub]
            module
        _ = Complex.I • Z'.1 + (-1 : ℂ) • (-Y'.1) := by rw [h1, h2', Complex.I_mul_I]
        _ = W := by simp [W]; abel
    let U : Matrix.unitaryGroup (Fin N) ℂ := hH.eigenvectorUnitary
    have h_spec := hH.spectral_theorem
    have h_diag : (star U.1) * H * U.1 = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      have hU_unit : (star U.1) * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
      calc (star U.1) * H * U.1
          = (star U.1) * (U.1 * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U.1) * U.1 := by
            conv_lhs => rw [h_spec, Unitary.conjStarAlgAut_apply]; rfl
        _ = ((star U.1) * U.1) * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * ((star U.1) * U.1) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by rw [hU_unit, Matrix.one_mul, Matrix.mul_one]
    let W' : Matrix (Fin N) (Fin N) ℂ := (star U.1) * W * U.1
    have hW'_ne : W' ≠ 0 := by
      intro h0
      have hU1 : U.1 * star U.1 = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
      have hW0 : W = 0 := by
        calc W = (U.1 * star U.1) * W * (U.1 * star U.1) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
          _ = U.1 * W' * star U.1 := by simp only [W', Matrix.mul_assoc]
          _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
      exact hW_ne hW0
    obtain ⟨j, k, hjk⟩ : ∃ j k : Fin N, W' j k ≠ 0 := by
      by_contra h_all
      push Not at h_all
      exact hW'_ne (Matrix.ext h_all)
    have h_comm_W' : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * W' -
        W' * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) = W' := by
      have hU1 : U.1 * star U.1 = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
      calc Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * W' -
              W' * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
          = (star U.1 * H * U.1) * (star U.1 * W * U.1) -
              (star U.1 * W * U.1) * (star U.1 * H * U.1) := by rw [← h_diag]
        _ = star U.1 * (H * (U.1 * star U.1) * W - W * (U.1 * star U.1) * H) * U.1 := by
            simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
        _ = star U.1 * (H * W - W * H) * U.1 := by rw [hU1, Matrix.mul_one, Matrix.mul_one]
        _ = W' := by rw [hHW]
    have h_entry := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M j k) h_comm_W'
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply] at h_entry
    have h_diff : ((hH.eigenvalues j : ℂ) - (hH.eigenvalues k : ℂ) - 1) * W' j k = 0 := by
      linear_combination h_entry
    have h_eig_c : (hH.eigenvalues j : ℂ) - (hH.eigenvalues k : ℂ) = 1 := by
      rcases mul_eq_zero.mp h_diff with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact absurd h0 hjk
    have h_eig : hH.eigenvalues j - hH.eigenvalues k = 1 :=
      Complex.ofReal_injective (by simpa using h_eig_c)
    have h_ne_jk : j ≠ k := by
      intro h_eq; rw [h_eq, sub_self] at h_eig; norm_num at h_eig
    have h_norm : sunInner N X' X' = 2 * ∑ m : Fin N, (hH.eigenvalues m) ^ 2 := by
      have hHH : H * H = -(X'.1 * X'.1) := by
        simp only [H, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
      have h_tr_sq : Matrix.trace (H * H) =
          Matrix.trace (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
            Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) := by
        have hU1 : U.1 * star U.1 = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
        calc Matrix.trace (H * H)
            = Matrix.trace ((U.1 * star U.1) * H * (U.1 * star U.1) * H) := by simp [hU1]
          _ = Matrix.trace (star U.1 * H * (U.1 * star U.1) * H * U.1) := by
              simp only [Matrix.mul_assoc]
              rw [Matrix.trace_mul_comm U.1]
              simp only [Matrix.mul_assoc]
          _ = Matrix.trace ((star U.1 * H * U.1) * (star U.1 * H * U.1)) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [h_diag]
      simp only [sunInner, LinearMap.coe_mk, AddHom.coe_mk, sunInnerFun]
      have h_tr_X : -2 * (Matrix.trace (X'.1 * X'.1)).re = 2 * (Matrix.trace (H * H)).re := by
        rw [hHH, Matrix.trace_neg, Complex.neg_re]; ring
      rw [h_tr_X, h_tr_sq]
      simp [Matrix.trace, sq]
    rw [h_norm]
    have h_sum_ge : (hH.eigenvalues j) ^ 2 + (hH.eigenvalues k) ^ 2 ≤
        ∑ m : Fin N, (hH.eigenvalues m) ^ 2 := by
      have h_sub : ({j, k} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      calc (hH.eigenvalues j) ^ 2 + (hH.eigenvalues k) ^ 2
          = ∑ m ∈ ({j, k} : Finset (Fin N)), (hH.eigenvalues m) ^ 2 := by
            rw [Finset.sum_pair h_ne_jk]
        _ ≤ ∑ m ∈ Finset.univ, (hH.eigenvalues m) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun m _ _ => sq_nonneg _)
    nlinarith [sq_nonneg (hH.eigenvalues j + hH.eigenvalues k)]

/-! ============================================================================
    SECTION 4: ADJOINT CASIMIR IDENTITY `Tr(ad_X ∘ ad_Y) = -N * ⟨X, Y⟩`
    ============================================================================ -/

private def adMat (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun Z := A * Z - Z * A
  map_add' Z₁ Z₂ := by rw [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' r Z := by simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply]

private theorem adMat_I_smul (N : ℕ) (A Z : Matrix (Fin N) (Fin N) ℂ) :
    adMat N A (Complex.I • Z) = Complex.I • adMat N A Z := by
  simp [adMat, smul_sub]

/-- First real basis of `M_N(ℂ)`: `{E_{ij}, I • E_{ij}}`. -/
private def matRealBasis (N : ℕ) :
    Module.Basis ((Fin N × Fin N) ⊕ (Fin N × Fin N)) ℝ (Matrix (Fin N) (Fin N) ℂ) :=
  let v : (Fin N × Fin N) ⊕ (Fin N × Fin N) → Matrix (Fin N) (Fin N) ℂ :=
    fun
      | Sum.inl (i, j) => Matrix.single i j (1 : ℂ)
      | Sum.inr (i, j) => Matrix.single i j Complex.I
  Module.Basis.mk
    (Fintype.linearIndependent_iff.mpr fun c hc idx => by
      rcases idx with ⟨i, j⟩ | ⟨i, j⟩
      · have hij := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => (M i j).re) hc
        change ((∑ x : Fin N × Fin N ⊕ Fin N × Fin N,
          c x • (match x with
            | Sum.inl (a, b) => Matrix.single a b (1 : ℂ)
            | Sum.inr (a, b) => Matrix.single a b Complex.I)) i j).re = (0 : ℂ).re at hij
        simp only [Fintype.sum_sum_type, Matrix.sum_apply, Matrix.smul_apply,
          Complex.real_smul, Complex.zero_re, Complex.add_re, Complex.re_sum] at hij
        have h1 : (∑ x : Fin N × Fin N, (↑(c (Sum.inl x)) * Matrix.single x.1 x.2 (1 : ℂ) i j).re) =
            c (Sum.inl (i, j)) := by
          rw [Finset.sum_eq_single (i, j)]
          · simp
          · intro ⟨a, b⟩ _ hab
            have : ¬ (a = i ∧ b = j) := fun ⟨ha, hb⟩ => hab (by subst ha hb; rfl)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : (∑ x : Fin N × Fin N, (↑(c (Sum.inr x)) * Matrix.single x.1 x.2 Complex.I i j).re) = 0 := by
          refine Finset.sum_eq_zero fun ⟨a, b⟩ _ => ?_
          by_cases h : a = i ∧ b = j <;> simp [h]
        linarith
      · have hij := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => (M i j).im) hc
        change ((∑ x : Fin N × Fin N ⊕ Fin N × Fin N,
          c x • (match x with
            | Sum.inl (a, b) => Matrix.single a b (1 : ℂ)
            | Sum.inr (a, b) => Matrix.single a b Complex.I)) i j).im = (0 : ℂ).im at hij
        simp only [Fintype.sum_sum_type, Matrix.sum_apply, Matrix.smul_apply,
          Complex.real_smul, Complex.zero_im, Complex.add_im, Complex.im_sum] at hij
        have h1 : (∑ x : Fin N × Fin N, (↑(c (Sum.inl x)) * Matrix.single x.1 x.2 (1 : ℂ) i j).im) = 0 := by
          refine Finset.sum_eq_zero fun ⟨a, b⟩ _ => ?_
          by_cases h : a = i ∧ b = j <;> simp [h]
        have h2 : (∑ x : Fin N × Fin N, (↑(c (Sum.inr x)) * Matrix.single x.1 x.2 Complex.I i j).im) =
            c (Sum.inr (i, j)) := by
          rw [Finset.sum_eq_single (i, j)]
          · simp
          · intro ⟨a, b⟩ _ hab
            have : ¬ (a = i ∧ b = j) := fun ⟨ha, hb⟩ => hab (by subst ha hb; rfl)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        linarith)
    (fun M _ => by
      have h_eq : M = ∑ x : Fin N × Fin N,
          ((M x.1 x.2).re • v (Sum.inl x) + (M x.1 x.2).im • v (Sum.inr x)) := by
        ext i j
        simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, v, Matrix.single_apply,
          Complex.real_smul]
        rw [Finset.sum_eq_single (i, j)]
        · simp only [and_self, ↓reduceIte, mul_one]
          exact (Complex.re_add_im (M i j)).symm
        · intro ⟨a, b⟩ _ hab
          have : ¬ (a = i ∧ b = j) := fun ⟨ha, hb⟩ => hab (by subst ha hb; rfl)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h_eq]
      exact Submodule.sum_mem _ fun x _ =>
        Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (Sum.inl x))))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (Sum.inr x)))))

private theorem matRealBasis_trace (N : ℕ)
    (T : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) :
    LinearMap.trace ℝ (Matrix (Fin N) (Fin N) ℂ) T =
      ∑ p : Fin N × Fin N,
        ((T (Matrix.single p.1 p.2 1) p.1 p.2).re +
         (T (Matrix.single p.1 p.2 Complex.I) p.1 p.2).im) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (matRealBasis N) T]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
  rw [← Finset.sum_add_distrib]
  have h_repr : ∀ (M : Matrix (Fin N) (Fin N) ℂ) (p : Fin N × Fin N),
      (matRealBasis N).repr M (Sum.inl p) = (M p.1 p.2).re ∧
      (matRealBasis N).repr M (Sum.inr p) = (M p.1 p.2).im := fun M p => by
    have h_eq : M = ∑ x : Fin N × Fin N,
        ((M x.1 x.2).re • (matRealBasis N) (Sum.inl x) +
         (M x.1 x.2).im • (matRealBasis N) (Sum.inr x)) := by
      ext i j
      simp only [matRealBasis, Module.Basis.coe_mk, Matrix.sum_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.single_apply, Complex.real_smul]
      rw [Finset.sum_eq_single (i, j)]
      · simp only [and_self, ↓reduceIte, mul_one]
        exact (Complex.re_add_im (M i j)).symm
      · intro ⟨a, b⟩ _ hab
        have : ¬ (a = i ∧ b = j) := fun ⟨ha, hb⟩ => hab (by subst ha hb; rfl)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    constructor
    · conv_lhs => rw [h_eq, map_sum]
      simp [map_add, map_smul, Finsupp.single_apply]
    · conv_lhs => rw [h_eq, map_sum]
      simp [map_add, map_smul, Finsupp.single_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (matRealBasis N) (Sum.inl p) = Matrix.single p.1 p.2 (1 : ℂ) := by
    simp [matRealBasis]
  have h2 : (matRealBasis N) (Sum.inr p) = Matrix.single p.1 p.2 Complex.I := by
    simp [matRealBasis]
  rw [h1, h2, (h_repr _ p).1, (h_repr _ p).2]

private theorem trace_adMat_comp_eq (N : ℕ) (X Y : LieSU N) :
    LinearMap.trace ℝ (Matrix (Fin N) (Fin N) ℂ) ((adMat N X.1).comp (adMat N Y.1)) =
      4 * (N : ℝ) * (Matrix.trace (X.1 * Y.1)).re := by
  let T := (adMat N X.1).comp (adMat N Y.1)
  rw [matRealBasis_trace N T]
  have h_each : ∀ p : Fin N × Fin N,
      (T (Matrix.single p.1 p.2 1) p.1 p.2).re +
      (T (Matrix.single p.1 p.2 Complex.I) p.1 p.2).im =
        2 * (T (Matrix.single p.1 p.2 1) p.1 p.2).re := fun p => by
    have hI : Matrix.single p.1 p.2 Complex.I = Complex.I • Matrix.single p.1 p.2 (1 : ℂ) := by
      ext r c; simp [Matrix.single_apply]
    have hTI : T (Matrix.single p.1 p.2 Complex.I) =
        Complex.I • T (Matrix.single p.1 p.2 (1 : ℂ)) := by
      rw [hI]
      simp only [T, LinearMap.comp_apply, adMat_I_smul]
    rw [hTI]
    simp [Complex.mul_im]
    ring
  simp_rw [h_each, ← Finset.mul_sum]
  have h_entry : ∀ i j : Fin N,
      T (Matrix.single i j (1 : ℂ)) i j =
        (X.1 * Y.1) i i - X.1 i i * Y.1 j j - Y.1 i i * X.1 j j + (Y.1 * X.1) j j := fun i j => by
    let E : Matrix (Fin N) (Fin N) ℂ := Matrix.single i j (1 : ℂ)
    have h_exp : T E =
        X.1 * (Y.1 * E) - X.1 * (E * Y.1) - (Y.1 * E * X.1 - E * Y.1 * X.1) := by
      simp only [T, LinearMap.comp_apply, adMat, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mul_sub, Matrix.sub_mul]
    rw [show T (Matrix.single i j (1 : ℂ)) = T E from rfl, h_exp]
    simp only [Matrix.sub_apply]
    have hs1 : (X.1 * (Y.1 * E)) i j = (X.1 * Y.1) i i := by
      rw [← Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [E]
      · intro k _ hki; simp [E, hki.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hs2 : (X.1 * (E * Y.1)) i j = X.1 i i * Y.1 j j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp [E]
        · intro l _ hlj; simp [E, hlj.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro k _ hki
        have : (E * Y.1) k j = 0 := by
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun l _ => by simp [E, hki.symm]
        rw [this, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hs3 : (Y.1 * E * X.1) i j = Y.1 i i * X.1 j j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp [E]
        · intro l _ hli; simp [E, hli.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro k _ hkj
        have : (Y.1 * E) i k = 0 := by
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun l _ => by simp [E, hkj.symm]
        rw [this, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hs4 : (E * Y.1 * X.1) i j = (Y.1 * X.1) j j := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [E]
      · intro k _ hkj; simp [E, hkj.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hs1, hs2, hs3, hs4]
    ring
  have h_sum_c : ∑ p : Fin N × Fin N, T (Matrix.single p.1 p.2 1) p.1 p.2 =
      2 * (N : ℂ) * Matrix.trace (X.1 * Y.1) := by
    rw [Fintype.sum_prod_type]
    simp_rw [h_entry]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    have htrX : ∑ i : Fin N, X.1 i i = 0 := X.2.2
    have htrY : ∑ i : Fin N, Y.1 i i = 0 := Y.2.2
    have hcomm : Matrix.trace (Y.1 * X.1) = Matrix.trace (X.1 * Y.1) := Matrix.trace_mul_comm _ _
    simp only [Matrix.trace, Matrix.diag] at hcomm ⊢
    rw [htrX, htrY, hcomm]
    ring
  rw [← Complex.re_sum, h_sum_c]
  simp [Complex.mul_re]
  ring

/-- Second real basis of `M_N(ℂ)`: `{B_a, I • B_a, 1, I • 1}`. -/
private abbrev matDecompIdx (N : ℕ) :=
  Fin (N ^ 2 - 1) ⊕ Fin (N ^ 2 - 1) ⊕ Fin 2

private def matDecompVec (N : ℕ) [Fact (2 ≤ N)] :
    matDecompIdx N → Matrix (Fin N) (Fin N) ℂ
  | Sum.inl a => (sunBasis N a).1
  | Sum.inr (Sum.inl a) => Complex.I • (sunBasis N a).1
  | Sum.inr (Sum.inr 0) => (1 : Matrix (Fin N) (Fin N) ℂ)
  | Sum.inr (Sum.inr 1) => Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)

private def skewPart (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / 2 : ℝ) • (M - star M)

private def hermPart (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / 2 : ℝ) • (M + star M)

private def matDecompProj (N : ℕ) [Fact (2 ≤ N)] (M : Matrix (Fin N) (Fin N) ℂ) :
    LieSU N × LieSU N × ℝ × ℝ :=
  let hN : 2 ≤ N := Fact.out
  let A := skewPart N M
  let H := -(Complex.I • hermPart N M)
  let s : ℝ := (Matrix.trace A).im / (N : ℝ)
  let r : ℝ := (Matrix.trace (hermPart N M)).re / (N : ℝ)
  let A₀ : Matrix (Fin N) (Fin N) ℂ := A - ((s : ℂ) * Complex.I) • 1
  let H₀ : Matrix (Fin N) (Fin N) ℂ := H + ((r : ℂ) * Complex.I) • 1
  have hA_skew : star A = -A := by
    simp only [A, skewPart, star_smul, star_sub, star_star, star_trivial, ← smul_neg, neg_sub]
  have hH_herm : star (hermPart N M) = hermPart N M := by
    simp only [hermPart, star_smul, star_add, star_star, star_trivial, add_comm]
  have hH_skew : star H = -H := by
    simp only [H, star_neg, star_smul, Complex.star_def, Complex.conj_I, hH_herm, neg_smul, neg_neg]
  have htrA_re : (Matrix.trace A).re = 0 := by
    have h1 : star (Matrix.trace A) = -Matrix.trace A := by
      rw [← Matrix.trace_conjTranspose]; change Matrix.trace (star A) = _; rw [hA_skew, Matrix.trace_neg]
    have h2 := congrArg Complex.re h1; simp at h2; linarith
  have htrH_im : (Matrix.trace (hermPart N M)).im = 0 := by
    have h1 : star (Matrix.trace (hermPart N M)) = Matrix.trace (hermPart N M) := by
      rw [← Matrix.trace_conjTranspose]; change Matrix.trace (star _) = _; rw [hH_herm]
    have h2 := congrArg Complex.im h1; simp at h2; linarith
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA0_mem : A₀ ∈ LieSU N := by
    refine ⟨?_, ?_⟩
    · simp only [A₀, star_sub, hA_skew, star_smul, star_mul, Complex.star_def, Complex.conj_I,
        Complex.conj_ofReal, star_one]
      rw [neg_mul, mul_comm Complex.I (s : ℂ), neg_smul]; abel
    · simp only [A₀, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul]
      have htrA_eq : Matrix.trace A = ((Matrix.trace A).im : ℂ) * Complex.I :=
        Complex.ext (by simp [htrA_re]) (by simp)
      rw [htrA_eq]; dsimp [s]; push_cast; field_simp [hNc]; ring
  have hH0_mem : H₀ ∈ LieSU N := by
    refine ⟨?_, ?_⟩
    · simp only [H₀, star_add, hH_skew, star_smul, star_mul, Complex.star_def, Complex.conj_I,
        Complex.conj_ofReal, star_one]
      rw [neg_mul, mul_comm Complex.I (r : ℂ), neg_smul]; abel
    · simp only [H₀, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul, H, Matrix.trace_neg]
      have htrH_eq : Matrix.trace (hermPart N M) = ((Matrix.trace (hermPart N M)).re : ℂ) :=
        Complex.ext (by simp) (by simp [htrH_im])
      rw [htrH_eq]; dsimp [r]; push_cast; field_simp [hNc]; ring
  (⟨A₀, hA0_mem⟩, ⟨H₀, hH0_mem⟩, r, s)

private theorem matDecomp_eq (N : ℕ) [Fact (2 ≤ N)] (M : Matrix (Fin N) (Fin N) ℂ) :
    let (A₀, H₀, r, s) := matDecompProj N M
    M = A₀.1 + Complex.I • H₀.1 + r • (1 : Matrix (Fin N) (Fin N) ℂ) +
      s • (Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  dsimp only [matDecompProj]
  have hsplit : M = skewPart N M + hermPart N M := by
    dsimp [skewPart, hermPart]
    rw [← smul_add]
    have : M - star M + (M + star M) = (2 : ℝ) • M := by
      rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  set s : ℝ := (Matrix.trace (skewPart N M)).im / (N : ℝ)
  set r : ℝ := (Matrix.trace (hermPart N M)).re / (N : ℝ)
  have hA : skewPart N M = (skewPart N M - ((s : ℂ) * Complex.I) • 1) +
      s • (Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [show ((s : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) =
        s • (Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)) by
      rw [mul_smul]; rfl]
    abel
  have hH : hermPart N M = Complex.I • (-(Complex.I • hermPart N M) +
      ((r : ℂ) * Complex.I) • 1) +
      r • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    simp only [smul_add, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    have hcoeff : (Complex.I * ((r : ℂ) * Complex.I)) • (1 : Matrix (Fin N) (Fin N) ℂ) =
        -(r • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
      have hc : Complex.I * ((r : ℂ) * Complex.I) = -(r : ℂ) := by
        rw [mul_left_comm, Complex.I_mul_I]; ring
      rw [hc, neg_smul]; rfl
    rw [hcoeff]; abel
  conv_lhs => rw [hsplit, hA, hH]
  abel

private def matDecompBasis (N : ℕ) [Fact (2 ≤ N)] :
    Module.Basis (matDecompIdx N) ℝ (Matrix (Fin N) (Fin N) ℂ) :=
  Module.Basis.mk
    (Fintype.linearIndependent_iff.mpr fun c hc idx => by
      have hN : 2 ≤ N := Fact.out
      let X : LieSU N := ∑ a : Fin (N ^ 2 - 1), c (Sum.inl a) • sunBasis N a
      let Y : LieSU N := ∑ a : Fin (N ^ 2 - 1), c (Sum.inr (Sum.inl a)) • sunBasis N a
      let r : ℝ := c (Sum.inr (Sum.inr 0))
      let s : ℝ := c (Sum.inr (Sum.inr 1))
      have hsum : X.1 + Complex.I • Y.1 + r • (1 : Matrix (Fin N) (Fin N) ℂ) +
          s • (Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)) = 0 := by
        have hc' : (∑ a : Fin (N ^ 2 - 1), c (Sum.inl a) • (sunBasis N a).1) +
            ((∑ a : Fin (N ^ 2 - 1), c (Sum.inr (Sum.inl a)) • (Complex.I • (sunBasis N a).1)) +
              (c (Sum.inr (Sum.inr 0)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
               c (Sum.inr (Sum.inr 1)) • (Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)))) = 0 := by
          have := hc
          change ∑ i : Fin (N ^ 2 - 1) ⊕ Fin (N ^ 2 - 1) ⊕ Fin 2, c i • matDecompVec N i = 0 at this
          simpa only [Fintype.sum_sum_type, Fin.sum_univ_two, matDecompVec] using this
        have hX : X.1 = ∑ a : Fin (N ^ 2 - 1), c (Sum.inl a) • (sunBasis N a).1 := by
          simp [X, SetLike.val_smul]
        have hY : Complex.I • Y.1 =
            ∑ a : Fin (N ^ 2 - 1), c (Sum.inr (Sum.inl a)) • (Complex.I • (sunBasis N a).1) := by
          simp [Y, SetLike.val_smul, Finset.smul_sum, smul_comm Complex.I]
        rw [hX, hY]
        dsimp only [r, s]
        rw [← hc']; abel
      have h_skew_eq : skewPart N (X.1 + Complex.I • Y.1 + r • 1 + s • (Complex.I • 1)) =
          X.1 + s • (Complex.I • 1) := by
        dsimp [skewPart]
        simp only [star_add, X.2.1, star_smul, Complex.star_def, Complex.conj_I, Y.2.1,
          star_one, star_trivial, neg_smul, smul_neg, neg_neg]
        have : X.1 + Complex.I • Y.1 + r • 1 + s • (Complex.I • 1) -
            (-X.1 + Complex.I • Y.1 + r • 1 + -(s • (Complex.I • 1))) =
            (2 : ℝ) • (X.1 + s • (Complex.I • 1)) := by
          rw [two_smul]; abel
        rw [this, smul_smul]; norm_num
      have h_herm_eq : hermPart N (X.1 + Complex.I • Y.1 + r • 1 + s • (Complex.I • 1)) =
          Complex.I • Y.1 + r • 1 := by
        dsimp [hermPart]
        simp only [star_add, X.2.1, star_smul, Complex.star_def, Complex.conj_I, Y.2.1,
          star_one, star_trivial, neg_smul, smul_neg, neg_neg]
        have : X.1 + Complex.I • Y.1 + r • 1 + s • (Complex.I • 1) +
            (-X.1 + Complex.I • Y.1 + r • 1 + -(s • (Complex.I • 1))) =
            (2 : ℝ) • (Complex.I • Y.1 + r • 1) := by
          rw [two_smul]; abel
        rw [this, smul_smul]; norm_num
      have h1 : X.1 + s • (Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)) = 0 := by
        rw [← h_skew_eq, hsum]; simp [skewPart]
      have h2 : Complex.I • Y.1 + r • (1 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
        rw [← h_herm_eq, hsum]; simp [hermPart]
      have hs0 : s = 0 := by
        have ht := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => (Matrix.trace M).im) h1
        simp [X.2.2, Complex.real_smul] at ht
        exact ht.resolve_right (by omega)
      have hr0 : r = 0 := by
        have ht := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => (Matrix.trace M).re) h2
        simp [Y.2.2, Complex.real_smul] at ht
        exact ht.resolve_right (by omega)
      have hX0 : X = 0 := Subtype.ext (by simpa [hs0] using h1)
      have hY0 : Y = 0 := Subtype.ext (by
        have hIY : Complex.I • Y.1 = 0 := by simpa [hr0] using h2
        exact (smul_eq_zero.mp hIY).resolve_left Complex.I_ne_zero)
      rcases idx with a | (a | k)
      · have h0 : sunInner N X (sunBasis N a) = 0 := by rw [hX0, map_zero, LinearMap.zero_apply]
        simp only [X, map_sum, map_smul, LinearMap.coe_sum, LinearMap.smul_apply,
          Finset.sum_apply, smul_eq_mul, sunBasis_orthonormal, mul_ite, mul_one, mul_zero] at h0
        simpa using h0
      · have h0 : sunInner N Y (sunBasis N a) = 0 := by rw [hY0, map_zero, LinearMap.zero_apply]
        simp only [Y, map_sum, map_smul, LinearMap.coe_sum, LinearMap.smul_apply,
          Finset.sum_apply, smul_eq_mul, sunBasis_orthonormal, mul_ite, mul_one, mul_zero] at h0
        simpa using h0
      · fin_cases k
        · exact hr0
        · exact hs0)
    (fun M _ => by
      have h := matDecomp_eq N M
      set A₀ := (matDecompProj N M).1
      set H₀ := (matDecompProj N M).2.1
      set r := (matDecompProj N M).2.2.1
      set s := (matDecompProj N M).2.2.2
      rw [show M = A₀.1 + Complex.I • H₀.1 + r • 1 + s • (Complex.I • 1) from h]
      have hA : A₀.1 = ∑ a : Fin (N ^ 2 - 1), sunInner N A₀ (sunBasis N a) • matDecompVec N (Sum.inl a) := by
        simpa [matDecompVec, Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val (sun_expand N A₀)
      have hH : Complex.I • H₀.1 =
          ∑ a : Fin (N ^ 2 - 1), sunInner N H₀ (sunBasis N a) • matDecompVec N (Sum.inr (Sum.inl a)) := by
        have := congrArg (fun Z : Matrix (Fin N) (Fin N) ℂ => Complex.I • Z)
          (congrArg Subtype.val (sun_expand N H₀))
        simpa [matDecompVec, Submodule.coe_sum, SetLike.val_smul, Finset.smul_sum, smul_comm Complex.I] using this
      rw [hA, hH]
      exact Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.add_mem _
            (Submodule.sum_mem _ fun a _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (Sum.inl a))))
            (Submodule.sum_mem _ fun a _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (Sum.inr (Sum.inl a))))))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inr 0), rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inr 1), rfl⟩)))

private theorem trace_adMat_eq_two_mul_ad (N : ℕ) [Fact (2 ≤ N)] (X Y : LieSU N) :
    LinearMap.trace ℝ (Matrix (Fin N) (Fin N) ℂ) ((adMat N X.1).comp (adMat N Y.1)) =
      2 * LinearMap.trace ℝ (LieSU N)
        ((LieAlgebra.ad ℝ (LieSU N) X).comp (LieAlgebra.ad ℝ (LieSU N) Y)) := by
  let T := (adMat N X.1).comp (adMat N Y.1)
  let adXY := (LieAlgebra.ad ℝ (LieSU N) X).comp (LieAlgebra.ad ℝ (LieSU N) Y)
  have hT_coe : ∀ Z : LieSU N, T Z.1 = (adXY Z).1 := fun _ => rfl
  have h_repr_inl : ∀ (Z : LieSU N) (a : Fin (N ^ 2 - 1)),
      (matDecompBasis N).repr Z.1 (Sum.inl a) = sunInner N Z (sunBasis N a) := fun Z a => by
    have hZ : Z.1 = ∑ b : Fin (N ^ 2 - 1),
        sunInner N Z (sunBasis N b) • (matDecompBasis N) (Sum.inl b) := by
      have := congrArg Subtype.val (sun_expand N Z)
      simpa [matDecompBasis, matDecompVec, Submodule.coe_sum, SetLike.val_smul] using this
    conv_lhs => rw [hZ, map_sum]
    change (∑ b : Fin (N ^ 2 - 1),
      (matDecompBasis N).repr (sunInner N Z (sunBasis N b) • (matDecompBasis N) (Sum.inl b))) (Sum.inl a) = _
    rw [Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single a]
    · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · intro b _ hba
      have hne : (Sum.inl b : matDecompIdx N) ≠ Sum.inl a := fun h => hba (Sum.inl.inj h)
      rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, smul_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
  have h_repr_inr : ∀ (Z : LieSU N) (a : Fin (N ^ 2 - 1)),
      (matDecompBasis N).repr (Complex.I • Z.1) (Sum.inr (Sum.inl a)) =
        sunInner N Z (sunBasis N a) := fun Z a => by
    have hZ : Complex.I • Z.1 = ∑ b : Fin (N ^ 2 - 1),
        sunInner N Z (sunBasis N b) • (matDecompBasis N) (Sum.inr (Sum.inl b)) := by
      have := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => Complex.I • M)
        (congrArg Subtype.val (sun_expand N Z))
      simpa [matDecompBasis, matDecompVec, Submodule.coe_sum, SetLike.val_smul,
        Finset.smul_sum, smul_comm Complex.I] using this
    conv_lhs => rw [hZ, map_sum]
    change (∑ b : Fin (N ^ 2 - 1),
      (matDecompBasis N).repr (sunInner N Z (sunBasis N b) • (matDecompBasis N) (Sum.inr (Sum.inl b))))
      (Sum.inr (Sum.inl a)) = _
    rw [Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single a]
    · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · intro b _ hba
      have hne : (Sum.inr (Sum.inl b) : matDecompIdx N) ≠ Sum.inr (Sum.inl a) :=
        fun h => hba (Sum.inl.inj (Sum.inr.inj h))
      rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, smul_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [LinearMap.trace_eq_matrix_trace ℝ (matDecompBasis N) T,
      LinearMap.trace_eq_matrix_trace ℝ (sunBasisObj N) adXY]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  have h_sum_split : ∑ i : matDecompIdx N,
      (matDecompBasis N).repr (T ((matDecompBasis N) i)) i =
      (∑ a : Fin (N ^ 2 - 1),
        (matDecompBasis N).repr (T ((matDecompBasis N) (Sum.inl a))) (Sum.inl a)) +
      (∑ a : Fin (N ^ 2 - 1),
        (matDecompBasis N).repr (T ((matDecompBasis N) (Sum.inr (Sum.inl a)))) (Sum.inr (Sum.inl a))) +
      ((matDecompBasis N).repr (T ((matDecompBasis N) (Sum.inr (Sum.inr 0)))) (Sum.inr (Sum.inr 0)) +
       (matDecompBasis N).repr (T ((matDecompBasis N) (Sum.inr (Sum.inr 1)))) (Sum.inr (Sum.inr 1))) := by
    let g : Fin (N ^ 2 - 1) ⊕ Fin (N ^ 2 - 1) ⊕ Fin 2 → ℝ := fun i =>
      (matDecompBasis N).repr (T ((matDecompBasis N) i)) i
    change ∑ i : Fin (N ^ 2 - 1) ⊕ Fin (N ^ 2 - 1) ⊕ Fin 2, g i = _
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, g, add_assoc]
  rw [h_sum_split]
  have h_one : T ((matDecompBasis N) (Sum.inr (Sum.inr 0))) = 0 := by
    simp [matDecompBasis, matDecompVec, T, adMat]
  have h_Ione : T ((matDecompBasis N) (Sum.inr (Sum.inr 1))) = 0 := by
    simp [matDecompBasis, matDecompVec, T, adMat]
  simp only [h_one, h_Ione, map_zero, Finsupp.coe_zero, Pi.zero_apply, add_zero]
  have h_ad_diag : ∀ a : Fin (N ^ 2 - 1),
      (sunBasisObj N).repr (adXY ((sunBasisObj N) a)) a =
        sunInner N (adXY (sunBasis N a)) (sunBasis N a) := fun a => by
    rw [sunBasisObj_apply]
    conv_lhs => rw [sun_expand N (adXY (sunBasis N a)), map_sum]
    simp only [map_smul, ← sunBasisObj_apply, Module.Basis.repr_self,
      Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h_sum1 : ∑ a : Fin (N ^ 2 - 1),
      (matDecompBasis N).repr (T ((matDecompBasis N) (Sum.inl a))) (Sum.inl a) =
      ∑ a : Fin (N ^ 2 - 1), sunInner N (adXY (sunBasis N a)) (sunBasis N a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hb : (matDecompBasis N) (Sum.inl a) = (sunBasis N a).1 := by
      simp [matDecompBasis, matDecompVec]
    rw [hb, hT_coe, h_repr_inl]
  have h_sum2 : ∑ a : Fin (N ^ 2 - 1),
      (matDecompBasis N).repr (T ((matDecompBasis N) (Sum.inr (Sum.inl a)))) (Sum.inr (Sum.inl a)) =
      ∑ a : Fin (N ^ 2 - 1), sunInner N (adXY (sunBasis N a)) (sunBasis N a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hb : (matDecompBasis N) (Sum.inr (Sum.inl a)) = Complex.I • (sunBasis N a).1 := by
      simp [matDecompBasis, matDecompVec]
    have hTI : T (Complex.I • (sunBasis N a).1) = Complex.I • (adXY (sunBasis N a)).1 := by
      change adMat N X.1 (adMat N Y.1 _) = _
      rw [adMat_I_smul, adMat_I_smul]; rfl
    rw [hb, hTI, h_repr_inr]
  simp_rw [h_ad_diag]
  rw [h_sum1, h_sum2]; ring

theorem sun_killing_casimir_identity (N : ℕ) [Fact (2 ≤ N)] (X Y : LieSU N) :
    let adX := LieAlgebra.ad ℝ (LieSU N) X
    let adY := LieAlgebra.ad ℝ (LieSU N) Y
    LinearMap.trace ℝ (LieSU N) (adX.comp adY) = -(N : ℝ) * sunInner N X Y := by
  have h1 := trace_adMat_comp_eq N X Y
  have h2 := trace_adMat_eq_two_mul_ad N X Y
  have h_eq : LinearMap.trace ℝ (LieSU N)
      ((LieAlgebra.ad ℝ (LieSU N) X).comp (LieAlgebra.ad ℝ (LieSU N) Y)) =
      2 * (N : ℝ) * (Matrix.trace (X.1 * Y.1)).re := by linarith
  simp only [sunInner, LinearMap.coe_mk, AddHom.coe_mk, sunInnerFun]
  linarith

/-! ============================================================================
    SECTION 5: LOCAL HOMEOMORPHISM, ONE-PARAMETER BIJECTION & `LieBasisData`
    ============================================================================ -/

private def sunProjLocal (N : ℕ) [Fact (2 ≤ N)] :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] LieSU N :=
  let toLie : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] LieSU N :=
    { toFun := fun X =>
        let A := (1 / 2 : ℝ) • (X - star X)
        let B := A - ((1 / (N : ℂ)) * Matrix.trace A) • (1 : Matrix (Fin N) (Fin N) ℂ)
        ⟨B, by
          have hN : 2 ≤ N := Fact.out
          have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hA_skew : star A = -A := by
            simp only [A, star_smul, star_sub, star_star, star_trivial, ← smul_neg, neg_sub]
          have htr_skew : star (Matrix.trace A) = -Matrix.trace A := by
            rw [← Matrix.trace_conjTranspose]
            change Matrix.trace (star A) = -Matrix.trace A
            rw [hA_skew, Matrix.trace_neg]
          have hB_skew : star B = -B := by
            simp only [B, star_sub, hA_skew, star_smul, star_one]
            have h_conj : star ((1 / (N : ℂ)) * Matrix.trace A) =
                -((1 / (N : ℂ)) * Matrix.trace A) := by
              rw [star_mul, htr_skew]
              have h1N : star (1 / (N : ℂ)) = (1 / (N : ℂ)) := by simp
              rw [h1N]; ring
            rw [h_conj]; simp only [neg_smul]; abel
          have hB_tr : Matrix.trace B = 0 := by
            simp only [B, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
              Fintype.card_fin, smul_eq_mul]
            field_simp [hNc]; ring
          exact ⟨hB_skew, hB_tr⟩⟩
      map_add' := fun X Y => by
        apply Subtype.ext
        have hA : (1 / 2 : ℝ) • ((X + Y) - star (X + Y)) =
            (1 / 2 : ℝ) • (X - star X) + (1 / 2 : ℝ) • (Y - star Y) := by
          rw [star_add, show X + Y - (star X + star Y) = (X - star X) + (Y - star Y) by abel,
            smul_add]
        change (1 / 2 : ℝ) • ((X + Y) - star (X + Y)) -
            ((1 / (N : ℂ)) * Matrix.trace ((1 / 2 : ℝ) • ((X + Y) - star (X + Y)))) • 1 =
          ((1 / 2 : ℝ) • (X - star X) -
            ((1 / (N : ℂ)) * Matrix.trace ((1 / 2 : ℝ) • (X - star X))) • 1) +
          ((1 / 2 : ℝ) • (Y - star Y) -
            ((1 / (N : ℂ)) * Matrix.trace ((1 / 2 : ℝ) • (Y - star Y))) • 1)
        rw [hA, Matrix.trace_add, mul_add, add_smul]
        abel
      map_smul' := fun c X => by
        apply Subtype.ext
        have hA : (1 / 2 : ℝ) • (c • X - star (c • X)) =
            c • ((1 / 2 : ℝ) • (X - star X)) := by
          rw [star_smul, star_trivial, ← smul_sub, smul_comm]
        change (1 / 2 : ℝ) • (c • X - star (c • X)) -
            ((1 / (N : ℂ)) * Matrix.trace ((1 / 2 : ℝ) • (c • X - star (c • X)))) • 1 =
          c • ((1 / 2 : ℝ) • (X - star X) -
            ((1 / (N : ℂ)) * Matrix.trace ((1 / 2 : ℝ) • (X - star X))) • 1)
        rw [hA, Matrix.trace_smul, smul_sub]
        simp only [Complex.real_smul, mul_left_comm (1 / (N : ℂ)) (c : ℂ)]
        rw [mul_smul]
        ext i j; simp [Complex.real_smul]; ring }
  { toLinearMap := toLie
    cont := toLie.continuous_of_finiteDimensional }

private theorem sunProjLocal_coe {N : ℕ} [Fact (2 ≤ N)] (X : LieSU N) :
    sunProjLocal N X.1 = X := by
  apply Subtype.ext
  change (1 / 2 : ℝ) • (X.1 - star X.1) -
    ((1 / (N : ℂ)) * Matrix.trace ((1 / 2 : ℝ) • (X.1 - star X.1))) • 1 = X.1
  rw [X.2.1, sub_neg_eq_add, ← two_smul ℝ X.1, smul_smul]
  norm_num
  simp [X.2.2]

section SUNExpProperties

open scoped Matrix.Norms.Operator

theorem sunExp_zsmul (N : ℕ) (m : ℤ) (X : LieSU N) :
    sunExp N ((m : ℝ) • X) = (sunExp N X) ^ m := by
  induction m using Int.induction_on with
  | zero => simp [sunExp_zero]
  | succ k ih =>
    rw [show (((k : ℤ) + 1 : ℤ) : ℝ) = (k : ℝ) + 1 by push_cast; rfl,
      sunExp_smul_add, show ((k : ℝ)) = ((k : ℤ) : ℝ) by push_cast; rfl, ih,
      one_smul, zpow_add_one]
  | pred k ih =>
    rw [show ((-(k : ℤ) - 1 : ℤ) : ℝ) • X = ((-(k : ℤ) : ℤ) : ℝ) • X + (-1 : ℝ) • X by
      push_cast; rw [sub_eq_add_neg, add_smul, neg_one_smul]]
    have h_comm : ⁅((-(k : ℤ) : ℤ) : ℝ) • X, (-1 : ℝ) • X⁆ = 0 := by
      apply Subtype.ext
      change (((-(k : ℤ) : ℤ) : ℝ) • X.1) * ((-1 : ℝ) • X.1) -
        ((-1 : ℝ) • X.1) * (((-(k : ℤ) : ℤ) : ℝ) • X.1) = 0
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      ring_nf; simp
    rw [sunExp_add_of_commute N _ _ h_comm, ih, neg_one_smul]
    have h_inv : sunExp N (-X) = (sunExp N X)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← sunExp_add_of_commute N X (-X) (by simp [lie_neg]), add_neg_cancel, sunExp_zero]
    rw [h_inv, zpow_sub_one]

private theorem sun_matrix_exp_entry_hasDerivAt_local {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • A)) i j) (A i j) 0 := by
  let : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedAlgebra
  have h_exp : @HasDerivAt ℝ _ (Matrix (Fin N) (Fin N) ℂ)
      Matrix.linftyOpNormedRing.toAddCommGroup _ _ _
      (fun t : ℝ => NormedSpace.exp (t • A)) (A * NormedSpace.exp ((0 : ℝ) • A)) 0 :=
    hasDerivAt_exp_smul_const' A (0 : ℝ)
  have h_mul : A * NormedSpace.exp ((0 : ℝ) • A) = A := by
    rw [zero_smul, NormedSpace.exp_zero, mul_one]
  rw [h_mul] at h_exp
  let evL : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ev : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
    { toLinearMap := evL
      cont := LinearMap.continuous_of_finiteDimensional evL }
  exact ev.hasFDerivAt.comp_hasDerivAt 0 h_exp

private theorem sun_matrix_det_exp_local (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.det (NormedSpace.exp A) = Complex.exp (Matrix.trace A) := by
  let g : ℝ → ℂ := fun t => Matrix.det (NormedSpace.exp (t • A))
  have hg_zero : HasDerivAt g (Matrix.trace A) 0 := by
    have h_entry := sun_matrix_exp_entry_hasDerivAt_local A
    have h_det : HasDerivAt (fun t : ℝ => ∑ σ : Equiv.Perm (Fin N),
        (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin N, (NormedSpace.exp (t • A)) (σ i) i)
        (∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℂ) *
          ∑ j : Fin N, A (σ j) j *
            ∏ i ∈ Finset.univ.erase j, (NormedSpace.exp ((0 : ℝ) • A)) (σ i) i) 0 := by
      refine HasDerivAt.fun_sum (u := Finset.univ) fun σ _ => ?_
      have h_prod := HasDerivAt.finsetProd (u := Finset.univ)
        (fun i _ => h_entry (σ i) i)
      have h_cm := h_prod.const_mul (Equiv.Perm.sign σ : ℂ)
      refine (h_cm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)).congr_deriv ?_
      simp only [smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h_eq_g : (fun t : ℝ => ∑ σ : Equiv.Perm (Fin N),
        (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin N, (NormedSpace.exp (t • A)) (σ i) i) = g := by
      ext t
      simp [g, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [h_eq_g] at h_det
    have h_sum_eq : (∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℂ) *
        ∑ j : Fin N, A (σ j) j *
          ∏ i ∈ Finset.univ.erase j, (NormedSpace.exp ((0 : ℝ) • A)) (σ i) i) =
        Matrix.trace A := by
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin N))]
      · simp [Matrix.trace, zero_smul, NormedSpace.exp_zero]
      · intro σ _ hσ
        have h_zero : ∀ j : Fin N,
            ∏ i ∈ Finset.univ.erase j, (1 : Matrix (Fin N) (Fin N) ℂ) (σ i) i = 0 := fun j => by
          have h_exists : ∃ i ∈ Finset.univ.erase j, σ i ≠ i := by
            by_cases hσj : σ j = j
            · have hσ_ne : ∃ a : Fin N, σ a ≠ a := by
                by_contra h_all; push Not at h_all; exact hσ (Equiv.ext h_all)
              rcases hσ_ne with ⟨a, ha⟩
              exact ⟨a, Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hσj), Finset.mem_univ a⟩, ha⟩
            · exact ⟨σ j, Finset.mem_erase.mpr ⟨hσj, Finset.mem_univ (σ j)⟩,
                fun h => hσj (σ.injective h)⟩
          rcases h_exists with ⟨i, hi_mem, hi_ne⟩
          exact Finset.prod_eq_zero hi_mem (by simp [hi_ne])
        simp [zero_smul, NormedSpace.exp_zero, h_zero]
      · intro h1; exact absurd (Finset.mem_univ (1 : Equiv.Perm (Fin N))) h1
    exact h_det.congr_deriv h_sum_eq
  let f : ℝ → ℂ := fun t => g t * Complex.exp (-(t : ℂ) * Matrix.trace A)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f 0 t := fun t => by
    have hg_t : HasDerivAt g (g t * Matrix.trace A) t := by
      have h_mul : ∀ s : ℝ, g (t + s) = g t * g s := fun s => by
        dsimp [g]
        rw [← Matrix.det_mul, ← Matrix.exp_add_of_commute (t • A) (s • A)
          ((Commute.refl A).smul_left t |>.smul_right s), ← add_smul]
      have h_der : HasDerivAt (fun s : ℝ => g t * g s) (g t * Matrix.trace A) 0 :=
        hg_zero.const_mul (g t)
      have h_shift : HasDerivAt (fun s : ℝ => g (s - t + t)) (g t * Matrix.trace A) t := by
        have h_at : HasDerivAt (fun s => g t * g s) (g t * Matrix.trace A) (t - t) := by
          rw [sub_self]; exact h_der
        have h_sub : HasDerivAt (fun s : ℝ => s - t) 1 t := by
          simpa using (hasDerivAt_id t).sub_const t
        have h_c : HasDerivAt ((fun s => g t * g s) ∘ fun s => s - t)
            ((1 : ℝ) • (g t * Matrix.trace A)) t :=
          HasDerivAt.scomp (h := fun s : ℝ => s - t) t h_at h_sub
        rw [one_smul] at h_c
        have h_eq : (fun s : ℝ => g t * g (s - t)) = fun s : ℝ => g (s - t + t) := by
          ext s; rw [← h_mul (s - t), add_comm t (s - t)]
        exact h_eq ▸ h_c
      simpa using h_shift
    have h_exp_t : HasDerivAt (fun s : ℝ => Complex.exp (-(s : ℂ) * Matrix.trace A))
        (Complex.exp (-(t : ℂ) * Matrix.trace A) * (-Matrix.trace A)) t := by
      have h_lin : HasDerivAt (fun s : ℝ => -(s : ℂ) * Matrix.trace A) (-Matrix.trace A) t := by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        simpa using (h1.neg.mul_const (Matrix.trace A))
      exact h_lin.cexp
    exact (hg_t.mul h_exp_t).congr_deriv (by ring)
  have hf_const := is_const_of_deriv_eq_zero (fun t => (hf_deriv t).differentiableAt)
    (fun t => (hf_deriv t).deriv) 1 0
  have hf_0 : f 0 = 1 := by simp [f, g]
  have hf_1 : f 1 = Matrix.det (NormedSpace.exp A) * Complex.exp (-Matrix.trace A) := by
    simp [f, g]
  rw [hf_0, hf_1] at hf_const
  calc Matrix.det (NormedSpace.exp A)
      = Matrix.det (NormedSpace.exp A) * Complex.exp (-Matrix.trace A) *
          Complex.exp (Matrix.trace A) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = 1 * Complex.exp (Matrix.trace A) := by rw [hf_const]
    _ = Complex.exp (Matrix.trace A) := one_mul _

theorem sunExp_local_homeomorph (N : ℕ) [Fact (2 ≤ N)] :
    ∃ (U : Set (LieSU N)) (V : Set (SUN N)),
      IsOpen U ∧ (0 : LieSU N) ∈ U ∧ IsOpen V ∧ (1 : SUN N) ∈ V ∧
      Set.BijOn (sunExp N) U V ∧ ContinuousOn (sunExp N) U ∧
      ∀ ⦃x⦄, x ∈ U → ∀ ⦃O : Set (LieSU N)⦄, IsOpen O → x ∈ O →
        sunExp N '' (U ∩ O) ∈ nhds (sunExp N x) := by
  let M := Matrix (Fin N) (Fin N) ℂ
  have h_contDiff0 : ContDiffAt ℝ ω (NormedSpace.exp : M → M) 0 :=
    (NormedSpace.exp_analytic 0).contDiffAt
  have h_deriv0 : HasFDerivAt (NormedSpace.exp : M → M)
      ((ContinuousLinearEquiv.refl ℝ M : M ≃L[ℝ] M) : M →L[ℝ] M) 0 :=
    hasStrictFDerivAt_exp_zero.hasFDerivAt
  let φ := h_contDiff0.toOpenPartialHomeomorph (NormedSpace.exp : M → M) h_deriv0 (by simp)
  have hφ_coe : ∀ X : M, φ X = NormedSpace.exp X :=
    congrFun (h_contDiff0.toOpenPartialHomeomorph_coe h_deriv0 (by simp))
  have h0_src : (0 : M) ∈ φ.source :=
    h_contDiff0.mem_toOpenPartialHomeomorph_source h_deriv0 (by simp)
  have h_tr_cont : Continuous (fun X : M => ‖Matrix.trace X‖) := by
    let trL : M →ₗ[ℝ] ℂ :=
      { toFun := Matrix.trace
        map_add' := Matrix.trace_add
        map_smul' := fun c X => by
          simp only [Matrix.trace, Matrix.diag, Finset.smul_sum]
          refine Finset.sum_congr rfl fun _ _ => Complex.real_smul }
    exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional trL)
  let B_tr : Set M := {X : M | ‖Matrix.trace X‖ < 2 * Real.pi}
  have hB_open : IsOpen B_tr := isOpen_lt h_tr_cont continuous_const
  have h0B : (0 : M) ∈ B_tr := by simp [B_tr, Real.pi_pos]
  have h_star_cont : Continuous (star : M → M) := by
    let starL : M →ₗ[ℝ] M :=
      { toFun := star
        map_add' := star_add
        map_smul' := fun c X => by simp }
    exact starL.continuous_of_finiteDimensional
  let U₀ : Set M := φ.source ∩ (star ⁻¹' φ.source) ∩ (Neg.neg ⁻¹' φ.source) ∩ B_tr
  have hU₀_open : IsOpen U₀ :=
    ((φ.open_source.inter (φ.open_source.preimage h_star_cont)).inter
      (φ.open_source.preimage continuous_neg)).inter hB_open
  have h0U₀ : (0 : M) ∈ U₀ := by
    refine ⟨⟨⟨h0_src, ?_⟩, ?_⟩, h0B⟩
    · change star (0 : M) ∈ φ.source; rw [star_zero]; exact h0_src
    · change -(0 : M) ∈ φ.source; rw [neg_zero]; exact h0_src
  let V₀ : Set M := φ.target ∩ (φ.symm ⁻¹' U₀)
  have hV₀_open : IsOpen V₀ :=
    φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hU₀_open
  have h1V₀ : (1 : M) ∈ V₀ := by
    have h1_eq : (1 : M) = φ 0 := by rw [hφ_coe 0]; exact NormedSpace.exp_zero.symm
    refine ⟨?_, ?_⟩
    · rw [h1_eq]; exact φ.map_source h0_src
    · change φ.symm 1 ∈ U₀; rw [h1_eq, φ.left_inv h0_src]; exact h0U₀
  let U : Set (LieSU N) := (fun X : LieSU N => X.1) ⁻¹' U₀
  let V : Set (SUN N) := (fun g : SUN N => g.1) ⁻¹' V₀
  have h_symm_mem : ∀ g : SUN N, g ∈ V →
      φ.symm g.1 ∈ LieSU N ∧ NormedSpace.exp (φ.symm g.1) = g.1 := fun g hg => by
    have hg_tgt : g.1 ∈ φ.target := hg.1
    have hX₁_U₀ : φ.symm g.1 ∈ U₀ := hg.2
    have h_exp_X₁ : NormedSpace.exp (φ.symm g.1) = g.1 := by
      rw [← hφ_coe, φ.right_inv hg_tgt]
    have h_skew : star (φ.symm g.1) = -(φ.symm g.1) := by
      have h_exp_star : NormedSpace.exp (star (φ.symm g.1)) = star g.1 := by
        have h_ct : (NormedSpace.exp (φ.symm g.1))ᴴ = NormedSpace.exp (φ.symm g.1)ᴴ :=
          (Matrix.exp_conjTranspose (φ.symm g.1)).symm
        change NormedSpace.exp (φ.symm g.1)ᴴ = g.1ᴴ
        rw [← h_ct, h_exp_X₁]
      have h_exp_neg : NormedSpace.exp (-(φ.symm g.1)) = star g.1 := by
        have h_u : g.1 * star g.1 = 1 :=
          Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
        have h_mul : NormedSpace.exp (φ.symm g.1) * NormedSpace.exp (-(φ.symm g.1)) = 1 := by
          have h_add := Matrix.exp_add_of_commute (φ.symm g.1) (-(φ.symm g.1))
            (Commute.refl (φ.symm g.1)).neg_right
          rw [← h_add, add_neg_cancel, NormedSpace.exp_zero]
        rw [h_exp_X₁] at h_mul
        have h_u' : star g.1 * g.1 = 1 :=
          Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
        calc NormedSpace.exp (-(φ.symm g.1))
            = (star g.1 * g.1) * NormedSpace.exp (-(φ.symm g.1)) := by rw [h_u', Matrix.one_mul]
          _ = star g.1 * (g.1 * NormedSpace.exp (-(φ.symm g.1))) := by rw [Matrix.mul_assoc]
          _ = star g.1 := by rw [h_mul, Matrix.mul_one]
      have h_eq : φ (star (φ.symm g.1)) = φ (-(φ.symm g.1)) := by
        rw [hφ_coe, hφ_coe, h_exp_star, h_exp_neg]
      exact φ.injOn hX₁_U₀.1.1.2 hX₁_U₀.1.2 h_eq
    have h_tr0 : Matrix.trace (φ.symm g.1) = 0 := by
      have h_det : Complex.exp (Matrix.trace (φ.symm g.1)) = 1 := by
        rw [← sun_matrix_det_exp_local N (φ.symm g.1), h_exp_X₁]
        exact (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h_det
      have h_lt : ‖Matrix.trace (φ.symm g.1)‖ < 2 * Real.pi := hX₁_U₀.2
      rw [hn] at h_lt
      have hn0 : n = 0 := by
        have h_norm_eq : ‖(n : ℂ) * (2 * ↑Real.pi * Complex.I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
          simp [abs_of_pos Real.pi_pos]
        rw [h_norm_eq] at h_lt
        have h_abs : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos]
        exact Int.abs_lt_one_iff.mp (by exact_mod_cast h_abs)
      simp [hn, hn0]
    exact ⟨⟨h_skew, h_tr0⟩, h_exp_X₁⟩
  refine ⟨U, V, hU₀_open.preimage continuous_subtype_val, h0U₀,
    hV₀_open.preimage continuous_subtype_val, h1V₀, ?_, (sunExp_continuous N).continuousOn, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro X hX
      refine ⟨?_, ?_⟩
      · change NormedSpace.exp X.1 ∈ φ.target
        rw [← hφ_coe]; exact φ.map_source hX.1.1.1
      · change φ.symm (NormedSpace.exp X.1) ∈ U₀
        rw [← hφ_coe, φ.left_inv hX.1.1.1]; exact hX
    · intro X₁ hX₁ X₂ hX₂ h_eq
      apply Subtype.ext
      have h_eq' : φ X₁.1 = φ X₂.1 := by
        rw [hφ_coe, hφ_coe]; exact congrArg Subtype.val h_eq
      exact φ.injOn hX₁.1.1.1 hX₂.1.1.1 h_eq'
    · intro g hg
      obtain ⟨h_lie, h_exp⟩ := h_symm_mem g hg
      exact ⟨⟨φ.symm g.1, h_lie⟩, hg.2, Subtype.ext h_exp⟩
  · intro x hx O hO hxO
    let O₀ : Set M := (fun Y : M => sunProjLocal N Y) ⁻¹' O
    have hO₀_open : IsOpen O₀ := hO.preimage (sunProjLocal N).continuous
    have hO₀_eq : ∀ X : LieSU N, X.1 ∈ O₀ ↔ X ∈ O := fun X => by
      change sunProjLocal N X.1 ∈ O ↔ X ∈ O
      rw [sunProjLocal_coe]
    let W : Set (SUN N) := V ∩ ((fun g : SUN N => φ.symm g.1) ⁻¹' O₀)
    have hW_open : IsOpen W := by
      have h_cont : ContinuousOn (fun g : SUN N => φ.symm g.1) V :=
        φ.continuousOn_symm.comp continuous_subtype_val.continuousOn (fun g hg => hg.1)
      exact h_cont.isOpen_inter_preimage (hV₀_open.preimage continuous_subtype_val) hO₀_open
    have hx_W : sunExp N x ∈ W := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · change NormedSpace.exp x.1 ∈ φ.target
          rw [← hφ_coe]; exact φ.map_source hx.1.1.1
        · change φ.symm (NormedSpace.exp x.1) ∈ U₀
          rw [← hφ_coe, φ.left_inv hx.1.1.1]; exact hx
      · change φ.symm (NormedSpace.exp x.1) ∈ O₀
        rw [← hφ_coe, φ.left_inv hx.1.1.1]
        exact (hO₀_eq x).mpr hxO
    have hW_sub : W ⊆ sunExp N '' (U ∩ O) := by
      intro g ⟨hgV, hgO⟩
      obtain ⟨h_lie, h_exp⟩ := h_symm_mem g hgV
      let X : LieSU N := ⟨φ.symm g.1, h_lie⟩
      exact ⟨X, ⟨hgV.2, (hO₀_eq X).mp hgO⟩, Subtype.ext h_exp⟩
    exact mem_nhds_iff.mpr ⟨W, hW_sub, hW_open, hx_W⟩

theorem sun_exp_one_param_bijection (N : ℕ) [Fact (2 ≤ N)]
    (γ : Multiplicative ℝ →* SUN N) (hγ : Continuous γ) :
    ∃! X : LieSU N, ∀ t : ℝ, γ (Multiplicative.ofAdd t) = sunExp N (t • X) := by
  obtain ⟨U, _, hU_open, h0U, _, _, hBij, _, hOpenImg⟩ := sunExp_local_homeomorph N
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  let B2 : Set (LieSU N) := Metric.ball 0 (r / 2)
  have hB2_open : IsOpen B2 := Metric.isOpen_ball
  have h0B2 : (0 : LieSU N) ∈ B2 := Metric.mem_ball_self (by positivity)
  have h_nhds : sunExp N '' (U ∩ B2) ∈ nhds (1 : SUN N) := by
    rw [← sunExp_zero N]
    exact hOpenImg h0U hB2_open h0B2
  have hγ0 : ContinuousAt (fun t : ℝ => γ (Multiplicative.ofAdd t)) 0 :=
    (hγ.comp continuous_ofAdd).continuousAt
  have h_pre : (fun t : ℝ => γ (Multiplicative.ofAdd t)) ⁻¹'
      (sunExp N '' (U ∩ B2)) ∈ nhds (0 : ℝ) := by
    apply hγ0.preimage_mem_nhds
    simpa using h_nhds
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp h_pre
  let t₀ : ℝ := δ / 2
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; linarith
  have ht₀_mem : t₀ ∈ Metric.ball (0 : ℝ) δ := by
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht₀_pos]
    dsimp [t₀]; linarith
  obtain ⟨X₀, hX₀_mem, hX₀_eq⟩ := hδ_sub ht₀_mem
  have hX₀_norm : ‖X₀‖ < r / 2 := by
    simpa [B2, Metric.mem_ball, dist_zero_right] using hX₀_mem.2
  let X : LieSU N := t₀⁻¹ • X₀
  have h_dyadic_pow : ∀ n : ℕ,
      γ (Multiplicative.ofAdd (t₀ / 2 ^ n)) = sunExp N ((t₀ / 2 ^ n) • X) := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, div_one, X, smul_smul, mul_inv_cancel₀ ht₀_pos.ne', one_smul]
      exact hX₀_eq.symm
    | succ n ih =>
      have ht'_pos : 0 < t₀ / 2 ^ (n + 1) := div_pos ht₀_pos (by positivity)
      have ht'_le : t₀ / 2 ^ (n + 1) ≤ t₀ :=
        div_le_self ht₀_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      have ht'_mem : t₀ / 2 ^ (n + 1) ∈ Metric.ball (0 : ℝ) δ := by
        simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht'_pos]
        exact lt_of_le_of_lt ht'_le (by dsimp [t₀]; linarith)
      obtain ⟨Y, hY_mem, hY_eq⟩ := hδ_sub ht'_mem
      have hY_norm : ‖Y‖ < r / 2 := by
        simpa [B2, Metric.mem_ball, dist_zero_right] using hY_mem.2
      have h2Y_U : (2 : ℝ) • Y ∈ U := by
        apply hr_sub
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      have h_prev_U : (t₀ / 2 ^ n) • X ∈ U := by
        apply hr_sub
        have h_eq_X₀ : (t₀ / 2 ^ n) • X = ((2 : ℝ) ^ n)⁻¹ • X₀ := by
          simp only [X, smul_smul]; congr 1; field_simp
        rw [h_eq_X₀, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        have h_inv_le : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        nlinarith [norm_nonneg X₀]
      have h_exp_eq : sunExp N ((2 : ℝ) • Y) = sunExp N ((t₀ / 2 ^ n) • X) := by
        have h2_eq : (2 : ℝ) • Y = Y + Y := two_smul ℝ Y
        rw [h2_eq, sunExp_add_of_commute N _ _ (lie_self Y), hY_eq, ← map_mul, ← ofAdd_add]
        have h_add : t₀ / 2 ^ (n + 1) + t₀ / 2 ^ (n + 1) = t₀ / 2 ^ n := by ring
        rw [h_add, ih]
      have h_inj := hBij.injOn h2Y_U h_prev_U h_exp_eq
      have hY_eq_X : Y = (t₀ / 2 ^ (n + 1)) • X := by
        have h1 : (2 : ℝ)⁻¹ • ((2 : ℝ) • Y) = (2 : ℝ)⁻¹ • ((t₀ / 2 ^ n) • X) :=
          congrArg (fun Z : LieSU N => (2 : ℝ)⁻¹ • Z) h_inj
        simp only [smul_smul] at h1
        norm_num at h1
        have h_pow : 1 / 2 * (t₀ / 2 ^ n) = t₀ / 2 ^ (n + 1) := by rw [pow_succ]; ring
        rwa [h_pow] at h1
      dsimp only at hY_eq
      rw [← hY_eq, hY_eq_X]
  have h_dyadic : ∀ (m : ℤ) (n : ℕ),
      γ (Multiplicative.ofAdd ((m : ℝ) * (t₀ / 2 ^ n))) =
        sunExp N (((m : ℝ) * (t₀ / 2 ^ n)) • X) := fun m n => by
    have h_z : Multiplicative.ofAdd ((m : ℝ) * (t₀ / 2 ^ n)) =
        (Multiplicative.ofAdd (t₀ / 2 ^ n)) ^ m := by
      rw [← ofAdd_zsmul, zsmul_eq_mul]
    rw [h_z, map_zpow, h_dyadic_pow n, mul_smul, sunExp_zsmul]
  have h_all : ∀ t : ℝ, γ (Multiplicative.ofAdd t) = sunExp N (t • X) := fun t => by
    have h_dense : DenseRange (fun p : ℤ × ℕ => (p.1 : ℝ) * (t₀ / 2 ^ p.2)) := by
      rw [Metric.denseRange_iff]
      intro x ε hε
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε ht₀_pos) (by norm_num : (1 : ℝ) / 2 < 1)
      have hn' : t₀ / 2 ^ n < ε := by
        have h_eq : t₀ * ((1 : ℝ) / 2) ^ n = t₀ / 2 ^ n := by
          rw [one_div, inv_pow, div_eq_mul_inv]
        rw [← h_eq]
        exact (lt_div_iff₀' ht₀_pos).mp hn
      let s : ℝ := t₀ / 2 ^ n
      have hs_pos : 0 < s := div_pos ht₀_pos (by positivity)
      let m : ℤ := ⌊x / s⌋
      refine ⟨(m, n), ?_⟩
      rw [Real.dist_eq, abs_lt]
      have h_le : (m : ℝ) * s ≤ x := (le_div_iff₀ hs_pos).mp (Int.floor_le (x / s))
      have h_lt : x < ((m : ℝ) + 1) * s := (div_lt_iff₀ hs_pos).mp (Int.lt_floor_add_one (x / s))
      change -ε < x - (m : ℝ) * s ∧ x - (m : ℝ) * s < ε
      constructor <;> linarith
    have h_eq_fn : (fun t : ℝ => γ (Multiplicative.ofAdd t)) = (fun t : ℝ => sunExp N (t • X)) := by
      refine h_dense.equalizer (hγ.comp continuous_ofAdd)
        ((sunExp_continuous N).comp (continuous_id.smul continuous_const)) ?_
      funext ⟨m, n⟩
      exact h_dyadic m n
    exact congrFun h_eq_fn t
  refine ⟨X, h_all, ?_⟩
  intro Y hY
  have h_norm_pos : 0 < ‖X‖ + ‖Y‖ + 1 := by positivity
  let t : ℝ := r / (2 * (‖X‖ + ‖Y‖ + 1))
  have ht_pos : 0 < t := div_pos hr_pos (by positivity)
  have htX_U : t • X ∈ U := by
    apply hr_sub
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have h1 : t * ‖X‖ ≤ r / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg Y]
    linarith
  have htY_U : t • Y ∈ U := by
    apply hr_sub
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have h1 : t * ‖Y‖ ≤ r / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg X]
    linarith
  have h_eq : sunExp N (t • Y) = sunExp N (t • X) := by rw [← hY t, h_all t]
  have h_inj := hBij.injOn htY_U htX_U h_eq
  have h1 := congrArg (fun Z : LieSU N => t⁻¹ • Z) h_inj
  simpa [smul_smul, ht_pos.ne'] using h1

end SUNExpProperties

theorem sun_hasDerivAt_coord (N : ℕ) (A X Y : LieSU N) :
    HasDerivAt (fun t : ℝ => sunInner N (sunAdjointLin N (sunExp N (t • A)) X) Y)
      (sunInner N ⁅A, X⁆ Y) 0 := by
  have h_entry : ∀ i j : Fin N,
      HasDerivAt (fun t : ℝ => (sunAdjointLin N (sunExp N (t • A)) X).1 i j)
        ((A.1 * X.1 - X.1 * A.1) i j) 0 := fun i j => by
    have h_exp : ∀ a b : Fin N,
        HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • A.1)) a b) (A.1 a b) 0 :=
      sun_matrix_exp_entry_hasDerivAt_local A.1
    have h_star : ∀ a b : Fin N,
        HasDerivAt (fun t : ℝ => (star (NormedSpace.exp (t • A.1))) a b) ((-A.1) a b) 0 :=
      fun a b => by
        have h_eq : (fun t : ℝ => (star (NormedSpace.exp (t • A.1))) a b) =
            (fun t : ℝ => (NormedSpace.exp (t • (-A.1))) a b) := by
          ext t
          have h_ct : (NormedSpace.exp (t • A.1))ᴴ = NormedSpace.exp (t • A.1)ᴴ :=
            (Matrix.exp_conjTranspose (t • A.1)).symm
          have hA_ct : A.1ᴴ = -A.1 := A.2.1
          change (NormedSpace.exp (t • A.1))ᴴ a b = (NormedSpace.exp (t • (-A.1))) a b
          rw [h_ct, Matrix.conjTranspose_smul, star_trivial, hA_ct, smul_neg]
        rw [h_eq]
        exact sun_matrix_exp_entry_hasDerivAt_local (-A.1) a b
    simp only [sunAdjointLin, LinearMap.coe_mk, AddHom.coe_mk, sunAdjoint, sunExp,
      SetLike.val_smul, Matrix.mul_apply, Matrix.sub_apply]
    have h_sum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun k _ =>
      ((HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun l _ =>
        (h_exp i l).mul_const (X.1 l k)).mul (h_star k j))
    refine h_sum.congr_deriv ?_
    simp only [zero_smul, NormedSpace.exp_zero, star_one, Matrix.neg_apply, Finset.sum_add_distrib]
    have h_t1 : ∑ x : Fin N, (∑ x_1 : Fin N, A.1 i x_1 * X.1 x_1 x) *
        (1 : Matrix (Fin N) (Fin N) ℂ) x j = ∑ l : Fin N, A.1 i l * X.1 l j := by
      rw [Finset.sum_eq_single j (fun k _ hkj => by simp [hkj])
        (fun h => absurd (Finset.mem_univ j) h)]
      simp
    have h_t2 : ∑ x : Fin N, (∑ x_1 : Fin N, (1 : Matrix (Fin N) (Fin N) ℂ) i x_1 * X.1 x_1 x) *
        (-A.1 x j) = -(∑ k : Fin N, X.1 i k * A.1 k j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single i (fun l _ hli => by simp [hli.symm])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp
    rw [h_t1, h_t2, ← sub_eq_add_neg]
  have h_tr : HasDerivAt
      (fun t : ℝ => Matrix.trace ((sunAdjointLin N (sunExp N (t • A)) X).1 * Y.1))
      (Matrix.trace ((⁅A, X⁆ : LieSU N).1 * Y.1)) 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ?_
    refine HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ?_
    exact (h_entry i j).mul_const (Y.1 j i)
  have h_re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h_tr
  have h_mul := h_re.const_mul (-2 : ℝ)
  exact h_mul

/-! ============================================================================
    SECTION 6: `sunLieBasisData N` & `sunCurvaturePolynomialAlgebra N`
    ============================================================================ -/

/-- Unconditional, sorry-free `LieBasisData (SUN N) (N ^ 2 - 1)` for every `N ≥ 2`. -/
def sunLieBasisData (N : ℕ) [Fact (2 ≤ N)] : LieBasisData (SUN N) (N ^ 2 - 1) where
  hd := by
    have hN : 2 ≤ N := Fact.out
    have h4 : 4 ≤ N ^ 2 := by nlinarith
    omega
  Lie := LieSU N
  B := sunBasis N
  adjoint_action := sunAdjointLin N
  adjoint_action_one := sunAdjointLin_one N
  adjoint_action_mul := sunAdjoint_mul N
  adjoint_action_bracket := sunAdjoint_bracket N
  lie_inner := sunInner N
  lie_inner_symm := sunInner_symm N
  lie_inner_pos := sunInner_pos N
  lie_inner_ad_inv := sunInner_ad_inv N
  orthonormal := sunBasis_orthonormal N
  expand := sun_expand N
  su2_triple := sun_su2_triple N
  casimir_adjoint := N
  casimir_adjoint_pos := Fact.out
  killing_casimir_identity := sun_killing_casimir_identity N
  exp := sunExp N
  exp_zero := sunExp_zero N
  exp_add_of_commute := sunExp_add_of_commute N
  exp_continuous := sunExp_continuous N
  exp_local_homeomorph := sunExp_local_homeomorph N
  exp_one_param_bijection := sun_exp_one_param_bijection N
  exp_adjoint_conj := sunExp_adjoint_conj N
  hasDerivAt_adjoint_exp := sun_hasDerivAt_adjoint_exp N
  hasDerivAt_coord := sun_hasDerivAt_coord N
  lie_inner_ad_skew := sunInner_ad_skew N

/-- Unconditional, sorry-free inhabitant of the full PR 7636 `CurvaturePolynomialAlgebra (SUN N)`
    for every `N ≥ 2`, constructed automatically via `buildCurvaturePolynomialAlgebra`. -/
def sunCurvaturePolynomialAlgebra (N : ℕ) [Fact (2 ≤ N)] :
    CurvaturePolynomialAlgebra (SUN N) :=
  buildCurvaturePolynomialAlgebra (sunLieBasisData N)

@[simp]
theorem sunCurvaturePolynomialAlgebra_casimir_adjoint (N : ℕ) [Fact (2 ≤ N)] :
    (sunCurvaturePolynomialAlgebra N).casimir_adjoint = N := rfl

@[simp]
theorem sunCurvaturePolynomialAlgebra_dim_gauge (N : ℕ) [Fact (2 ≤ N)] :
    (sunCurvaturePolynomialAlgebra N).dim_gauge = N ^ 2 - 1 :=
  sun_lieSU_finrank_eq N

end YangMills.SUNCurvature
