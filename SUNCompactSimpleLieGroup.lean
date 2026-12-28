/-
Copyright 2026 Elias Oulad Brahim and ToposLang / PLQ Authors.
Licensed under the Apache License, Version 2.0.

SUNCompactSimpleLieGroup.lean
Unconditional, sorry-free proof of `CompactSimpleLieGroup (SUN N)` for ALL `N ≥ 2`.

Implements Track 2 Part A:
  1. Plane embeddings `su2Embed p q hpq : SU2 →* SUN N` and co-dimension-1 embeddings
     `embedDrop p : SUN n →* SUN (n + 1)` with exact block-matrix and determinant proofs.
  2. Generation of `SUN N` by embedded `SU(2)` subgroups via Givens/Householder column clearing,
     yielding `sun_is_connected N : IsConnected (Set.univ : Set (SUN N))` for all `N`.
  3. Exact characterization of the center `Z(SUN N) = { ζ • 1 | ζ^N = 1 }` and
     `sun_finite_center N : Finite (Subgroup.center (SUN N))` for all `N ≥ 2`.
  4. Inductive simplicity modulo the discrete center: `sun_normal_subgroups_central N` for all `N ≥ 2`,
     using root-plane propagation + rank-1 unitary rotation into `embedDrop p (SUN (N - 1))`.
  5. General-`N` Lie algebra `LieSU N` with exponential map, local analytic diffeomorphism
     `sunExp_analytic_local_homeomorph N`, real-analytic Lie group manifold
     `sun_admits_lie_group N : AdmitsLieGroupStructure (SUN N)`, and `has_lie_algebra`.
  6. Global `instance sun_compactSimpleLieGroup (N : ℕ) [Fact (2 ≤ N)] : CompactSimpleLieGroup (SUN N)`
     and theorem `sun_compactSimpleLieGroup_holds` discharging `SunCompactSimpleLieGroupStatement N`.
-/

import Mathlib
import MillenniumYangMills
import CompactLieGroupsSimplicity

noncomputable section

open scoped Matrix ComplexConjugate BigOperators Classical Manifold ContDiff
open YangMills

namespace YangMills.SUNGroup

open YangMills.LieGroups

/-! ============================================================================
    SECTION 1: `SU(2)` PARAMETERIZATION, PATH-CONNECTEDNESS, AND `SU(2)` PLANES
    ============================================================================ -/

/-- Explicit unitary $2 \times 2$ matrix with first column $(\alpha, \beta)^T$. -/
def su2Pair (α β : ℂ) (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) : SU2 where
  val := Matrix.of ![![α, -star β], ![β, star α]]
  property := by
    have h_norm_sq : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.sq_norm, Complex.normSq_apply, RCLike.star_def]
      apply Complex.ext <;> simp
      ring
    have h_sum_c : star α * α + star β * β = 1 := by
      rw [h_norm_sq α, h_norm_sq β, ← Complex.ofReal_add, h, Complex.ofReal_one]
    refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
      · exact h_sum_c
      · ring
      · ring
      · simp [RCLike.star_def] at h_sum_c ⊢; linear_combination h_sum_c
    · rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : α * star α - (-star β) * β = star α * α + star β * β := by ring
      rw [this, h_sum_c]

theorem su2_mem_pair (h : SU2) :
    ∃ (α β : ℂ) (hab : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1), h = su2Pair α β hab := by
  have hU : star h.1 * h.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp h.2).1
  have h_det : Matrix.det h.1 = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp h.2).2
  have h_inv_eq : star h.1 = h.1⁻¹ := (Matrix.inv_eq_left_inv hU).symm
  have h_adj : h.1⁻¹ = Matrix.adjugate h.1 := by
    simp [Matrix.inv_def, h_det]
  have h_eq_adj : star h.1 = Matrix.adjugate h.1 := h_inv_eq.trans h_adj
  have h01 : -(h.1 0 1) = star (h.1 1 0) := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h_eq_adj
    simp [Matrix.adjugate_fin_two] at this
    exact this.symm
  have h11 : h.1 1 1 = star (h.1 0 0) := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h_eq_adj
    simp [Matrix.adjugate_fin_two] at this
    exact this.symm
  have h00_norm : ‖h.1 0 0‖ ^ 2 + ‖h.1 1 0‖ ^ 2 = 1 := by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hU
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    exact h00
  refine ⟨h.1 0 0, h.1 1 0, h00_norm, ?_⟩
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Pair, Matrix.of_apply]
  · simp [RCLike.star_def] at h01 ⊢
    linear_combination -h01
  · exact h11

theorem su2_joined_one (h : SU2) : Joined (1 : SU2) h := by
  have h_pair : ∀ (α β : ℂ) (hab : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1), α ≠ -1 →
      Joined (1 : SU2) (su2Pair α β hab) := by
    intro α β hab hα
    let a : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) + (t : ℂ) * α
    let b : ℝ → ℂ := fun t => (t : ℂ) * β
    let r : ℝ → ℝ := fun t => Real.sqrt (‖a t‖ ^ 2 + ‖b t‖ ^ 2)
    have hr_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < r t := by
      intro t ht
      apply Real.sqrt_pos.mpr
      by_contra hle
      push Not at hle
      have ha0 : a t = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖a t‖, sq_nonneg ‖b t‖])
      have hb0 : b t = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖a t‖, sq_nonneg ‖b t‖])
      have ht0 : t ≠ 0 := by intro h0; simp [a, h0] at ha0
      have hβ0 : β = 0 := (mul_eq_zero.mp hb0).resolve_left (Complex.ofReal_ne_zero.mpr ht0)
      have hα_norm : ‖α‖ = 1 := by
        have h1 : ‖α‖ ^ 2 = 1 := by simpa [hβ0] using hab
        nlinarith [norm_nonneg α]
      have hα_eq : α = -(((1 - t) / t : ℝ) : ℂ) := by
        have h1 : (t : ℂ) * α = -((1 - t : ℝ) : ℂ) := eq_neg_of_add_eq_zero_right ha0
        rw [mul_comm, ← eq_div_iff (Complex.ofReal_ne_zero.mpr ht0)] at h1
        rw [h1]; push_cast; field_simp [ht0]
      have h_norm_eq : ‖-(((1 - t) / t : ℝ) : ℂ)‖ = (1 - t) / t := by
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (by linarith [ht.2]) ht.1)]
      rw [hα_eq, h_norm_eq] at hα_norm
      have ht_half : t = 1 / 2 := by
        have : 1 - t = t := (div_eq_one_iff_eq ht0).mp hα_norm
        linarith
      rw [ht_half] at hα_eq
      norm_num at hα_eq
      exact hα hα_eq
    have hr_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, r t ≠ 0 := fun t ht => (hr_pos t ht).ne'
    have h_norm_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖a t / (r t : ℂ)‖ ^ 2 + ‖b t / (r t : ℂ)‖ ^ 2 = 1 := by
      intro t ht
      have hpos : 0 < ‖a t‖ ^ 2 + ‖b t‖ ^ 2 := Real.sqrt_pos.mp (hr_pos t ht)
      rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr_pos t ht),
        div_pow, div_pow, ← add_div, Real.sq_sqrt hpos.le, div_self hpos.ne']
    let γ : Path (1 : SU2) (su2Pair α β hab) :=
      { toFun := fun t => su2Pair (a t.1 / (r t.1 : ℂ)) (b t.1 / (r t.1 : ℂ)) (h_norm_unit t.1 t.2)
        continuous_toFun := by
          have ha_cont : Continuous a := by fun_prop
          have hb_cont : Continuous b := by fun_prop
          have hr_cont : Continuous r := by fun_prop
          have ha_div : Continuous (fun t : unitInterval => a t.1 / (r t.1 : ℂ)) :=
            (ha_cont.comp continuous_subtype_val).div
              (Complex.continuous_ofReal.comp (hr_cont.comp continuous_subtype_val))
              (fun t => Complex.ofReal_ne_zero.mpr (hr_ne t.1 t.2))
          have hb_div : Continuous (fun t : unitInterval => b t.1 / (r t.1 : ℂ)) :=
            (hb_cont.comp continuous_subtype_val).div
              (Complex.continuous_ofReal.comp (hr_cont.comp continuous_subtype_val))
              (fun t => Complex.ofReal_ne_zero.mpr (hr_ne t.1 t.2))
          refine Continuous.subtype_mk ?_ _
          refine continuous_pi fun i => continuous_pi fun j => ?_
          fin_cases i <;> fin_cases j
          · exact ha_div
          · exact continuous_neg.comp (continuous_star.comp hb_div)
          · exact hb_div
          · exact continuous_star.comp ha_div
        source' := by
          apply Subtype.ext; ext i j
          fin_cases i <;> fin_cases j <;> simp [su2Pair, a, b, r, Matrix.of_apply]
        target' := by
          apply Subtype.ext; ext i j
          have hr1 : r 1 = 1 := by simp [r, a, b, hab]
          fin_cases i <;> fin_cases j <;> simp [su2Pair, a, b, hr1, Matrix.of_apply] }
    exact ⟨γ⟩
  rcases su2_mem_pair h with ⟨α, β, hab, rfl⟩
  by_cases hα : α = -1
  · subst hα
    have hβ : β = 0 := by
      have h1 : ‖(-1 : ℂ)‖ = 1 := by simp
      have : ‖β‖ ^ 2 = 0 := by rw [h1] at hab; linarith
      exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖β‖])
    subst hβ
    let j01 : SU2 := su2Pair 0 1 (by simp)
    let neg1 : SU2 := su2Pair (-1) 0 hab
    have h1 : Joined (1 : SU2) j01 := h_pair 0 1 (by simp) (by norm_num)
    have h2 : Joined neg1 j01 := by
      have hj := h_pair 0 (-1) (by simp) (by norm_num)
      have h_mul : neg1 * su2Pair 0 (-1) (by simp) = j01 := by
        apply Subtype.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [neg1, j01, su2Pair]
      have h_mul2 := hj.map (continuous_const_mul neg1)
      simpa [h_mul] using h_mul2
    exact h1.trans h2.symm
  · exact h_pair α β hab hα

/-- Matrix embedding of a $2 \times 2$ matrix into indices `(p, q)` of `Matrix (Fin N) (Fin N) ℂ`,
    acting as the identity on all other coordinates. -/
def su2BlockMat {N : ℕ} (p q : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j =>
    if i = p then (if j = p then A 0 0 else if j = q then A 0 1 else 0)
    else if i = q then (if j = p then A 1 0 else if j = q then A 1 1 else 0)
    else if i = j then 1 else 0

@[simp]
theorem su2BlockMat_apply {N : ℕ} (p q : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin N) :
    su2BlockMat p q A i j =
      if i = p then (if j = p then A 0 0 else if j = q then A 0 1 else 0)
      else if i = q then (if j = p then A 1 0 else if j = q then A 1 1 else 0)
      else if i = j then 1 else 0 := rfl

theorem su2BlockMat_one {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    su2BlockMat p q 1 = 1 := by
  ext i j
  by_cases hip : i = p <;> by_cases hiq : i = q
  · exact absurd (hip.symm.trans hiq) hpq
  · by_cases hjp : j = p <;> by_cases hjq : j = q <;>
      simp [su2BlockMat_apply, hip, hjp, hjq, hpq, hpq.symm, Matrix.one_apply]
    exact fun h => hjp h.symm
  · by_cases hjp : j = p <;> by_cases hjq : j = q <;>
      simp [su2BlockMat_apply, hiq, hjp, hjq, hpq.symm, Matrix.one_apply]
    exact fun h => hjq h.symm
  · by_cases hij : i = j
    · subst hij; simp [su2BlockMat_apply, hip, hiq]
    · simp [su2BlockMat_apply, hip, hiq, hij]

theorem su2BlockMat_star {N : ℕ} {p q : Fin N} (hpq : p ≠ q)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    star (su2BlockMat p q A) = su2BlockMat p q (star A) := by
  ext i j
  change star (su2BlockMat p q A j i) = su2BlockMat p q (star A) i j
  by_cases hip : i = p <;> by_cases hiq : i = q
  · exact absurd (hip.symm.trans hiq) hpq
  · by_cases hjp : j = p <;> by_cases hjq : j = q
    · exact absurd (hjp.symm.trans hjq) hpq
    · simp [su2BlockMat_apply, Matrix.star_apply, hip, hjp]
    · simp [su2BlockMat_apply, Matrix.star_apply, hip, hjq, hpq.symm]
    · simp [su2BlockMat_apply, hip, hjp, hjq]
  · by_cases hjp : j = p <;> by_cases hjq : j = q
    · exact absurd (hjp.symm.trans hjq) hpq
    · simp [su2BlockMat_apply, Matrix.star_apply, hiq, hjp, hpq.symm]
    · simp [su2BlockMat_apply, Matrix.star_apply, hiq, hjq, hpq.symm]
    · simp [su2BlockMat_apply, hiq, hjp, hjq]
  · by_cases hjp : j = p <;> by_cases hjq : j = q
    · exact absurd (hjp.symm.trans hjq) hpq
    · simp [su2BlockMat_apply, hip, hiq, hjp]
    · simp [su2BlockMat_apply, hip, hiq, hjq]
    · by_cases hij : i = j
      · subst hij; simp [su2BlockMat_apply, hip, hiq]
      · simp [su2BlockMat_apply, hip, hiq, hjp, hjq, hij, Ne.symm hij]

private theorem sum_eq_add_of_support {N : ℕ} {p q : Fin N} (hpq : p ≠ q)
    (f : Fin N → ℂ) (hf : ∀ k : Fin N, k ≠ p → k ≠ q → f k = 0) :
    ∑ k : Fin N, f k = f p + f q := by
  have h_erase : ∑ k ∈ (Finset.univ : Finset (Fin N)).erase p, f k = f q := by
    rw [Finset.sum_eq_single q]
    · intro k hk hkq
      exact hf k (Finset.ne_of_mem_erase hk) hkq
    · intro hq
      exact absurd (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩) hq
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ p), h_erase]

theorem su2BlockMat_mul {N : ℕ} {p q : Fin N} (hpq : p ≠ q)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    su2BlockMat p q A * su2BlockMat p q B = su2BlockMat p q (A * B) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hip : i = p
  · rw [sum_eq_add_of_support hpq _ (fun k hkp hkq => by
      simp [su2BlockMat_apply, hip, hkp, hkq])]
    by_cases hjp : j = p
    · simp [su2BlockMat_apply, hip, hjp, hpq.symm, Matrix.mul_apply, Fin.sum_univ_two]
    · by_cases hjq : j = q
      · simp [su2BlockMat_apply, hip, hjq, hpq.symm, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [su2BlockMat_apply, hip, hjp, hjq, hpq.symm]
  · by_cases hiq : i = q
    · rw [sum_eq_add_of_support hpq _ (fun k hkp hkq => by
        simp [su2BlockMat_apply, hiq, hpq.symm, hkp, hkq])]
      by_cases hjp : j = p
      · simp [su2BlockMat_apply, hiq, hjp, hpq.symm, Matrix.mul_apply, Fin.sum_univ_two]
      · by_cases hjq : j = q
        · simp [su2BlockMat_apply, hiq, hjq, hpq.symm, Matrix.mul_apply, Fin.sum_univ_two]
        · simp [su2BlockMat_apply, hiq, hjp, hjq, hpq.symm]
    · rw [Finset.sum_eq_single i]
      · by_cases hjp : j = p
        · simp [su2BlockMat_apply, hip, hiq, hjp]
        · by_cases hjq : j = q
          · simp [su2BlockMat_apply, hip, hiq, hjq]
          · by_cases hij : i = j <;> simp [su2BlockMat_apply, hip, hiq, hjp, hjq, hij]
      · intro k _ hki
        simp [su2BlockMat_apply, hip, hiq, hki.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi

theorem su2BlockMat_det {N : ℕ} {p q : Fin N} (hpq : p ≠ q)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.det (su2BlockMat p q A) = Matrix.det A := by
  rw [Matrix.det_apply]
  have h_zero : ∀ σ : Equiv.Perm (Fin N), σ ≠ 1 → σ ≠ Equiv.swap p q →
      (Equiv.Perm.sign σ : ℤˣ) • ∏ i : Fin N, su2BlockMat p q A (σ i) i = 0 := by
    intro σ hσ1 hσs
    suffices hprod : ∏ i : Fin N, su2BlockMat p q A (σ i) i = 0 by rw [hprod, smul_zero]
    by_contra hne
    have hent : ∀ i : Fin N, su2BlockMat p q A (σ i) i ≠ 0 :=
      fun i h0 => hne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hfix : ∀ i : Fin N, i ≠ p → i ≠ q → σ i = i := by
      intro i hip hiq
      have h0 := hent i
      by_cases hsp : σ i = p
      · exfalso; rw [su2BlockMat_apply, ite_eq_left hsp, ite_eq_right hip, ite_eq_right hiq] at h0; exact h0 rfl
      · by_cases hsq : σ i = q
        · exfalso; rw [su2BlockMat_apply, ite_eq_right hsp, ite_eq_left hsq, ite_eq_right hip, ite_eq_right hiq] at h0
          exact h0 rfl
        · rw [su2BlockMat_apply, ite_eq_right hsp, ite_eq_right hsq] at h0
          by_contra hne_i
          exact h0 (ite_eq_right hne_i)
    have hσp_mem : σ p = p ∨ σ p = q := by
      by_contra hnot
      push Not at hnot
      have hsp := hfix (σ p) hnot.1 hnot.2
      exact hnot.1 (σ.injective hsp)
    rcases hσp_mem with hpp | hpq_s
    · have hσq : σ q = q := by
        by_contra hqq
        have hqp : σ q ≠ p := fun h => hpq (σ.injective (h.trans hpp.symm)).symm
        exact absurd (σ.injective (hfix (σ q) hqp hqq)) hqq
      apply hσ1
      ext i : 1
      by_cases hip : i = p
      · simp [hip, hpp]
      · by_cases hiq : i = q
        · simp [hiq, hσq]
        · exact hfix i hip hiq
    · have hσq : σ q = p := by
        by_contra hqp
        have hqq : σ q ≠ q := fun h => hpq (σ.injective (hpq_s.trans h.symm))
        exact absurd (σ.injective (hfix (σ q) hqp hqq)) hqq
      apply hσs
      ext i : 1
      by_cases hip : i = p
      · simp [hip, hpq_s]
      · by_cases hiq : i = q
        · simp [hiq, hσq, Equiv.swap_apply_right]
        · simp [Equiv.swap_apply_of_ne_of_ne hip hiq, hfix i hip hiq]
  have h1s : (1 : Equiv.Perm (Fin N)) ≠ Equiv.swap p q :=
    fun h => hpq (by simpa using congrArg (fun σ : Equiv.Perm (Fin N) => σ p) h)
  have h_sum_two :
      (∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤˣ) • ∏ i : Fin N, su2BlockMat p q A (σ i) i) =
      ((Equiv.Perm.sign (1 : Equiv.Perm (Fin N)) : ℤˣ) •
        ∏ i : Fin N, su2BlockMat p q A ((1 : Equiv.Perm (Fin N)) i) i) +
      ((Equiv.Perm.sign (Equiv.swap p q) : ℤˣ) •
        ∏ i : Fin N, su2BlockMat p q A (Equiv.swap p q i) i) := by
    have h_erase :
        ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))).erase 1,
          (Equiv.Perm.sign σ : ℤˣ) • ∏ i : Fin N, su2BlockMat p q A (σ i) i =
        (Equiv.Perm.sign (Equiv.swap p q) : ℤˣ) •
          ∏ i : Fin N, su2BlockMat p q A (Equiv.swap p q i) i := by
      rw [Finset.sum_eq_single (Equiv.swap p q)]
      · intro σ hσ hσs
        exact h_zero σ (Finset.ne_of_mem_erase hσ) hσs
      · intro hmem
        exact absurd (Finset.mem_erase.mpr ⟨h1s.symm, Finset.mem_univ _⟩) hmem
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm (Fin N))), h_erase]
  have h_prod_id : ∏ i : Fin N, su2BlockMat p q A i i = A 0 0 * A 1 1 := by
    have h_rest : ∏ i ∈ ((Finset.univ : Finset (Fin N)).erase p).erase q, su2BlockMat p q A i i = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hiq : i ≠ q := Finset.ne_of_mem_erase hi
      have hip : i ≠ p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      simp [su2BlockMat, hip, hiq]
    have hq_mem : q ∈ (Finset.univ : Finset (Fin N)).erase p :=
      Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
      ← Finset.mul_prod_erase ((Finset.univ : Finset (Fin N)).erase p) _ hq_mem,
      h_rest, mul_one]
    simp [su2BlockMat, hpq.symm]
  have h_prod_swap : ∏ i : Fin N, su2BlockMat p q A (Equiv.swap p q i) i = A 1 0 * A 0 1 := by
    have h_rest : ∏ i ∈ ((Finset.univ : Finset (Fin N)).erase p).erase q,
        su2BlockMat p q A (Equiv.swap p q i) i = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hiq : i ≠ q := Finset.ne_of_mem_erase hi
      have hip : i ≠ p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      simp [Equiv.swap_apply_of_ne_of_ne hip hiq, su2BlockMat, hip, hiq]
    have hq_mem : q ∈ (Finset.univ : Finset (Fin N)).erase p :=
      Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
      ← Finset.mul_prod_erase ((Finset.univ : Finset (Fin N)).erase p) _ hq_mem,
      h_rest, mul_one]
    simp [su2BlockMat, hpq.symm]
  rw [h_sum_two]
  simp only [Equiv.Perm.coe_one, id_eq, map_one, one_smul, Equiv.Perm.sign_swap hpq,
    Units.neg_smul, h_prod_id, h_prod_swap, Matrix.det_fin_two]
  ring

/-- Canonical `SU(2)` subgroup embedding into the `(p, q)` coordinate plane of `SUN N`. -/
def su2Embed {N : ℕ} (p q : Fin N) (hpq : p ≠ q) : SU2 →* SUN N where
  toFun a :=
    { val := su2BlockMat p q a.1
      property := by
        rcases Matrix.mem_specialUnitaryGroup_iff.mp a.2 with ⟨hU, hdet⟩
        refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
        · rw [su2BlockMat_star hpq, su2BlockMat_mul hpq, Matrix.mem_unitaryGroup_iff'.mp hU,
            su2BlockMat_one hpq]
        · rw [su2BlockMat_det hpq, hdet] }
  map_one' := Subtype.ext (su2BlockMat_one hpq)
  map_mul' a b := Subtype.ext (su2BlockMat_mul hpq a.1 b.1).symm

theorem su2Embed_continuous {N : ℕ} (p q : Fin N) (hpq : p ≠ q) :
    Continuous (su2Embed p q hpq) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  dsimp [su2Embed, su2BlockMat]
  split_ifs <;>
    first
    | exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
    | exact continuous_const

theorem su2Embed_injective {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    Function.Injective (su2Embed p q hpq) := by
  intro a b hab
  apply Subtype.ext; ext r c
  have h00 := congrArg (fun M : SUN N => M.1 p p) hab
  have h01 := congrArg (fun M : SUN N => M.1 p q) hab
  have h10 := congrArg (fun M : SUN N => M.1 q p) hab
  have h11 := congrArg (fun M : SUN N => M.1 q q) hab
  fin_cases r <;> fin_cases c
  · simpa [su2Embed, su2BlockMat] using h00
  · simpa [su2Embed, su2BlockMat, hpq, hpq.symm] using h01
  · simpa [su2Embed, su2BlockMat, hpq, hpq.symm] using h10
  · simpa [su2Embed, su2BlockMat, hpq, hpq.symm] using h11

theorem su2Embed_mul_left_col {N : ℕ} {p q : Fin N} (hpq : p ≠ q)
    (a : SU2) (g : SUN N) (i c : Fin N) :
    (su2Embed p q hpq a * g).1 i c =
      if i = p then a.1 0 0 * g.1 p c + a.1 0 1 * g.1 q c
      else if i = q then a.1 1 0 * g.1 p c + a.1 1 1 * g.1 q c
      else g.1 i c := by
  change (su2BlockMat p q a.1 * g.1) i c = _
  rw [Matrix.mul_apply]
  by_cases hip : i = p
  · rw [sum_eq_add_of_support hpq _ (fun k hkp hkq => by
      simp [su2BlockMat_apply, hip, hkp, hkq])]
    simp [su2BlockMat_apply, hip, hpq.symm]
  · by_cases hiq : i = q
    · rw [sum_eq_add_of_support hpq _ (fun k hkp hkq => by
        simp [su2BlockMat_apply, hiq, hpq.symm, hkp, hkq])]
      simp [su2BlockMat_apply, hiq, hpq.symm]
    · rw [Finset.sum_eq_single i]
      · simp [su2BlockMat_apply, hip, hiq]
      · intro k _ hki
        simp [su2BlockMat_apply, hip, hiq, hki.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi

theorem su2Embed_mul_right_row {N : ℕ} {p q : Fin N} (hpq : p ≠ q)
    (g : SUN N) (a : SU2) (r j : Fin N) :
    (g * su2Embed p q hpq a).1 r j =
      if j = p then g.1 r p * a.1 0 0 + g.1 r q * a.1 1 0
      else if j = q then g.1 r p * a.1 0 1 + g.1 r q * a.1 1 1
      else g.1 r j := by
  change (g.1 * su2BlockMat p q a.1) r j = _
  rw [Matrix.mul_apply]
  by_cases hjp : j = p
  · rw [sum_eq_add_of_support hpq _ (fun k hkp hkq => by
      simp [su2BlockMat_apply, hjp, hkp, hkq])]
    simp [su2BlockMat_apply, hjp, hpq.symm]
  · by_cases hjq : j = q
    · rw [sum_eq_add_of_support hpq _ (fun k hkp hkq => by
        simp [su2BlockMat_apply, hjq, hkp, hkq])]
      simp [su2BlockMat_apply, hjq, hpq.symm]
    · rw [Finset.sum_eq_single j]
      · simp [su2BlockMat_apply, hjp, hjq]
      · intro k _ hkj
        simp [su2BlockMat_apply, hjp, hjq, hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj

/-! ============================================================================
    SECTION 2: CO-DIMENSION-1 BLOCK EMBEDDINGS `SUN n →* SUN (n + 1)`
    ============================================================================ -/

/-- Equivalence between `Unit ⊕ Fin n` and `Fin (n + 1)` placing `()` at index `p` and
    inserting `Fin n` via `p.succAbove`. -/
def dropSumEquiv {n : ℕ} (p : Fin (n + 1)) : Unit ⊕ Fin n ≃ Fin (n + 1) :=
  Equiv.ofBijective (Sum.elim (fun _ => p) p.succAbove)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro (_ | i) (_ | j) h
      · rfl
      · exact absurd h.symm (Fin.succAbove_ne p j)
      · exact absurd h (Fin.succAbove_ne p i)
      · exact congrArg Sum.inr (p.succAbove_right_injective h), by simp [Nat.add_comm]⟩)

@[simp]
theorem dropSumEquiv_inl {n : ℕ} (p : Fin (n + 1)) :
    dropSumEquiv p (Sum.inl ()) = p := rfl

@[simp]
theorem dropSumEquiv_inr {n : ℕ} (p : Fin (n + 1)) (j : Fin n) :
    dropSumEquiv p (Sum.inr j) = p.succAbove j := rfl

/-- Embeds `A : Matrix (Fin n) (Fin n) ℂ` into `Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ` with `1` at
    diagonal position `(p, p)` and `A` on the minor `(Fin (n + 1)) \ {p}`. -/
def dropBlockMat {n : ℕ} (p : Fin (n + 1)) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.reindex (dropSumEquiv p) (dropSumEquiv p) (Matrix.fromBlocks 1 0 0 A)

theorem dropBlockMat_one {n : ℕ} (p : Fin (n + 1)) :
    dropBlockMat p 1 = 1 := by
  ext i j
  simp only [dropBlockMat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  have hij_iff : i = j ↔ (dropSumEquiv p).symm i = (dropSumEquiv p).symm j :=
    (dropSumEquiv p).symm.injective.eq_iff.symm
  rcases hi : (dropSumEquiv p).symm i with _ | i' <;>
    rcases hj : (dropSumEquiv p).symm j with _ | j' <;>
    simp [Matrix.fromBlocks, hij_iff, hi, hj, Matrix.one_apply]

theorem dropBlockMat_mul {n : ℕ} (p : Fin (n + 1)) (A B : Matrix (Fin n) (Fin n) ℂ) :
    dropBlockMat p A * dropBlockMat p B = dropBlockMat p (A * B) := by
  ext i j
  rw [Matrix.mul_apply, ← (dropSumEquiv p).sum_comp]
  simp only [dropBlockMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_unique]
  rcases hi : (dropSumEquiv p).symm i with _ | i' <;>
    rcases hj : (dropSumEquiv p).symm j with _ | j' <;>
    simp [Matrix.fromBlocks, Matrix.mul_apply]

theorem dropBlockMat_star {n : ℕ} (p : Fin (n + 1)) (A : Matrix (Fin n) (Fin n) ℂ) :
    star (dropBlockMat p A) = dropBlockMat p (star A) := by
  ext i j
  change star (dropBlockMat p A j i) = dropBlockMat p (star A) i j
  simp only [dropBlockMat, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases hi : (dropSumEquiv p).symm i with _ | i' <;>
    rcases hj : (dropSumEquiv p).symm j with _ | j' <;>
    simp [Matrix.fromBlocks, Matrix.star_apply]

theorem dropBlockMat_det {n : ℕ} (p : Fin (n + 1)) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.det (dropBlockMat p A) = Matrix.det A := by
  unfold dropBlockMat
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

/-- Co-dimension-1 subgroup embedding `SUN n →* SUN (n + 1)` fixing coordinate `p`. -/
def embedDrop {n : ℕ} (p : Fin (n + 1)) : SUN n →* SUN (n + 1) where
  toFun h :=
    { val := dropBlockMat p h.1
      property := by
        rcases Matrix.mem_specialUnitaryGroup_iff.mp h.2 with ⟨hU, hdet⟩
        refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
        · rw [dropBlockMat_star, dropBlockMat_mul, Matrix.mem_unitaryGroup_iff'.mp hU,
            dropBlockMat_one]
        · rw [dropBlockMat_det, hdet] }
  map_one' := Subtype.ext (dropBlockMat_one p)
  map_mul' a b := Subtype.ext (dropBlockMat_mul p a.1 b.1).symm

theorem embedDrop_continuous {n : ℕ} (p : Fin (n + 1)) :
    Continuous (embedDrop p) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [dropBlockMat, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases h1 : (dropSumEquiv p).symm i with _ | i' <;>
    rcases h2 : (dropSumEquiv p).symm j with _ | j'
  · simp [Matrix.fromBlocks]; exact continuous_const
  · simp [Matrix.fromBlocks]; exact continuous_const
  · simp [Matrix.fromBlocks]; exact continuous_const
  · simp [Matrix.fromBlocks]
    exact (continuous_apply j').comp ((continuous_apply i').comp continuous_subtype_val)

theorem embedDrop_apply_succAbove {n : ℕ} (p : Fin (n + 1)) (h : SUN n) (i j : Fin n) :
    (embedDrop p h).1 (p.succAbove i) (p.succAbove j) = h.1 i j := by
  change (Matrix.reindex (dropSumEquiv p) (dropSumEquiv p) (Matrix.fromBlocks 1 0 0 h.1))
    (dropSumEquiv p (Sum.inr i)) (dropSumEquiv p (Sum.inr j)) = h.1 i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]

theorem embedDrop_apply_pp {n : ℕ} (p : Fin (n + 1)) (h : SUN n) :
    (embedDrop p h).1 p p = 1 := by
  change (Matrix.reindex (dropSumEquiv p) (dropSumEquiv p) (Matrix.fromBlocks 1 0 0 h.1))
    (dropSumEquiv p (Sum.inl ())) (dropSumEquiv p (Sum.inl ())) = 1
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.fromBlocks_apply₁₁]
  simp

theorem embedDrop_su2Embed {n : ℕ} (p : Fin (n + 1)) (i j : Fin n) (hij : i ≠ j) (a : SU2) :
    embedDrop p (su2Embed i j hij a) =
      su2Embed (p.succAbove i) (p.succAbove j) (p.succAbove_right_injective.ne hij) a := by
  apply Subtype.ext; ext r c
  change (Matrix.reindex (dropSumEquiv p) (dropSumEquiv p)
    (Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 (su2BlockMat i j a.1))) r c =
    su2BlockMat (p.succAbove i) (p.succAbove j) a.1 r c
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases hr : (dropSumEquiv p).symm r with _ | r' <;>
    rcases hc : (dropSumEquiv p).symm c with _ | c'
  · have hrp : r = p := (dropSumEquiv p).symm_apply_eq.mp hr
    have hcp : c = p := (dropSumEquiv p).symm_apply_eq.mp hc
    rw [hrp, hcp]
    simp [Matrix.fromBlocks, su2BlockMat_apply, (Fin.succAbove_ne p i).symm,
      (Fin.succAbove_ne p j).symm]
  · have hrp : r = p := (dropSumEquiv p).symm_apply_eq.mp hr
    have hcs : c = p.succAbove c' := (dropSumEquiv p).symm_apply_eq.mp hc
    rw [hrp, hcs]
    simp [Matrix.fromBlocks, su2BlockMat_apply, (Fin.succAbove_ne p i).symm,
      (Fin.succAbove_ne p j).symm, (Fin.succAbove_ne p c').symm]
  · have hrs : r = p.succAbove r' := (dropSumEquiv p).symm_apply_eq.mp hr
    have hcp : c = p := (dropSumEquiv p).symm_apply_eq.mp hc
    rw [hrs, hcp]
    simp [Matrix.fromBlocks, su2BlockMat_apply, Fin.succAbove_ne p r']
  · have hrs : r = p.succAbove r' := (dropSumEquiv p).symm_apply_eq.mp hr
    have hcs : c = p.succAbove c' := (dropSumEquiv p).symm_apply_eq.mp hc
    rw [hrs, hcs]
    simp only [Matrix.fromBlocks_apply₂₂, su2BlockMat_apply, p.succAbove_right_injective.eq_iff]

/-- Any `g : SUN (n + 1)` fixing `e_p` (`g.1 p p = 1`) lies in the image of `embedDrop p`. -/
theorem mem_embedDrop_of_diag_one {n : ℕ} (p : Fin (n + 1)) (g : SUN (n + 1))
    (hgpp : g.1 p p = 1) :
    ∃ h : SUN n, g = embedDrop p h := by
  have hU1 : star g.1 * g.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  have hU2 : g.1 * star g.1 = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  have hcol : ∀ i : Fin (n + 1), i ≠ p → g.1 i p = 0 := by
    have hpp := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ => (M p p).re) hU1
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, ↓reduceIte,
      Complex.one_re] at hpp
    have hsq : ∀ k : Fin (n + 1), (star (g.1 k p) * g.1 k p).re = ‖g.1 k p‖ ^ 2 := fun k => by
      rw [Complex.sq_norm, Complex.normSq_apply, RCLike.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]; ring
    have hsum : ∑ k : Fin (n + 1), ‖g.1 k p‖ ^ 2 = 1 := by
      simp_rw [← hsq]; rw [← Complex.re_sum]; exact hpp
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), hgpp, norm_one, one_pow] at hsum
    have hrest : ∑ k ∈ (Finset.univ : Finset (Fin (n + 1))).erase p, ‖g.1 k p‖ ^ 2 = 0 := by linarith
    intro i hip
    have h0 := Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖g.1 k p‖) |>.mp
      hrest i (Finset.mem_erase.mpr ⟨hip, Finset.mem_univ i⟩)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hrow : ∀ j : Fin (n + 1), j ≠ p → g.1 p j = 0 := by
    have hpp := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ => (M p p).re) hU2
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, ↓reduceIte,
      Complex.one_re] at hpp
    have hsq : ∀ k : Fin (n + 1), (g.1 p k * star (g.1 p k)).re = ‖g.1 p k‖ ^ 2 := fun k => by
      rw [Complex.sq_norm, Complex.normSq_apply, RCLike.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]; ring
    have hsum : ∑ k : Fin (n + 1), ‖g.1 p k‖ ^ 2 = 1 := by
      simp_rw [← hsq]; rw [← Complex.re_sum]; exact hpp
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), hgpp, norm_one, one_pow] at hsum
    have hrest : ∑ k ∈ (Finset.univ : Finset (Fin (n + 1))).erase p, ‖g.1 p k‖ ^ 2 = 0 := by linarith
    intro j hjp
    have h0 := Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖g.1 p k‖) |>.mp
      hrest j (Finset.mem_erase.mpr ⟨hjp, Finset.mem_univ j⟩)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  let A : Matrix (Fin n) (Fin n) ℂ := fun i j => g.1 (p.succAbove i) (p.succAbove j)
  have hg_eq : g.1 = dropBlockMat p A := by
    ext r c
    rcases hr : (dropSumEquiv p).symm r with _ | r' <;>
      rcases hc : (dropSumEquiv p).symm c with _ | c'
    · have hrp : r = p := (dropSumEquiv p).symm_apply_eq.mp hr
      have hcp : c = p := (dropSumEquiv p).symm_apply_eq.mp hc
      simp only [dropBlockMat, Matrix.reindex_apply, Matrix.submatrix_apply, hr, hc,
        Matrix.fromBlocks_apply₁₁]
      simp [hrp, hcp, hgpp]
    · have hrp : r = p := (dropSumEquiv p).symm_apply_eq.mp hr
      have hcs : c = p.succAbove c' := (dropSumEquiv p).symm_apply_eq.mp hc
      simp only [dropBlockMat, Matrix.reindex_apply, Matrix.submatrix_apply, hr, hc,
        Matrix.fromBlocks_apply₁₂]
      simp [hrp, hcs, hrow _ (Fin.succAbove_ne p c')]
    · have hrs : r = p.succAbove r' := (dropSumEquiv p).symm_apply_eq.mp hr
      have hcp : c = p := (dropSumEquiv p).symm_apply_eq.mp hc
      simp only [dropBlockMat, Matrix.reindex_apply, Matrix.submatrix_apply, hr, hc,
        Matrix.fromBlocks_apply₂₁]
      simp [hrs, hcp, hcol _ (Fin.succAbove_ne p r')]
    · have hrs : r = p.succAbove r' := (dropSumEquiv p).symm_apply_eq.mp hr
      have hcs : c = p.succAbove c' := (dropSumEquiv p).symm_apply_eq.mp hc
      simp only [dropBlockMat, Matrix.reindex_apply, Matrix.submatrix_apply, hr, hc,
        Matrix.fromBlocks_apply₂₂]
      simp [hrs, hcs, A]
  have hA_mem : A ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
    refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
    · have hmul : dropBlockMat p (star A * A) = dropBlockMat p 1 := by
        rw [← dropBlockMat_mul, ← dropBlockMat_star, ← hg_eq, hU1, dropBlockMat_one]
      ext i j
      have hij := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ =>
        M (p.succAbove i) (p.succAbove j)) hmul
      change (dropBlockMat p (star A * A)) (dropSumEquiv p (Sum.inr i)) (dropSumEquiv p (Sum.inr j)) =
        (dropBlockMat p 1) (dropSumEquiv p (Sum.inr i)) (dropSumEquiv p (Sum.inr j)) at hij
      simpa only [dropBlockMat, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂] using hij
    · have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
      rw [hg_eq, dropBlockMat_det] at hdet
      exact hdet
  exact ⟨⟨A, hA_mem⟩, Subtype.ext hg_eq⟩

/-! ============================================================================
    SECTION 3: GIVENS GENERATION BY `SU(2)` PLANES & PATH-CONNECTEDNESS
    ============================================================================ -/

/-- Set of embedded `SU(2)` plane elements generating `SUN n`. -/
def su2GenSubgroup (n : ℕ) : Subgroup (SUN n) :=
  Subgroup.closure { u : SUN n | ∃ (p q : Fin n) (hpq : p ≠ q) (a : SU2), u = su2Embed p q hpq a }

theorem su2Embed_mem_gen {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (a : SU2) :
    su2Embed p q hpq a ∈ su2GenSubgroup n :=
  Subgroup.subset_closure ⟨p, q, hpq, a, rfl⟩

/-- Givens column-clearing step in the `(0, j)` plane zeros row `j` of column `0`
    while leaving every other row `i ∉ {0, j}` unchanged. -/
private theorem givens_step {m : ℕ} (g : SUN (m + 2)) (j : Fin (m + 2)) (hj : (0 : Fin (m + 2)) ≠ j) :
    ∃ a : SU2, (su2Embed 0 j hj a * g).1 j 0 = 0 ∧
      ∀ i : Fin (m + 2), i ≠ 0 → i ≠ j → (su2Embed 0 j hj a * g).1 i 0 = g.1 i 0 := by
  let v0 := g.1 0 0
  let vj := g.1 j 0
  let r : ℝ := Real.sqrt (‖v0‖ ^ 2 + ‖vj‖ ^ 2)
  by_cases hr0 : r = 0
  · refine ⟨1, ?_, ?_⟩
    · have hvj : vj = 0 := norm_eq_zero.mp (by
        have hsq : r ^ 2 = ‖v0‖ ^ 2 + ‖vj‖ ^ 2 := Real.sq_sqrt (by positivity)
        nlinarith [sq_nonneg ‖v0‖, sq_nonneg ‖vj‖])
      simpa [vj] using hvj
    · intro i _ _; simp
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    have hr_sq : r ^ 2 = ‖v0‖ ^ 2 + ‖vj‖ ^ 2 := Real.sq_sqrt (by positivity)
    have ha_norm : ‖star v0 / (r : ℂ)‖ ^ 2 + ‖-(vj / (r : ℂ))‖ ^ 2 = 1 := by
      rw [norm_neg, norm_div, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos, div_pow, div_pow, ← add_div, ← hr_sq, div_self (pow_ne_zero 2 hr0)]
    let a := su2Pair (star v0 / (r : ℂ)) (-(vj / (r : ℂ))) ha_norm
    refine ⟨a, ?_, ?_⟩
    · rw [su2Embed_mul_left_col hj]
      simp only [hj.symm, ↓reduceIte, a, su2Pair, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      change (-(vj / (r : ℂ))) * v0 + star (star v0 / (r : ℂ)) * vj = 0
      have hsr : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
      simp [v0, vj, hsr, star_div₀]
      ring
    · intro i hi0 hij
      rw [su2Embed_mul_left_col hj]
      simp [hi0, hij]

/-- Every `g : SUN n` lies in the subgroup generated by embedded `SU(2)` plane subgroups. -/
theorem sun_eq_su2GenSubgroup (n : ℕ) : su2GenSubgroup n = ⊤ := by
  rw [Subgroup.eq_top_iff']
  induction n with
  | zero =>
    intro g
    have hg : g = 1 := by apply Subtype.ext; ext i; exact Fin.elim0 i
    rw [hg]; exact Subgroup.one_mem _
  | succ m ih =>
    cases m with
    | zero =>
      intro g
      have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
      have h00 : g.1 0 0 = 1 := by simpa [Matrix.det_unique] using hdet
      have hg : g = 1 := by
        apply Subtype.ext; ext i j
        fin_cases i; fin_cases j; exact h00
      rw [hg]; exact Subgroup.one_mem _
    | succ k =>
      intro g
      have h_clear : ∀ (t : ℕ), t ≤ k + 1 →
          ∃ u ∈ su2GenSubgroup (k + 2),
            ∀ i : Fin (k + 2), 0 < i.val → i.val ≤ t → (u * g).1 i 0 = 0 := by
        intro t ht
        induction t with
        | zero =>
          refine ⟨1, Subgroup.one_mem _, fun i hi0 hi_le => by omega⟩
        | succ t' ih_t =>
          rcases ih_t (by omega) with ⟨u', hu', h_prev⟩
          let j : Fin (k + 2) := ⟨t' + 1, by omega⟩
          have hj0 : (0 : Fin (k + 2)) ≠ j := by intro h; exact absurd (congrArg Fin.val h) (by simp [j])
          rcases givens_step (u' * g) j hj0 with ⟨a, ha_zero, ha_pres⟩
          refine ⟨su2Embed 0 j hj0 a * u', Subgroup.mul_mem _ (su2Embed_mem_gen 0 j hj0 a) hu', ?_⟩
          intro i hi0 hi_le
          rw [mul_assoc]
          by_cases hij : i = j
          · rw [hij]; exact ha_zero
          · have hi0' : i ≠ 0 := fun h => by rw [h] at hi0; exact lt_irrefl 0 hi0
            rw [ha_pres i hi0' hij]
            exact h_prev i hi0 (by
              have hijv : i.val ≠ t' + 1 := fun hv => hij (Fin.ext (by simpa [j] using hv))
              omega)
      rcases h_clear (k + 1) le_rfl with ⟨u, hu, hu_col⟩
      let g1 : SUN (k + 2) := u * g
      have h01 : (0 : Fin (k + 2)) ≠ 1 := fun h => by
        have := congrArg Fin.val h; simp at this
      let z : ℂ := g1.1 0 0
      have hz_norm : ‖star z‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 := by
        have hU1 : star g1.1 * g1.1 = 1 :=
          Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g1.2).1
        have h00 := congrArg (fun M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ => (M 0 0).re) hU1
        have hcol0 : ∀ i : Fin (k + 2), i ≠ 0 → g1.1 i 0 = 0 := fun i hi0 =>
          hu_col i (Fin.pos_of_ne_zero hi0) (Nat.lt_succ_iff.mp i.isLt)
        rw [Matrix.mul_apply, Finset.sum_eq_single 0] at h00
        · simp only [Matrix.star_apply, Matrix.one_apply, ↓reduceIte, Complex.one_re] at h00
          have hns : (star (g1.1 0 0) * g1.1 0 0).re = ‖z‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply, RCLike.star_def, Complex.mul_re,
              Complex.conj_re, Complex.conj_im]; ring
          rw [hns] at h00
          simp [z, h00]
        · intro i _ hi0; simp [hcol0 i hi0]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      let d0 : SU2 := su2Pair (star z) 0 hz_norm
      let g2 : SUN (k + 2) := su2Embed 0 1 h01 d0 * g1
      have hg2_00 : g2.1 0 0 = 1 := by
        change (su2Embed 0 1 h01 d0 * g1).1 0 0 = 1
        rw [su2Embed_mul_left_col h01]
        simp only [↓reduceIte, d0, su2Pair, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, star_zero, neg_zero, zero_mul, add_zero]
        have h1 : ‖z‖ ^ 2 = 1 := by simpa [norm_star] using hz_norm
        rw [Complex.sq_norm, Complex.normSq_apply] at h1
        apply Complex.ext
        · simp [z, Complex.mul_re]; linarith
        · simp [z, Complex.mul_im]; ring
      rcases mem_embedDrop_of_diag_one (0 : Fin (k + 2)) g2 hg2_00 with ⟨h', hh'⟩
      have hh'_mem : embedDrop 0 h' ∈ su2GenSubgroup (k + 2) := by
        have h_le : su2GenSubgroup (k + 1) ≤ (su2GenSubgroup (k + 2)).comap (embedDrop (0 : Fin (k + 2))) := by
          rw [su2GenSubgroup, Subgroup.closure_le]
          rintro _ ⟨p, q, hpq, a, rfl⟩
          change embedDrop 0 (su2Embed p q hpq a) ∈ su2GenSubgroup (k + 2)
          rw [embedDrop_su2Embed]
          exact su2Embed_mem_gen _ _ _ _
        have hmem_h' : h' ∈ su2GenSubgroup (k + 1) := ih h'
        exact h_le hmem_h'
      have hg_eq : g = u⁻¹ * (su2Embed 0 1 h01 d0)⁻¹ * g2 := by
        dsimp [g2, g1]; group
      rw [hg_eq, hh']
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hu)
        (Subgroup.inv_mem _ (su2Embed_mem_gen 0 1 h01 d0))) hh'_mem

/-- Unconditional path-connectedness and connectedness of `SUN N` for every `N : ℕ`. -/
theorem sun_is_connected (N : ℕ) : IsConnected (Set.univ : Set (SUN N)) := by
  have h_joined : ∀ g : SUN N, Joined (1 : SUN N) g := by
    intro g
    have hg : g ∈ su2GenSubgroup N := by rw [sun_eq_su2GenSubgroup]; trivial
    refine Subgroup.closure_induction (p := fun x _ => Joined (1 : SUN N) x)
      ?_ (Joined.refl 1) ?_ ?_ hg
    · rintro _ ⟨p, q, hpq, a, rfl⟩
      simpa using (su2_joined_one a).map (su2Embed_continuous p q hpq)
    · intro x y _ _ hx hy
      simpa using hx.mul hy
    · intro x _ hx
      simpa using hx.inv
  exact IsPathConnected.isConnected ⟨1, Set.mem_univ 1, fun g _ => joinedIn_univ.mpr (h_joined g)⟩

/-! ============================================================================
    SECTION 4: NON-ABELIANITY, CHARACTER, AND DISCRETE CENTER `Z(SUN N)`
    ============================================================================ -/

theorem sun_is_nonabelian (N : ℕ) [Fact (2 ≤ N)] : ∃ g h : SUN N, g * h ≠ h * g := by
  have hN : 2 ≤ N := Fact.out
  have h0N : 0 < N := by omega
  have h1N : 1 < N := by omega
  let f0 : Fin N := ⟨0, h0N⟩
  let f1 : Fin N := ⟨1, h1N⟩
  have h01 : f0 ≠ f1 := fun h => by
    have hv := congrArg Fin.val h
    simp [f0, f1] at hv
  obtain ⟨a, b, hab⟩ := su2_is_nonabelian
  refine ⟨su2Embed f0 f1 h01 a, su2Embed f0 f1 h01 b, fun hc => hab ?_⟩
  apply su2Embed_injective h01
  simpa [map_mul] using hc

theorem sun_has_fundamental_character (N : ℕ) [Fact (2 ≤ N)] :
    ∃ χ : ClassFunction (SUN N), 2 ≤ (χ.toFun 1).re ∧ ∃ g : SUN N, χ.toFun g ≠ χ.toFun 1 := by
  have hN : 2 ≤ N := Fact.out
  have h0N : 0 < N := by omega
  have h1N : 1 < N := by omega
  let f0 : Fin N := ⟨0, h0N⟩
  let f1 : Fin N := ⟨1, h1N⟩
  have h01 : f0 ≠ f1 := fun h => by
    have hv := congrArg Fin.val h
    simp [f0, f1] at hv
  refine ⟨sunFundamentalCharacter N, ?_, su2Embed f0 f1 h01 (su2Pair (-1) 0 (by simp)), ?_⟩
  · simp [sunFundamentalCharacter]
    exact_mod_cast hN
  · dsimp [sunFundamentalCharacter]
    have htr1 : Matrix.trace (1 : Matrix (Fin N) (Fin N) ℂ) = (N : ℂ) := by
      simp [Matrix.trace]
    have htrg : Matrix.trace (su2BlockMat f0 f1 (su2Pair (-1) 0 (by simp)).1) = (N : ℂ) - 4 := by
      simp only [Matrix.trace, Matrix.diag]
      have h_rest : ∑ i ∈ ((Finset.univ : Finset (Fin N)).erase f0).erase f1,
          su2BlockMat f0 f1 (su2Pair (-1) 0 (by simp)).1 i i = ((N - 2 : ℕ) : ℂ) := by
        have h_card : (((Finset.univ : Finset (Fin N)).erase f0).erase f1).card = N - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
          omega
        calc ∑ i ∈ ((Finset.univ : Finset (Fin N)).erase f0).erase f1,
                su2BlockMat f0 f1 (su2Pair (-1) 0 (by simp)).1 i i
            = ∑ _ ∈ ((Finset.univ : Finset (Fin N)).erase f0).erase f1, (1 : ℂ) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi1 : i ≠ f1 := Finset.ne_of_mem_erase hi
              have hi0 : i ≠ f0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
              simp [su2BlockMat_apply, hi0, hi1]
          _ = ((N - 2 : ℕ) : ℂ) := by simp [h_card]
      have h1_mem : f1 ∈ (Finset.univ : Finset (Fin N)).erase f0 :=
        Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ f0),
        ← Finset.add_sum_erase ((Finset.univ : Finset (Fin N)).erase f0) _ h1_mem,
        h_rest]
      simp [su2BlockMat_apply, su2Pair, h01.symm]
      have hN_cast : ((N - 2 : ℕ) : ℂ) = (N : ℂ) - 2 := by
        have : (N - 2 : ℕ) + 2 = N := by omega
        have h' : (((N - 2 : ℕ) + 2 : ℕ) : ℂ) = (N : ℂ) := by rw [this]
        push_cast at h'
        linear_combination h'
      rw [hN_cast]; ring
    change Matrix.trace (su2BlockMat f0 f1 (su2Pair (-1) 0 (by simp)).1) ≠
      Matrix.trace (1 : Matrix (Fin N) (Fin N) ℂ)
    rw [htrg, htr1]
    intro heq
    have h4 : (-4 : ℂ) = 0 := by linear_combination heq
    norm_num at h4

theorem sun_scalar_of_mem_center (N : ℕ) [Fact (2 ≤ N)] (g : SUN N) (hg : g ∈ Subgroup.center (SUN N)) :
    (∀ i j : Fin N, i ≠ j → g.1 i j = 0) ∧
    (∀ i j : Fin N, g.1 i i = g.1 j j) ∧
    (∀ i : Fin N, (g.1 i i) ^ N = 1) := by
  rw [Subgroup.mem_center_iff] at hg
  have h_off : ∀ i j : Fin N, i ≠ j → g.1 i j = 0 := by
    intro i j hij
    let aD : SU2 := su2Pair Complex.I 0 (by simp)
    let D := su2Embed i j hij aD
    have hcomm := congrArg (fun M : SUN N => M.1 i j) (hg D)
    have hL : (D * g).1 i j = Complex.I * g.1 i j := by
      change (su2Embed i j hij aD * g).1 i j = Complex.I * g.1 i j
      rw [su2Embed_mul_left_col hij]
      simp [aD, su2Pair]
    have hR : (g * D).1 i j = g.1 i j * (-Complex.I) := by
      change (g * su2Embed i j hij aD).1 i j = g.1 i j * (-Complex.I)
      rw [su2Embed_mul_right_row hij]
      simp [aD, su2Pair, hij.symm, Complex.conj_I]
    rw [hL, hR] at hcomm
    have h0 : 2 * Complex.I * g.1 i j = 0 := by linear_combination hcomm
    exact (mul_eq_zero.mp h0).resolve_left (by simp [Complex.I_ne_zero])
  have h_diag : ∀ i j : Fin N, g.1 i i = g.1 j j := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · let aJ : SU2 := su2Pair 0 1 (by simp)
      let J := su2Embed i j hij aJ
      have hcomm := congrArg (fun M : SUN N => M.1 i j) (hg J)
      have hL : (J * g).1 i j = -g.1 j j := by
        change (su2Embed i j hij aJ * g).1 i j = -g.1 j j
        rw [su2Embed_mul_left_col hij]
        simp [aJ, su2Pair]
      have hR : (g * J).1 i j = g.1 i i * (-1) := by
        change (g * su2Embed i j hij aJ).1 i j = g.1 i i * (-1)
        rw [su2Embed_mul_right_row hij]
        simp [aJ, su2Pair, Ne.symm hij]
      rw [hL, hR] at hcomm
      linear_combination hcomm
  have h_det : ∀ i0 : Fin N, (g.1 i0 i0) ^ N = 1 := by
    intro i0
    have hd := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
    have hg_diag : g.1 = Matrix.diagonal (fun _ : Fin N => g.1 i0 i0) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [h_diag i i0]
      · simp [hij, h_off i j hij]
    rw [hg_diag, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin] at hd
    exact hd
  exact ⟨h_off, h_diag, h_det⟩

theorem sun_finite_center (N : ℕ) [Fact (2 ≤ N)] : Finite (Subgroup.center (SUN N)) := by
  have hN : 2 ≤ N := Fact.out
  have h0N : 0 < N := by omega
  let f0 : Fin N := ⟨0, h0N⟩
  let P : Polynomial ℂ := Polynomial.X ^ N - 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial ℂ => p.eval 0) h0
    have hN0 : N ≠ 0 := by omega
    simp [P, hN0] at this
  have h_fin_roots : Finite (P.roots.toFinset : Set ℂ) := (Finset.finite_toSet _).to_subtype
  refine @Finite.of_injective (Subgroup.center (SUN N)) (P.roots.toFinset : Set ℂ) h_fin_roots
    (fun x => ⟨x.1.1 f0 f0, ?_⟩) ?_
  · rw [SetLike.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    simp [P, (sun_scalar_of_mem_center N x.1 x.2).2.2 f0]
  · intro x y hxy
    have hxy0 : x.1.1 f0 f0 = y.1.1 f0 f0 :=
      congrArg Subtype.val hxy
    have hx := sun_scalar_of_mem_center N x.1 x.2
    have hy := sun_scalar_of_mem_center N y.1 y.2
    apply Subtype.ext; apply Subtype.ext; ext i j
    by_cases hij : i = j
    · subst hij
      rw [hx.2.1 i f0, hy.2.1 i f0, hxy0]
    · rw [hx.1 i j hij, hy.1 i j hij]

/-! ============================================================================
    SECTION 5: SIMPLICITY OF `SU(N)` MODULO ITS DISCRETE CENTER (`N ≥ 2`)
    ============================================================================ -/

private theorem su2_normal_top_of_non_central {N2 : Subgroup SU2} (hN2 : N2.Normal)
    {a : SU2} (ha : a ∈ N2) (ha1 : a ≠ 1) (ha_neg1 : a ≠ su2Pair (-1) 0 (by simp)) : N2 = ⊤ := by
  rcases su2_normal_subgroups_central_full N2 hN2 with htop | ⟨hcen, _⟩
  · exact htop
  · exfalso
    have hac := sun_scalar_of_mem_center 2 a (hcen ha)
    have ha_re : (a.1 0 0) ^ 2 = 1 := hac.2.2 0
    rcases sq_eq_one_iff.mp ha_re with h1 | hm1
    · apply ha1
      apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j
      · exact h1
      · exact hac.1 0 1 (by decide)
      · exact hac.1 1 0 (by decide)
      · simpa using (hac.2.1 1 0).trans h1
    · apply ha_neg1
      apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j
      · simpa [su2Pair] using hm1
      · simpa [su2Pair] using hac.1 0 1 (by decide)
      · simpa [su2Pair] using hac.1 1 0 (by decide)
      · simpa [su2Pair] using (hac.2.1 1 0).trans hm1

private lemma su2Embed_neg1_propagates {N : ℕ} (_hN : 3 ≤ N) {H : Subgroup (SUN N)} (hH : H.Normal)
    {p q : Fin N} (hpq : p ≠ q)
    (hDpq : su2Embed p q hpq (su2Pair (-1) 0 (by simp)) ∈ H)
    (r : Fin N) (hrp : r ≠ p) (hrq : r ≠ q) :
    ∀ b : SU2, su2Embed q r hrq.symm b ∈ H := by
  let s2 : ℝ := 1 / Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 1 / 2 := by
    simp [s2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hR_norm : ‖(s2 : ℂ)‖ ^ 2 + ‖(s2 : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), hs2_sq]; norm_num
  let R := su2Embed q r hrq.symm (su2Pair (s2 : ℂ) (s2 : ℂ) hR_norm)
  let D := su2Embed p q hpq (su2Pair (-1) 0 (by simp))
  let k := (R * D * R⁻¹) * D⁻¹
  have hk_mem : k ∈ H := H.mul_mem (hH.conj_mem D hDpq R) (H.inv_mem hDpq)
  have h2 : ((s2 : ℂ) * (s2 : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, hs2_sq]; simp
  have hRinv : R⁻¹ = su2Embed q r hrq.symm (su2Pair (s2 : ℂ) (s2 : ℂ) hR_norm)⁻¹ :=
    (map_inv (su2Embed q r hrq.symm) _).symm
  have hDinv : D⁻¹ = D := by
    have hsq : D * D = 1 := by
      dsimp [D]
      rw [← map_mul]
      convert (su2Embed p q hpq).map_one
      apply Subtype.ext; ext r c
      fin_cases r <;> fin_cases c <;> simp [su2Pair]
    exact inv_eq_of_mul_eq_one_right hsq
  have hk_eq : k = su2Embed q r hrq.symm (su2Pair 0 1 (by simp)) := by
    let aR : SU2 := su2Pair (s2 : ℂ) (s2 : ℂ) hR_norm
    let aJ : SU2 := su2Pair 0 1 (by simp)
    have hD_conj : D * R⁻¹ * D⁻¹ = R := by
      apply Subtype.ext; ext i j
      have hD_diag : ∀ u v : Fin N, D.1 u v =
          if u = v then (if u = p ∨ u = q then -1 else 1) else 0 := fun u v => by
        by_cases huv : u = v
        · rw [huv]
          by_cases hvp : v = p
          · simp [D, su2Embed, su2BlockMat_apply, su2Pair, hvp, hpq]
          · by_cases hvq : v = q
            · simp [D, su2Embed, su2BlockMat_apply, su2Pair, hvq, hpq.symm]
            · simp [D, su2Embed, su2BlockMat_apply, hvp, hvq]
        · by_cases hup : u = p
          · by_cases hvp : v = p
            · exact absurd (hup.trans hvp.symm) huv
            · by_cases hvq : v = q <;>
                simp [D, su2Embed, su2BlockMat_apply, su2Pair, hup, hvp, hvq, hpq, hpq.symm]
              exact fun h => hvp h.symm
          · by_cases huq : u = q
            · by_cases hvp : v = p
              · simp [D, su2Embed, su2BlockMat_apply, su2Pair, huq, hvp, hpq.symm]
              · by_cases hvq : v = q
                · exact absurd (huq.trans hvq.symm) huv
                · simp [D, su2Embed, su2BlockMat_apply, su2Pair, huq, hvp, hvq, hpq.symm]
                  exact fun h => hvq h.symm
            · by_cases hvp : v = p <;> by_cases hvq : v = q <;>
                simp [D, su2Embed, su2BlockMat_apply, hup, huq, hvp, hvq, huv]
      have h_entry : (D * R⁻¹ * D⁻¹).1 i j =
          (if i = p ∨ i = q then (-1 : ℂ) else 1) * (R⁻¹).1 i j *
            (if j = p ∨ j = q then (-1 : ℂ) else 1) := by
        rw [hDinv]
        change ((D.1 * (R⁻¹).1) * D.1) i j = _
        rw [Matrix.mul_apply, Finset.sum_eq_single j
          (fun x _ hxj => by rw [hD_diag x j, ite_eq_right hxj, mul_zero])
          (fun h => absurd (Finset.mem_univ j) h)]
        rw [hD_diag j j, ite_eq_left rfl, Matrix.mul_apply, Finset.sum_eq_single i
          (fun t _ hti => by rw [hD_diag i t, ite_eq_right hti.symm, zero_mul])
          (fun h => absurd (Finset.mem_univ i) h)]
        rw [hD_diag i i, ite_eq_left rfl]
      have hRinv' : R⁻¹ = su2Embed q r hrq.symm aR⁻¹ := (map_inv (su2Embed q r hrq.symm) aR).symm
      have hRinv_mat : (aR⁻¹).1 =
          Matrix.of ![![ (s2 : ℂ), (s2 : ℂ) ], ![ -(s2 : ℂ), (s2 : ℂ) ]] := by
        change star aR.1 = _
        ext u v; fin_cases u <;> fin_cases v <;> simp [aR, su2Pair, Complex.conj_ofReal]
      rw [h_entry, hRinv']
      have hR_mat : R.1 = su2BlockMat q r aR.1 := rfl
      have hRinv_coe : (su2Embed q r hrq.symm aR⁻¹).1 = su2BlockMat q r aR⁻¹.1 := rfl
      rw [hR_mat, hRinv_coe, hRinv_mat]
      by_cases hiq : i = q
      · by_cases hjq : j = q
        · simp [aR, su2BlockMat_apply, su2Pair, hiq, hjq, hpq.symm]
        · by_cases hjr : j = r
          · simp [aR, su2BlockMat_apply, su2Pair, hiq, hjr,
              hpq.symm, hrp, hrq]
          · simp [aR, su2BlockMat_apply, su2Pair, hiq, hjq, hjr,
              hpq.symm, eq_comm]
      · by_cases hir : i = r
        · by_cases hjq : j = q
          · simp [aR, su2BlockMat_apply, su2Pair, hir, hjq,
              hpq.symm, hrp, hrq]
          · by_cases hjr : j = r
            · simp [aR, su2BlockMat_apply, su2Pair, hir, hjr,
                hrp, hrq]
            · simp [aR, su2BlockMat_apply, su2Pair, hir, hjq, hjr,
                hrq.symm, eq_comm]
        · by_cases hij : i = j
          · rw [← hij]; simp [su2BlockMat_apply, hiq, hir]
            split_ifs <;> norm_num
          · simp [su2BlockMat_apply, hiq, hir, hij, eq_comm]
    calc k = R * (D * R⁻¹ * D⁻¹) := by dsimp [k]; group
      _ = R * R := by rw [hD_conj]
      _ = su2Embed q r hrq.symm (aR * aR) := by dsimp [R]; exact (map_mul _ _ _).symm
      _ = su2Embed q r hrq.symm aJ := by
        congr 1; apply Subtype.ext; ext u v
        fin_cases u <;> fin_cases v <;> simp [aR, aJ, su2Pair,
          Complex.conj_ofReal, h2] <;> norm_num
  let N2 := H.comap (su2Embed q r hrq.symm)
  have ha_mem : su2Pair 0 1 (by simp) ∈ N2 := by
    change su2Embed q r hrq.symm (su2Pair 0 1 (by simp)) ∈ H
    rw [← hk_eq]
    exact hk_mem
  have ha1 : su2Pair 0 1 (by simp) ≠ 1 := fun h => by
    have h00 := congrArg (fun M : SU2 => M.1 0 0) h
    simp [su2Pair] at h00
  have ha_neg1 : su2Pair 0 1 (by simp) ≠ su2Pair (-1) 0 (by simp) := fun h => by
    have h00 := congrArg (fun M : SU2 => M.1 0 0) h
    simp [su2Pair] at h00
  have hN2_top : N2 = ⊤ := su2_normal_top_of_non_central (hH.comap _) ha_mem ha1 ha_neg1
  intro b
  have hb : b ∈ N2 := by rw [hN2_top]; trivial
  exact hb

private lemma su2Embed_flip_mem {N : ℕ} {H : Subgroup (SUN N)} {p q : Fin N} (hpq : p ≠ q)
    (h_all : ∀ b : SU2, su2Embed p q hpq b ∈ H) :
    ∀ b : SU2, su2Embed q p hpq.symm b ∈ H := by
  intro b
  let S : SU2 := su2Pair 0 Complex.I (by simp)
  have h_eq : su2Embed q p hpq.symm b =
      su2Embed p q hpq (S * b * S⁻¹) := by
    apply Subtype.ext; ext i j
    have hSb : (S * b * S⁻¹).1 0 0 = b.1 1 1 ∧ (S * b * S⁻¹).1 0 1 = b.1 1 0 ∧
        (S * b * S⁻¹).1 1 0 = b.1 0 1 ∧ (S * b * S⁻¹).1 1 1 = b.1 0 0 := by
      have hSinv : (S⁻¹).1 = star S.1 := rfl
      rw [Submonoid.coe_mul, Submonoid.coe_mul, hSinv]
      simp only [S, su2Pair, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_zero, Complex.star_def,
        Complex.conj_I, neg_neg, zero_mul, add_zero, zero_add]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (ring_nf; simp [Complex.I_sq])
    by_cases hip : i = p <;> by_cases hiq : i = q <;>
      by_cases hjp : j = p <;> by_cases hjq : j = q <;>
      simp [su2Embed, su2BlockMat, hip, hiq, hjp, hjq, hpq, hpq.symm, hSb]
  rw [h_eq]
  exact h_all _

private lemma sun_top_of_su2Embed_mem {N : ℕ} (hN : 3 ≤ N) {H : Subgroup (SUN N)} (hH : H.Normal)
    {p q : Fin N} (hpq : p ≠ q) {a : SU2} (ha1 : a ≠ 1) (haN : su2Embed p q hpq a ∈ H) :
    H = ⊤ := by
  have hDpq : su2Embed p q hpq (su2Pair (-1) 0 (by simp)) ∈ H := by
    by_cases ha_neg1 : a = su2Pair (-1) 0 (by simp)
    · rw [← ha_neg1]; exact haN
    · let N2 := H.comap (su2Embed p q hpq)
      have htop : N2 = ⊤ := su2_normal_top_of_non_central (hH.comap _) haN ha1 ha_neg1
      have hmem : su2Pair (-1) 0 (by simp) ∈ N2 := by rw [htop]; trivial
      exact hmem
  have h_third : ∀ x y : Fin N, x ≠ y → ∃ z : Fin N, z ≠ x ∧ z ≠ y := by
    intro x y hxy
    have hcard : 0 < (((Finset.univ : Finset (Fin N)).erase x).erase y).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin]
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard
    exact ⟨z, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz), Finset.ne_of_mem_erase hz⟩
  obtain ⟨r, hrp, hrq⟩ := h_third p q hpq
  have h_qr : ∀ b : SU2, su2Embed q r hrq.symm b ∈ H :=
    su2Embed_neg1_propagates hN hH hpq hDpq r hrp hrq
  have h_rq : ∀ b : SU2, su2Embed r q hrq b ∈ H := su2Embed_flip_mem hrq.symm h_qr
  have hDrq : su2Embed r q hrq (su2Pair (-1) 0 (by simp)) ∈ H := h_rq _
  have h_qp : ∀ b : SU2, su2Embed q p hpq.symm b ∈ H :=
    su2Embed_neg1_propagates hN hH hrq hDrq p hrp.symm hpq
  have h_pq : ∀ b : SU2, su2Embed p q hpq b ∈ H := su2Embed_flip_mem hpq.symm h_qp
  have h_share_p : ∀ (y : Fin N) (hpy : p ≠ y) (b : SU2), su2Embed p y hpy b ∈ H := by
    intro y hpy b
    by_cases hyq : y = q
    · subst hyq; exact h_pq b
    · have hDqp : su2Embed q p hpq.symm (su2Pair (-1) 0 (by simp)) ∈ H := h_qp _
      exact su2Embed_neg1_propagates hN hH hpq.symm hDqp y hyq hpy.symm b
  have h_all : ∀ (i j : Fin N) (hij : i ≠ j) (b : SU2), su2Embed i j hij b ∈ H := by
    intro i j hij b
    by_cases hip : i = p
    · subst hip; exact h_share_p j hij b
    · by_cases hjp : j = p
      · subst hjp; exact su2Embed_flip_mem (Ne.symm hip) (h_share_p i (Ne.symm hip)) b
      · have h_pi : ∀ b' : SU2, su2Embed p i (Ne.symm hip) b' ∈ H := h_share_p i (Ne.symm hip)
        have h_ip : ∀ b' : SU2, su2Embed i p hip b' ∈ H := su2Embed_flip_mem (Ne.symm hip) h_pi
        have hDpi : su2Embed p i (Ne.symm hip) (su2Pair (-1) 0 (by simp)) ∈ H := h_pi _
        exact su2Embed_neg1_propagates hN hH (Ne.symm hip) hDpi j hjp hij.symm b
  have h_le : su2GenSubgroup N ≤ H := by
    rw [su2GenSubgroup, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, b, rfl⟩
    exact h_all i j hij b
  rw [sun_eq_su2GenSubgroup] at h_le
  exact eq_top_iff.mpr h_le

private def gfSeq : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let ih := gfSeq n
    (3 * ih.1 - 4 * ih.2, 4 * ih.1 + 3 * ih.2)

private theorem three_four_five_pow_ne_one (N : ℕ) (hN : 1 ≤ N) :
    ((⟨3 / 5, 4 / 5⟩ : ℂ) ^ N) ≠ 1 := by
  have h_pow : ∀ n : ℕ, ((3 : ℂ) + 4 * Complex.I) ^ n = (gfSeq n).1 + (gfSeq n).2 * Complex.I := by
    intro n
    induction n with
    | zero => simp [gfSeq]
    | succ n ih =>
      rw [pow_succ, ih]
      change ((gfSeq n).1 + (gfSeq n).2 * Complex.I) * ((3 : ℂ) + 4 * Complex.I) =
        ((3 * (gfSeq n).1 - 4 * (gfSeq n).2 : ℤ) : ℂ) +
        ((4 * (gfSeq n).1 + 3 * (gfSeq n).2 : ℤ) : ℂ) * Complex.I
      push_cast
      linear_combination ((gfSeq n).2 : ℂ) * 4 * Complex.I_sq
  have h_mod : ∀ n : ℕ, ((gfSeq n).1 + 2 * (gfSeq n).2) % 5 = 1 := by
    intro n
    induction n with
    | zero => simp [gfSeq]
    | succ n ih =>
      change (3 * (gfSeq n).1 - 4 * (gfSeq n).2 + 2 * (4 * (gfSeq n).1 + 3 * (gfSeq n).2)) % 5 = 1
      have h_eq : 3 * (gfSeq n).1 - 4 * (gfSeq n).2 + 2 * (4 * (gfSeq n).1 + 3 * (gfSeq n).2) =
          (gfSeq n).1 + 2 * (gfSeq n).2 + 5 * (2 * (gfSeq n).1) := by ring
      rw [h_eq, Int.add_mul_emod_self_left, ih]
  intro heq
  have h_eq_c : ((⟨3 / 5, 4 / 5⟩ : ℂ) ^ N) = ((3 : ℂ) + 4 * Complex.I) ^ N / (5 : ℂ) ^ N := by
    have h1 : (⟨3 / 5, 4 / 5⟩ : ℂ) = ((3 : ℂ) + 4 * Complex.I) / 5 := by
      apply Complex.ext <;> simp
    rw [h1, div_pow]
  rw [h_eq_c, div_eq_one_iff_eq (pow_ne_zero N (by norm_num : (5 : ℂ) ≠ 0)), h_pow N] at heq
  have hre_z : (gfSeq N).1 = (5 : ℤ) ^ N := by
    have hre := congrArg Complex.re heq
    have h5re : ((5 : ℂ) ^ N).re = ((5 : ℤ) ^ N : ℝ) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_re]; norm_cast
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.I_im, Complex.intCast_im, zero_mul, sub_self, add_zero, h5re] at hre
    exact_mod_cast hre
  have him_z : (gfSeq N).2 = 0 := by
    have him := congrArg Complex.im heq
    have h5im : ((5 : ℂ) ^ N).im = 0 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_im]
    simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.I_im, mul_one,
      Complex.I_re, mul_zero, add_zero, zero_add, h5im] at him
    exact_mod_cast him
  have hmod := h_mod N
  rw [hre_z, him_z] at hmod
  have h5_dvd : ((5 : ℤ) ^ N) % 5 = 0 := by
    have hN' : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rcases hN' with ⟨m, rfl⟩
    rw [pow_succ']
    omega
  simp [h5_dvd] at hmod

/-- Commutator identity for any diagonal element `d : SUN N` against the `(p, q)` swap `J`. -/
private theorem diag_comm_swap {N : ℕ} (d : SUN N)
    (hdiag : ∀ r c : Fin N, r ≠ c → d.1 r c = 0)
    {p q : Fin N} (hpq : p ≠ q)
    (ha_norm : ‖d.1 p p * star (d.1 q q)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1) :
    let J := su2Embed p q hpq (su2Pair 0 1 (by simp))
    d * J * d⁻¹ * J⁻¹ = su2Embed p q hpq (su2Pair (d.1 p p * star (d.1 q q)) 0 ha_norm) := by
  intro J
  apply Subtype.ext; ext i j
  have hJinv : J⁻¹ = su2Embed p q hpq (su2Pair 0 1 (by simp))⁻¹ := (map_inv (su2Embed p q hpq) _).symm
  have hJinv_mat : (su2Pair 0 1 (by simp) : SU2)⁻¹.1 = Matrix.of ![![0, 1], ![-1, 0]] := by
    change star (su2Pair 0 1 (by simp) : SU2).1 = _
    ext r c; fin_cases r <;> fin_cases c <;> simp [su2Pair]
  have hd_diag : ∀ u v : Fin N, d.1 u v = if u = v then d.1 u u else 0 := fun u v => by
    by_cases huv : u = v <;> simp [huv, hdiag u v]
  have hd_inv : ∀ u v : Fin N, (d⁻¹).1 u v = if u = v then star (d.1 u u) else 0 := fun u v => by
    change star (d.1 v u) = _
    by_cases huv : u = v
    · simp [huv]
    · simp [huv, hdiag v u (Ne.symm huv)]
  have hdu : ∀ u : Fin N, d.1 u u * star (d.1 u u) = 1 := fun u => by
    have hU := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp d.2).1
    have huu := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M u u) hU
    rw [Matrix.mul_apply, Finset.sum_eq_single u
      (fun x _ hxu => by rw [hd_diag u x, ite_eq_right hxu.symm, zero_mul])
      (fun h => absurd (Finset.mem_univ u) h)] at huu
    simpa [Matrix.star_apply] using huu
  have hdJ : ∀ u t : Fin N, (d.1 * J.1) u t =
      if u = p then (if t = q then -d.1 p p else 0)
      else if u = q then (if t = p then d.1 q q else 0)
      else if u = t then d.1 u u else 0 := fun u t => by
    rw [Matrix.mul_apply, Finset.sum_eq_single u
      (fun x _ hxu => by rw [hd_diag u x, ite_eq_right hxu.symm, zero_mul])
      (fun h => absurd (Finset.mem_univ u) h)]
    rw [hd_diag u u, ite_eq_left rfl]
    by_cases hup : u = p <;> by_cases huq : u = q <;>
      by_cases htp : t = p <;> by_cases htq : t = q <;>
      simp [J, su2Embed, su2BlockMat_apply, su2Pair, hup, huq, htp, htq, hpq, hpq.symm]
  have hdJ_inv : ∀ t v : Fin N, (d⁻¹.1 * J⁻¹.1) t v =
      if t = p then (if v = q then star (d.1 p p) else 0)
      else if t = q then (if v = p then -star (d.1 q q) else 0)
      else if t = v then star (d.1 t t) else 0 := fun t v => by
    rw [Matrix.mul_apply, Finset.sum_eq_single t
      (fun x _ hxt => by rw [hd_inv t x, ite_eq_right hxt.symm, zero_mul])
      (fun h => absurd (Finset.mem_univ t) h)]
    rw [hJinv, hd_inv t t, ite_eq_left rfl]
    by_cases htp : t = p <;> by_cases htq : t = q <;>
      by_cases hvp : v = p <;> by_cases hvq : v = q <;>
      simp [su2Embed, su2BlockMat_apply, hJinv_mat, htp, htq, hvp, hvq, hpq, hpq.symm]
  have hk_calc : (d * J * d⁻¹ * J⁻¹).1 = (d.1 * J.1) * (d⁻¹.1 * J⁻¹.1) := by
    simp only [Submonoid.coe_mul, mul_assoc]
  rw [hk_calc, Matrix.mul_apply]
  by_cases hip : i = p
  · rw [Finset.sum_eq_single q
      (fun t _ htq => by simp [hdJ, hip, htq])
      (fun h => absurd (Finset.mem_univ q) h)]
    by_cases hjp : j = p
    · simp [hdJ, hdJ_inv, su2Embed, su2BlockMat_apply, su2Pair, hip, hjp, hpq.symm]
    · by_cases hjq : j = q
      · simp [hdJ, hdJ_inv, su2Embed, su2BlockMat_apply, su2Pair, hip, hjq, hpq.symm]
      · simp [hdJ, hdJ_inv, su2Embed, su2BlockMat_apply, su2Pair, hip, hjp, hjq, hpq.symm]
  · by_cases hiq : i = q
    · rw [Finset.sum_eq_single p
        (fun t _ htp => by simp [hdJ, hiq, htp, hpq.symm])
        (fun h => absurd (Finset.mem_univ p) h)]
      by_cases hjp : j = p
      · simp [hdJ, hdJ_inv, su2Embed, su2BlockMat_apply, su2Pair, hiq, hjp, hpq, hpq.symm]
      · by_cases hjq : j = q
        · simp [hdJ, hdJ_inv, su2Embed, su2BlockMat_apply, su2Pair, hiq, hjq, hpq.symm]
          exact mul_comm _ _
        · simp [hdJ, hdJ_inv, su2Embed, su2BlockMat_apply, su2Pair, hiq, hjp, hjq, hpq.symm]
    · rw [Finset.sum_eq_single i
        (fun t _ hti => by simp [hdJ, hip, hiq, hti.symm])
        (fun h => absurd (Finset.mem_univ i) h)]
      by_cases hjp : j = p
      · simp [hdJ, hdJ_inv, su2Embed, su2BlockMat_apply, su2Pair, hip, hiq, hjp]
      · by_cases hjq : j = q
        · simp [hdJ, hdJ_inv, su2Embed, su2BlockMat_apply, su2Pair, hip, hiq, hjq]
        · by_cases hij : i = j
          · rw [← hij]; simp [hdJ, hdJ_inv, su2Embed, su2BlockMat_apply, hip, hiq]
            simpa [RCLike.star_def] using hdu i
          · simp [hdJ, hdJ_inv, su2Embed, su2BlockMat_apply, hip, hiq, hij]

/-- Full simplicity up to the finite discrete center for `SUN N` for every `N ≥ 2`. -/
theorem sun_normal_subgroups_central :
    ∀ (N : ℕ) [Fact (2 ≤ N)] (H : Subgroup (SUN N)),
      H.Normal → H = ⊤ ∨ (H ≤ Subgroup.center (SUN N) ∧ Finite H) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih_N =>
    intro hN_fact H hH
    have hN : 2 ≤ N := hN_fact.out
    by_cases hN2 : N = 2
    · subst hN2
      exact su2_normal_subgroups_central_full H hH
    · have hN3 : 3 ≤ N := by omega
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      subst hn
      have hn2 : 2 ≤ n := by omega
      have : Fact (2 ≤ n) := ⟨hn2⟩
      by_cases h_cen : H ≤ Subgroup.center (SUN (n + 1))
      · exact Or.inr ⟨h_cen, @Finite.of_injective H (Subgroup.center (SUN (n + 1))) (sun_finite_center (n + 1))
          (fun x => ⟨x.1, h_cen x.2⟩) (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))⟩
      · left
        obtain ⟨g, hgH, hg_not_cen⟩ := Set.not_subset.mp h_cen
        by_cases h_diag : ∀ i j : Fin (n + 1), i ≠ j → g.1 i j = 0
        · have h_diff : ∃ p q : Fin (n + 1), p ≠ q ∧ g.1 p p ≠ g.1 q q := by
            by_contra h_same
            push Not at h_same
            apply hg_not_cen
            change g ∈ Subgroup.center (SUN (n + 1))
            rw [Subgroup.mem_center_iff]
            intro u
            apply Subtype.ext; ext i j
            have hg_eq : g.1 = Matrix.diagonal (fun _ : Fin (n + 1) => g.1 0 0) := by
              ext r c
              by_cases hrc : r = c
              · subst hrc
                by_cases hr0 : r = 0
                · simp [hr0]
                · simp [h_same r 0 hr0]
              · simp [hrc, h_diag r c hrc]
            rw [Submonoid.coe_mul, Submonoid.coe_mul, hg_eq]
            simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
          rcases h_diff with ⟨p, q, hpq, hpp_qq⟩
          let J := su2Embed p q hpq (su2Pair 0 1 (by simp))
          let k : SUN (n + 1) := g * J * g⁻¹ * J⁻¹
          have hk_mem : k ∈ H := by
            simpa [k, mul_assoc] using H.mul_mem hgH (hH.conj_mem g⁻¹ (H.inv_mem hgH) J)
          have hgp_norm : ‖g.1 p p * star (g.1 q q)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 := by
            have hU := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
            have hnp : ‖g.1 p p‖ = 1 := by
              have hp := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ => (M p p).re) hU
              rw [Matrix.mul_apply, Finset.sum_eq_single p] at hp
              · simp only [Matrix.star_apply, Matrix.one_apply, ↓reduceIte, Complex.one_re] at hp
                have : (g.1 p p * star (g.1 p p)).re = ‖g.1 p p‖ ^ 2 := by
                  rw [Complex.sq_norm, Complex.normSq_apply, RCLike.star_def, Complex.mul_re,
                    Complex.conj_re, Complex.conj_im]; ring
                nlinarith [norm_nonneg (g.1 p p)]
              · intro x _ hxp; simp [h_diag p x hxp.symm]
              · intro h; exact absurd (Finset.mem_univ p) h
            have hnq : ‖g.1 q q‖ = 1 := by
              have hq := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ => (M q q).re) hU
              rw [Matrix.mul_apply, Finset.sum_eq_single q] at hq
              · simp only [Matrix.star_apply, Matrix.one_apply, ↓reduceIte, Complex.one_re] at hq
                have : (g.1 q q * star (g.1 q q)).re = ‖g.1 q q‖ ^ 2 := by
                  rw [Complex.sq_norm, Complex.normSq_apply, RCLike.star_def, Complex.mul_re,
                    Complex.conj_re, Complex.conj_im]; ring
                nlinarith [norm_nonneg (g.1 q q)]
              · intro x _ hxq; simp [h_diag q x hxq.symm]
              · intro h; exact absurd (Finset.mem_univ q) h
            rw [norm_mul, norm_star, hnp, hnq, one_mul]; simp
          let a : SU2 := su2Pair (g.1 p p * star (g.1 q q)) 0 hgp_norm
          have hk_eq : k = su2Embed p q hpq a := diag_comm_swap g h_diag hpq hgp_norm
          have ha1 : a ≠ 1 := by
            intro heq
            have h00 := congrArg (fun M : SU2 => M.1 0 0) heq
            simp only [a, su2Pair, Matrix.of_apply, Matrix.cons_val_zero, OneMemClass.coe_one,
              Matrix.one_apply, ↓reduceIte] at h00
            apply hpp_qq
            have hUq := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
            have hqq_norm : star (g.1 q q) * g.1 q q = 1 := by
              have hqq := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ => M q q) hUq
              rw [Matrix.mul_apply, Finset.sum_eq_single q (fun x _ hxq => by simp [h_diag x q hxq])
                (fun h => absurd (Finset.mem_univ q) h)] at hqq
              simpa [Matrix.star_apply] using hqq
            calc g.1 p p = (g.1 p p * star (g.1 q q)) * g.1 q q := by rw [mul_assoc, hqq_norm, mul_one]
              _ = g.1 q q := by rw [h00, one_mul]
          exact sun_top_of_su2Embed_mem hN3 hH hpq ha1 (hk_eq ▸ hk_mem)
        · push Not at h_diag
          rcases h_diag with ⟨a, b, hab, hgab⟩
          let lam : ℂ := ⟨3 / 5, 4 / 5⟩
          have hlam_norm : star lam * lam = 1 := by
            apply Complex.ext <;> simp [lam, Complex.mul_re, Complex.mul_im] <;> norm_num
          have hlam_norm' : lam * star lam = 1 := by rw [mul_comm]; exact hlam_norm
          let μ : ℂ := (star lam) ^ n
          have hμ_norm : star μ * μ = 1 := by
            simp only [μ, star_pow, star_star]
            rw [← mul_pow, hlam_norm', one_pow]
          have hμ_ne_lam : μ ≠ lam := by
            intro h_eq
            apply three_four_five_pow_ne_one (n + 1) (by omega)
            calc lam ^ (n + 1) = lam * lam ^ n := by rw [← pow_succ']
              _ = μ * lam ^ n := by rw [h_eq]
              _ = (star lam * lam) ^ n := by dsimp [μ]; rw [mul_pow]
              _ = 1 := by rw [hlam_norm, one_pow]
          let diagFn : Fin (n + 1) → ℂ := fun i => if i = a then μ else lam
          let Da : SUN (n + 1) :=
            { val := Matrix.diagonal diagFn
              property := by
                refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
                · rw [show star (Matrix.diagonal diagFn) = Matrix.diagonal (fun i => star (diagFn i))
                    from Matrix.diagonal_conjTranspose _, Matrix.diagonal_mul_diagonal]
                  ext i j
                  by_cases hij : i = j
                  · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
                    by_cases hia : i = a
                    · simpa [diagFn, hia, RCLike.star_def] using hμ_norm
                    · simpa [diagFn, hia, RCLike.star_def] using hlam_norm
                  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
                · rw [Matrix.det_diagonal]
                  have h_rest : ∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase a, diagFn i = lam ^ n := by
                    have h_card : ((Finset.univ : Finset (Fin (n + 1))).erase a).card = n := by
                      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]; omega
                    calc ∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase a, diagFn i
                        = ∏ _ ∈ (Finset.univ : Finset (Fin (n + 1))).erase a, lam := by
                          refine Finset.prod_congr rfl fun i hi => by
                            simp [diagFn, Finset.ne_of_mem_erase hi]
                      _ = lam ^ n := by rw [Finset.prod_const, h_card]
                  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), h_rest]
                  dsimp [diagFn]; simp only [↓reduceIte, μ]
                  rw [← mul_pow, hlam_norm, one_pow] }
          let k : SUN (n + 1) := g * Da * g⁻¹ * Da⁻¹
          have hk_mem : k ∈ H := by
            simpa [k, mul_assoc] using H.mul_mem hgH (hH.conj_mem g⁻¹ (H.inv_mem hgH) Da)
          have hk_ne1 : k ≠ 1 := by
            intro hk1
            have hcomm : g * Da = Da * g := by
              calc g * Da = k * (Da * g) := by dsimp [k]; group
                _ = Da * g := by rw [hk1, one_mul]
            have h_ab := congrArg (fun M : SUN (n + 1) => M.1 a b) hcomm
            simp [Da, diagFn, hab.symm, Matrix.mul_diagonal, Matrix.diagonal_mul] at h_ab
            have hdiff : (lam - μ) * g.1 a b = 0 := by linear_combination h_ab
            rcases mul_eq_zero.mp hdiff with h1 | h2
            · exact hμ_ne_lam (sub_eq_zero.mp h1).symm
            · exact hgab h2
          -- Pick two distinct indices p, q ≠ a
          have hcard_erase : 2 ≤ ((Finset.univ : Finset (Fin (n + 1))).erase a).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]; omega
          obtain ⟨p, hp_mem, q, hq_mem, hpq⟩ :=
            Finset.one_lt_card.mp (by omega : 1 < ((Finset.univ : Finset (Fin (n + 1))).erase a).card)
          have hpa : p ≠ a := Finset.ne_of_mem_erase hp_mem
          have hqa : q ≠ a := Finset.ne_of_mem_erase hq_mem
          let x₀ := (g⁻¹).1 a p
          let x₁ := (g⁻¹).1 a q
          let α0 : ℂ := if x₀ = 0 then 1 else x₁
          let β0 : ℂ := if x₀ = 0 then 0 else -x₀
          have h_orth : x₀ * α0 + x₁ * β0 = 0 := by
            by_cases hx0 : x₀ = 0
            · simp [hx0, α0, β0]
            · simp [hx0, α0, β0]; ring
          let rr : ℝ := Real.sqrt (‖α0‖ ^ 2 + ‖β0‖ ^ 2)
          have hrr_pos : 0 < rr := by
            apply Real.sqrt_pos.mpr
            by_cases hx0 : x₀ = 0
            · simp [hx0, α0, β0]
            · have hβ_pos : 0 < ‖β0‖ ^ 2 := by
                simp only [β0, hx0, ↓reduceIte, norm_neg]
                exact sq_pos_of_pos (norm_pos_iff.mpr hx0)
              linarith [sq_nonneg ‖α0‖]
          have hrr_sq : rr ^ 2 = ‖α0‖ ^ 2 + ‖β0‖ ^ 2 := Real.sq_sqrt (by positivity)
          have hu_norm : ‖α0 / (rr : ℂ)‖ ^ 2 + ‖β0 / (rr : ℂ)‖ ^ 2 = 1 := by
            rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrr_pos,
              div_pow, div_pow, ← add_div, ← hrr_sq, div_self (pow_ne_zero 2 hrr_pos.ne')]
          let uQ := su2Pair (α0 / (rr : ℂ)) (β0 / (rr : ℂ)) hu_norm
          let Q := su2Embed p q hpq uQ
          let k' : SUN (n + 1) := Q⁻¹ * k * Q
          have hk'_mem : k' ∈ H := by simpa [k'] using hH.conj_mem k hk_mem Q⁻¹
          have hk'_ne1 : k' ≠ 1 := fun hc => hk_ne1 (by
            calc k = Q * k' * Q⁻¹ := by dsimp [k']; group
              _ = 1 := by rw [hc, mul_one, mul_inv_cancel])
          -- Show k' fixes e_p, i.e., k'.1 p p = 1:
          have hQp_a : (g⁻¹.1 * Q.1) a p = 0 := by
            rw [Matrix.mul_apply, sum_eq_add_of_support hpq _ (fun t htp htq => by
              simp [Q, su2Embed, su2BlockMat_apply, htp, htq])]
            simp only [Q, uQ, su2Embed, MonoidHom.coe_mk, OneHom.coe_mk, su2BlockMat_apply, su2Pair,
              Matrix.of_apply, ↓reduceIte, hpq.symm, Matrix.cons_val_zero, Matrix.cons_val_one,
              div_eq_mul_inv]
            change x₀ * (α0 * (rr : ℂ)⁻¹) + x₁ * (β0 * (rr : ℂ)⁻¹) = 0
            linear_combination (rr : ℂ)⁻¹ * h_orth
          have hQp_rest : ∀ i : Fin (n + 1), i ≠ p → i ≠ q → Q.1 i p = 0 := fun i hip hiq => by
            simp [Q, su2Embed, su2BlockMat_apply, hip, hiq]
          have hDa_inv_col : ((Da⁻¹ : SUN (n + 1)).1 * Q.1) *ᵥ (fun x => if x = p then 1 else 0) =
              (star lam) • (Q.1 *ᵥ (fun x => if x = p then 1 else 0)) := by
            ext i
            have hDainv : ∀ r c : Fin (n + 1), (Da⁻¹ : SUN (n + 1)).1 r c =
                if r = c then star (diagFn r) else 0 := fun r c => by
              change star ((Da.1) c r) = _
              by_cases hrc : r = c
              · simp [hrc, Da]
              · simp [hrc, Da, Ne.symm hrc]
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply]
            have hs1 : (∑ j : Fin (n + 1), (∑ x : Fin (n + 1), (Da⁻¹ : SUN (n + 1)).1 i x * Q.1 x j) *
                (if j = p then (1 : ℂ) else 0)) =
                ∑ x : Fin (n + 1), (Da⁻¹ : SUN (n + 1)).1 i x * Q.1 x p := by
              rw [Finset.sum_eq_single p (fun j _ hjp => by simp [hjp])
                (fun h => absurd (Finset.mem_univ p) h)]
              simp
            have hs2 : (∑ j : Fin (n + 1), Q.1 i j * (if j = p then (1 : ℂ) else 0)) = Q.1 i p := by
              rw [Finset.sum_eq_single p (fun j _ hjp => by simp [hjp])
                (fun h => absurd (Finset.mem_univ p) h)]
              simp
            rw [hs1, hs2, Finset.sum_eq_single i
              (fun t _ hti => by rw [hDainv i t, ite_eq_right hti.symm, zero_mul])
              (fun h => absurd (Finset.mem_univ i) h)]
            rw [hDainv i i, ite_eq_left rfl]
            by_cases hia : i = a
            · rw [hia, hQp_rest a hpa.symm hqa.symm]; simp
            · simp [diagFn, hia]
          have h_vec_Da : (Da.1 * (g⁻¹.1 * ((Da⁻¹ : SUN (n + 1)).1 * Q.1))) *ᵥ (fun x => if x = p then 1 else 0) =
              (g⁻¹.1 * Q.1) *ᵥ (fun x => if x = p then 1 else 0) := by
            have h_basis : ∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (r : Fin (n + 1)),
                (M *ᵥ (fun x => if x = p then (1 : ℂ) else 0)) r = M r p := fun M r => by
              rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single p
                (fun j _ hjp => by simp [hjp]) (fun h => absurd (Finset.mem_univ p) h)]
              simp
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDa_inv_col, Matrix.mulVec_smul,
              Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            ext i
            rw [h_basis, Pi.smul_apply, smul_eq_mul, h_basis]
            have hDa_i : (Da.1 * (g⁻¹.1 * Q.1)) i p = diagFn i * (g⁻¹.1 * Q.1) i p := by
              change ((Matrix.diagonal diagFn) * (g⁻¹.1 * Q.1)) i p = _
              rw [Matrix.diagonal_mul]
            rw [hDa_i]
            by_cases hia : i = a
            · rw [hia, hQp_a]; simp
            · simp only [diagFn, hia, ↓reduceIte]
              calc star lam * (lam * (g⁻¹.1 * Q.1) i p)
                  = (star lam * lam) * (g⁻¹.1 * Q.1) i p := by ring
                _ = (g⁻¹.1 * Q.1) i p := by rw [hlam_norm, one_mul]
          have hk'_pp : k'.1 p p = 1 := by
            have hvec_k : k'.1 *ᵥ (fun x => if x = p then (1 : ℂ) else 0) =
                fun x => if x = p then (1 : ℂ) else 0 := by
              have hk'_mat : k'.1 = (Q⁻¹.1 * g.1) * (Da.1 * (g⁻¹.1 * ((Da⁻¹ : SUN (n + 1)).1 * Q.1))) := by
                simp only [k', k, Submonoid.coe_mul, mul_assoc]
              rw [hk'_mat, ← Matrix.mulVec_mulVec, h_vec_Da, Matrix.mulVec_mulVec,
                ← Matrix.mul_assoc, ← Submonoid.coe_mul, ← Submonoid.coe_mul,
                mul_assoc Q⁻¹ g g⁻¹, mul_inv_cancel, mul_one, ← Submonoid.coe_mul,
                inv_mul_cancel, Submonoid.coe_one, Matrix.one_mulVec]
            have hp := congrFun hvec_k p
            simp only [Matrix.mulVec, dotProduct] at hp
            rw [Finset.sum_eq_single p (fun j _ hjp => by simp [hjp]) (fun h => absurd (Finset.mem_univ p) h)] at hp
            simpa using hp
          rcases mem_embedDrop_of_diag_one p k' hk'_pp with ⟨k₀, hk₀⟩
          let N_sub := H.comap (embedDrop p)
          have hN_sub_norm : N_sub.Normal := hH.comap (embedDrop p)
          have hk₀_mem : k₀ ∈ N_sub := by simpa [N_sub, ← hk₀] using hk'_mem
          have hk₀_ne1 : k₀ ≠ 1 := fun h => hk'_ne1 (by rw [hk₀, h, map_one])
          rcases ih_N n (Nat.lt_succ_self n) N_sub hN_sub_norm with h_sub_top | ⟨h_sub_cen, _⟩
          · have h0N : 0 < n := by omega
            have h1N : 1 < n := by omega
            let i0 : Fin n := ⟨0, h0N⟩
            let i1 : Fin n := ⟨1, h1N⟩
            have h01 : i0 ≠ i1 := fun h => by
              have hv := congrArg Fin.val h; simp [i0, i1] at hv
            let s0 := su2Pair (-1) 0 (by simp)
            have hs0_mem : su2Embed i0 i1 h01 s0 ∈ N_sub := by rw [h_sub_top]; trivial
            have h_emb : embedDrop p (su2Embed i0 i1 h01 s0) ∈ H := hs0_mem
            rw [embedDrop_su2Embed] at h_emb
            exact sun_top_of_su2Embed_mem hN3 hH _ (a := s0) (fun h => by
              have := congrArg (fun M : SU2 => M.1 0 0) h
              simp [s0, su2Pair] at this
              norm_num at this) h_emb
          · have hk₀_cen := sun_scalar_of_mem_center n k₀ (h_sub_cen hk₀_mem)
            have h0N : 0 < n := by omega
            let i0 : Fin n := ⟨0, h0N⟩
            let z := k₀.1 i0 i0
            have hz_ne1 : z ≠ 1 := by
              intro hz1
              apply hk₀_ne1
              apply Subtype.ext; ext i j
              by_cases hij : i = j
              · subst hij; simp [hk₀_cen.2.1 i i0]; exact hz1
              · simp [hk₀_cen.1 i j hij, hij]
            have hz_norm : ‖star z‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 := by
              have hU := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp k₀.2).1
              have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i0 i0).re) hU
              rw [Matrix.mul_apply, Finset.sum_eq_single i0
                (fun x _ hx0 => by simp [hk₀_cen.1 x i0 hx0])
                (fun h => absurd (Finset.mem_univ _) h)] at h00
              have hns : (star z * z).re = ‖z‖ ^ 2 := by
                rw [Complex.sq_norm, Complex.normSq_apply, RCLike.star_def, Complex.mul_re,
                  Complex.conj_re, Complex.conj_im]; ring
              simp only [Matrix.star_apply, Matrix.one_apply, ↓reduceIte, Complex.one_re] at h00
              have h1 : ‖z‖ ^ 2 = 1 := by change (star z * z).re = 1 at h00; linarith
              simp [h1]
            let J := su2Embed p q hpq (su2Pair 0 1 (by simp))
            let k'' : SUN (n + 1) := k' * J * k'⁻¹ * J⁻¹
            have hk''_mem : k'' ∈ H := by
              simpa [k'', mul_assoc] using H.mul_mem hk'_mem (hH.conj_mem k'⁻¹ (H.inv_mem hk'_mem) J)
            have hk'_diag_p : k'.1 p p = 1 := hk'_pp
            have hk'_diag_off : ∀ r c : Fin (n + 1), r ≠ c → k'.1 r c = 0 := by
              intro r c hrc
              rw [hk₀]
              change (Matrix.reindex (dropSumEquiv p) (dropSumEquiv p)
                (Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 k₀.1)) r c = 0
              simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
              rcases hr : (dropSumEquiv p).symm r with _ | r' <;>
                rcases hc : (dropSumEquiv p).symm c with _ | c' <;>
                simp [Matrix.fromBlocks]
              · exfalso; apply hrc
                exact ((dropSumEquiv p).symm_apply_eq.mp hr).trans
                  ((dropSumEquiv p).symm_apply_eq.mp hc).symm
              · have hne : r' ≠ c' := fun h => hrc (((dropSumEquiv p).symm_apply_eq.mp hr).trans
                  (by rw [h]; exact ((dropSumEquiv p).symm_apply_eq.mp hc).symm))
                exact hk₀_cen.1 r' c' hne
            have hk'_diag_q : k'.1 q q = z := by
              rcases hq_drop : (dropSumEquiv p).symm q with _ | q'
              · exfalso; exact hpq.symm ((dropSumEquiv p).symm_apply_eq.mp hq_drop)
              · have hq_eq : q = p.succAbove q' := (dropSumEquiv p).symm_apply_eq.mp hq_drop
                rw [hk₀, hq_eq, embedDrop_apply_succAbove]
                exact hk₀_cen.2.1 q' i0
            have h_k'p_norm : ‖k'.1 p p * star (k'.1 q q)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 := by
              simpa [hk'_diag_p, hk'_diag_q] using hz_norm
            have hk''_eq : k'' = su2Embed p q hpq (su2Pair (star z) 0 hz_norm) := by
              have hc := diag_comm_swap k' hk'_diag_off hpq h_k'p_norm
              refine hc.trans ?_
              congr 1; apply Subtype.ext
              simp [su2Pair, hk'_diag_p, hk'_diag_q]
            have hz_ne1' : su2Pair (star z) 0 hz_norm ≠ 1 := by
              intro heq
              have h00 := congrArg (fun M : SU2 => M.1 0 0) heq
              simp only [su2Pair, Matrix.of_apply, Matrix.cons_val_zero, OneMemClass.coe_one,
                Matrix.one_apply, ↓reduceIte] at h00
              apply hz_ne1
              have h1 := congrArg star h00
              simpa using h1
            exact sun_top_of_su2Embed_mem hN3 hH hpq hz_ne1' (hk''_eq ▸ hk''_mem)

/-! ============================================================================
    SECTION 6: LIE ALGEBRA `LieSU N`, ANALYTIC LOCAL DIFFEO, AND LIE GROUP MANIFOLD
    ============================================================================ -/

section SUNAnalytic

open scoped Matrix.Norms.Operator

private theorem sun_matrix_exp_entry_hasDerivAt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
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

private theorem sun_matrix_det_exp (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.det (NormedSpace.exp A) = Complex.exp (Matrix.trace A) := by
  let g : ℝ → ℂ := fun t => Matrix.det (NormedSpace.exp (t • A))
  have hg_zero : HasDerivAt g (Matrix.trace A) 0 := by
    have h_entry := sun_matrix_exp_entry_hasDerivAt A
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
                by_contra h_all
                push Not at h_all
                exact hσ (Equiv.ext h_all)
              rcases hσ_ne with ⟨a, ha⟩
              have haj : a ≠ j := fun h => ha (h ▸ hσj)
              exact ⟨a, Finset.mem_erase.mpr ⟨haj, Finset.mem_univ a⟩, ha⟩
            · have hσj2 : σ (σ j) ≠ σ j := fun h => hσj (σ.injective h)
              exact ⟨σ j, Finset.mem_erase.mpr ⟨hσj, Finset.mem_univ (σ j)⟩, hσj2⟩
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
        rw [← Matrix.det_mul, ← Matrix.exp_add_of_commute (t • A) (s • A) ((Commute.refl A).smul_left t |>.smul_right s),
          ← add_smul]
      have h_der : HasDerivAt (fun s : ℝ => g t * g s) (g t * Matrix.trace A) 0 :=
        hg_zero.const_mul (g t)
      have h_shift : HasDerivAt (fun s : ℝ => g (s - t + t)) (g t * Matrix.trace A) t := by
        have h_at : HasDerivAt (fun s => g t * g s) (g t * Matrix.trace A) (t - t) := by
          rw [sub_self]
          exact h_der
        have h_sub : HasDerivAt (fun s : ℝ => s - t) 1 t := by
          simpa using (hasDerivAt_id t).sub_const t
        have h_c : HasDerivAt ((fun s => g t * g s) ∘ fun s => s - t)
            ((1 : ℝ) • (g t * Matrix.trace A)) t :=
          HasDerivAt.scomp (h := fun s : ℝ => s - t) t h_at h_sub
        have h_s0 : HasDerivAt (fun s : ℝ => g t * g (s - t)) (g t * Matrix.trace A) t := by
          rw [one_smul] at h_c
          exact h_c
        have h_eq : (fun s : ℝ => g t * g (s - t)) = fun s : ℝ => g (s - t + t) := by
          ext s; rw [← h_mul (s - t), add_comm t (s - t)]
        rw [h_eq] at h_s0
        exact h_s0
      simpa using h_shift
    have h_exp_t : HasDerivAt (fun s : ℝ => Complex.exp (-(s : ℂ) * Matrix.trace A))
        (Complex.exp (-(t : ℂ) * Matrix.trace A) * (-Matrix.trace A)) t := by
      have h_lin : HasDerivAt (fun s : ℝ => -(s : ℂ) * Matrix.trace A) (-Matrix.trace A) t := by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        simpa using (h1.neg.mul_const (Matrix.trace A))
      exact h_lin.cexp
    have h_mul := hg_t.mul h_exp_t
    exact h_mul.congr_deriv (by ring)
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

/-- Lie exponential `exp : LieSU N → SUN N`. -/
def sunExp (N : ℕ) (X : LieSU N) : SUN N where
  val := NormedSpace.exp X.1
  property := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · change NormedSpace.exp X.1 * (NormedSpace.exp X.1)ᴴ = 1
      have h_ct : (NormedSpace.exp X.1)ᴴ = NormedSpace.exp X.1ᴴ :=
        (Matrix.exp_conjTranspose X.1).symm
      have hX_ct : X.1ᴴ = -X.1 := X.2.1
      have h_exp_neg : NormedSpace.exp X.1 * NormedSpace.exp (-X.1) = 1 := by
        have h_add : NormedSpace.exp (X.1 + -X.1) =
            NormedSpace.exp X.1 * NormedSpace.exp (-X.1) :=
          NormedSpace.exp_add_of_commute (Commute.refl X.1).neg_right
        rw [← h_add, add_neg_cancel, NormedSpace.exp_zero]
      rw [h_ct, hX_ct, h_exp_neg]
    · rw [sun_matrix_det_exp, X.2.2, Complex.exp_zero]

theorem sunExp_zero (N : ℕ) : sunExp N 0 = 1 := by
  apply Subtype.ext
  simp [sunExp, NormedSpace.exp_zero]

theorem sunExp_add_of_commute (N : ℕ) (X Y : LieSU N) (h : ⁅X, Y⁆ = 0) :
    sunExp N (X + Y) = sunExp N X * sunExp N Y := by
  apply Subtype.ext
  have h_comm : Commute X.1 Y.1 := by
    have h1 : X.1 * Y.1 - Y.1 * X.1 = 0 := congrArg Subtype.val h
    exact sub_eq_zero.mp h1
  simp only [sunExp, Submodule.coe_add, Submonoid.coe_mul]
  exact NormedSpace.exp_add_of_commute h_comm

theorem sunExp_smul_add (N : ℕ) (X : LieSU N) (s t : ℝ) :
    sunExp N ((s + t) • X) = sunExp N (s • X) * sunExp N (t • X) := by
  rw [add_smul]
  apply sunExp_add_of_commute
  apply Subtype.ext
  change (s • X.1) * (t • X.1) - (t • X.1) * (s • X.1) = 0
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm s t, sub_self]

theorem sunExp_continuous (N : ℕ) : Continuous (sunExp N) :=
  Continuous.subtype_mk (NormedSpace.exp_continuous.comp continuous_subtype_val) _

theorem sunExp_adjoint_conj (N : ℕ) (g : SUN N) (X : LieSU N) :
    sunExp N (sunAdjoint N g X) = g * sunExp N X * g⁻¹ := by
  apply Subtype.ext
  have hg_inv : (g⁻¹ : SUN N).1 = star g.1 := rfl
  simp only [sunExp, sunAdjoint, Submonoid.coe_mul, hg_inv]
  let u : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
    ⟨g.1, star g.1, Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1,
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1⟩
  exact NormedSpace.exp_units_conj u X.1

def sunAdjointLin (N : ℕ) (g : SUN N) : LieSU N →ₗ[ℝ] LieSU N where
  toFun := sunAdjoint N g
  map_add' X Y := by
    apply Subtype.ext
    change g.1 * (X.1 + Y.1) * star g.1 = g.1 * X.1 * star g.1 + g.1 * Y.1 * star g.1
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by
    apply Subtype.ext
    change g.1 * (r • X.1) * star g.1 = r • (g.1 * X.1 * star g.1)
    simp only [Matrix.mul_smul, Matrix.smul_mul]

theorem sunAdjoint_one (N : ℕ) (X : LieSU N) : sunAdjoint N 1 X = X := by
  apply Subtype.ext
  simp [sunAdjoint]

theorem sunAdjointLin_one (N : ℕ) : sunAdjointLin N 1 = LinearMap.id := by
  ext X : 1
  exact sunAdjoint_one N X

theorem sunAdjoint_mul (N : ℕ) (g h : SUN N) (X : LieSU N) :
    sunAdjoint N (g * h) X = sunAdjoint N g (sunAdjoint N h X) := by
  apply Subtype.ext
  change (g.1 * h.1) * X.1 * star (g.1 * h.1) =
    g.1 * (h.1 * X.1 * star h.1) * star g.1
  rw [star_mul]
  simp only [Matrix.mul_assoc]

theorem sunAdjoint_bracket (N : ℕ) (g : SUN N) (X Y : LieSU N) :
    sunAdjoint N g ⁅X, Y⁆ = ⁅sunAdjoint N g X, sunAdjoint N g Y⁆ := by
  apply Subtype.ext
  have hg_u : star g.1 * g.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  change g.1 * (X.1 * Y.1 - Y.1 * X.1) * star g.1 =
    (g.1 * X.1 * star g.1) * (g.1 * Y.1 * star g.1) -
      (g.1 * Y.1 * star g.1) * (g.1 * X.1 * star g.1)
  have h1 : (g.1 * X.1 * star g.1) * (g.1 * Y.1 * star g.1) = g.1 * (X.1 * Y.1) * star g.1 := by
    calc (g.1 * X.1 * star g.1) * (g.1 * Y.1 * star g.1)
        = g.1 * X.1 * (star g.1 * g.1) * Y.1 * star g.1 := by simp only [Matrix.mul_assoc]
      _ = g.1 * (X.1 * Y.1) * star g.1 := by rw [hg_u, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h2 : (g.1 * Y.1 * star g.1) * (g.1 * X.1 * star g.1) = g.1 * (Y.1 * X.1) * star g.1 := by
    calc (g.1 * Y.1 * star g.1) * (g.1 * X.1 * star g.1)
        = g.1 * Y.1 * (star g.1 * g.1) * X.1 * star g.1 := by simp only [Matrix.mul_assoc]
      _ = g.1 * (Y.1 * X.1) * star g.1 := by rw [hg_u, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul]

private theorem sunAdjoint_exp_entry_hasDerivAt {N : ℕ} (A X : LieSU N) (i j : Fin N) :
    HasDerivAt (fun t : ℝ => (sunAdjoint N (sunExp N (t • A)) X).1 i j)
      ((A.1 * X.1 - X.1 * A.1) i j) 0 := by
  let : NormedCommRing ℂ := Complex.instNormedField.toNormedCommRing
  have h_exp : ∀ a b : Fin N,
      HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • A.1)) a b) (A.1 a b) 0 :=
    sun_matrix_exp_entry_hasDerivAt A.1
  have h_star : ∀ a b : Fin N,
      HasDerivAt (fun t : ℝ => (star (NormedSpace.exp (t • A.1))) a b) ((-A.1) a b) 0 := fun a b => by
    have h_eq : (fun t : ℝ => (star (NormedSpace.exp (t • A.1))) a b) =
        (fun t : ℝ => (NormedSpace.exp (t • (-A.1))) a b) := by
      ext t
      have h_ct : (NormedSpace.exp (t • A.1))ᴴ = NormedSpace.exp (t • A.1)ᴴ :=
        (Matrix.exp_conjTranspose (t • A.1)).symm
      have hA_ct : A.1ᴴ = -A.1 := A.2.1
      change (NormedSpace.exp (t • A.1))ᴴ a b = (NormedSpace.exp (t • (-A.1))) a b
      rw [h_ct, Matrix.conjTranspose_smul, star_trivial, hA_ct, smul_neg]
    rw [h_eq]
    exact sun_matrix_exp_entry_hasDerivAt (-A.1) a b
  simp only [sunAdjoint, sunExp, SetLike.val_smul, Matrix.mul_apply, Matrix.sub_apply]
  have h_sum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun k _ =>
    ((HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun l _ =>
      (h_exp i l).mul_const (X.1 l k)).mul (h_star k j))
  refine h_sum.congr_deriv ?_
  simp only [zero_smul, NormedSpace.exp_zero, star_one, Matrix.neg_apply,
    Finset.sum_add_distrib]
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

theorem sun_hasDerivAt_adjoint_exp (N : ℕ) (X Y : LieSU N) :
    HasDerivAt (fun t : ℝ => sunAdjoint N (sunExp N (t • X)) Y) ⁅X, Y⁆ 0 := by
  let valL : LieSU N →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    { toLinearMap := (LieSU N).subtype
      cont := continuous_subtype_val }
  have h_mat : HasDerivAt (fun t : ℝ => valL (sunAdjoint N (sunExp N (t • X)) Y))
      (valL ⁅X, Y⁆) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
      sunAdjoint_exp_entry_hasDerivAt X Y i j
  have h_otvs : (fun p : ℝ × ℝ =>
      valL (sunAdjoint N (sunExp N (p.1 • X)) Y - sunAdjoint N (sunExp N (p.2 • X)) Y -
        (ContinuousLinearMap.toSpanSingleton ℝ (⁅X, Y⁆ : LieSU N)) (p.1 - p.2)))
      =o[ℝ; nhds 0 ×ˢ pure 0] (fun p => p.1 - p.2) := by
    simpa [valL] using h_mat.isLittleOTVS
  exact ⟨(valL.isThetaTVS_comp Topology.IsInducing.subtypeVal).symm.isBigOTVS.trans_isLittleOTVS h_otvs⟩

private noncomputable def sunProj (N : ℕ) [Fact (2 ≤ N)] :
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
              have h1N : star (1 / (N : ℂ)) = (1 / (N : ℂ)) := by
                simp
              rw [h1N]
              ring
            rw [h_conj]
            simp only [neg_smul]
            abel
          have hB_tr : Matrix.trace B = 0 := by
            simp only [B, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
              Fintype.card_fin, smul_eq_mul]
            field_simp [hNc]
            ring
          exact ⟨hB_skew, hB_tr⟩⟩
      map_add' := fun X Y => by
        apply Subtype.ext
        change (1 / 2 : ℝ) • (X + Y - star (X + Y)) -
          ((1 / (N : ℂ)) * Matrix.trace ((1 / 2 : ℝ) • (X + Y - star (X + Y)))) • 1 =
          ((1 / 2 : ℝ) • (X - star X) -
            ((1 / (N : ℂ)) * Matrix.trace ((1 / 2 : ℝ) • (X - star X))) • 1) +
          ((1 / 2 : ℝ) • (Y - star Y) -
            ((1 / (N : ℂ)) * Matrix.trace ((1 / 2 : ℝ) • (Y - star Y))) • 1)
        ext i j
        simp [star_add, Matrix.trace_add]
        ring
      map_smul' := fun c X => by
        apply Subtype.ext
        change (1 / 2 : ℝ) • (c • X - star (c • X)) -
          ((1 / (N : ℂ)) * Matrix.trace ((1 / 2 : ℝ) • (c • X - star (c • X)))) • 1 =
          c • ((1 / 2 : ℝ) • (X - star X) -
            ((1 / (N : ℂ)) * Matrix.trace ((1 / 2 : ℝ) • (X - star X))) • 1)
        ext i j
        simp [star_smul, Matrix.trace_smul, Complex.real_smul]
        ring }
  { toLinearMap := toLie
    cont := toLie.continuous_of_finiteDimensional }

private theorem sunProj_coe {N : ℕ} [Fact (2 ≤ N)] (X : LieSU N) : sunProj N X.1 = X := by
  apply Subtype.ext
  change (1 / 2 : ℝ) • (X.1 - star X.1) -
    ((1 / (N : ℂ)) * Matrix.trace ((1 / 2 : ℝ) • (X.1 - star X.1))) • 1 = X.1
  have hskew : star X.1 = -X.1 := X.2.1
  have htr : Matrix.trace X.1 = 0 := X.2.2
  rw [hskew, sub_neg_eq_add, ← two_smul ℝ X.1, smul_smul]
  norm_num
  simp [htr]

private theorem sunExp_analytic_local_homeomorph (N : ℕ) [Fact (2 ≤ N)] :
    ∃ (log : SUN N → LieSU N) (U : Set (LieSU N)) (V : Set (SUN N))
      (V₀ : Set (Matrix (Fin N) (Fin N) ℂ))
      (φ : OpenPartialHomeomorph (Matrix (Fin N) (Fin N) ℂ) (Matrix (Fin N) (Fin N) ℂ)),
      IsOpen U ∧ (0 : LieSU N) ∈ U ∧ IsOpen V ∧ (1 : SUN N) ∈ V ∧
      IsOpen V₀ ∧ (1 : Matrix (Fin N) (Fin N) ℂ) ∈ V₀ ∧
      (∀ g : SUN N, g ∈ V → g.1 ∈ V₀) ∧
      Set.BijOn (sunExp N) U V ∧ ContinuousOn log V ∧
      (∀ x ∈ U, log (sunExp N x) = x) ∧ (∀ g ∈ V, sunExp N (log g) = g) ∧
      (∀ g : SUN N, g ∈ V → g.1 ∈ φ.target ∧ log g = sunProj N (φ.symm g.1)) ∧
      (∀ X : LieSU N, X ∈ U → X.1 ∈ φ.source ∧ φ X.1 = NormedSpace.exp X.1) ∧
      ContDiffOn ℝ ω (fun y => φ.symm y) V₀ ∧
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
  have h0_src : (0 : M) ∈ φ.source := h_contDiff0.mem_toOpenPartialHomeomorph_source h_deriv0 (by simp)
  have h_symm_at_1 : ContDiffAt ℝ ω (φ.symm) 1 := by
    have h1_eq : φ 0 = 1 := by rw [hφ_coe 0]; exact NormedSpace.exp_zero
    rw [← h1_eq]
    refine φ.contDiffAt_symm (f₀' := ContinuousLinearEquiv.refl ℝ M) (φ.map_source h0_src) ?_ ?_
    · rw [φ.left_inv h0_src]
      have h_eq : ∀ᶠ x in nhds (0 : M), φ x = NormedSpace.exp x :=
        Filter.Eventually.of_forall hφ_coe
      exact h_deriv0.congr_of_eventuallyEq h_eq
    · rw [φ.left_inv h0_src]
      have h_eq : ∀ᶠ x in nhds (0 : M), φ x = NormedSpace.exp x :=
        Filter.Eventually.of_forall hφ_coe
      exact h_contDiff0.congr_of_eventuallyEq h_eq
  obtain ⟨W_symm, hW_symm_nhds, hW_symm_cont⟩ := h_symm_at_1.contDiffOn le_rfl (by simp)
  have h_tr_cont : Continuous (fun X : M => ‖Matrix.trace X‖) := by
    let trL : M →ₗ[ℝ] ℂ :=
      { toFun := Matrix.trace
        map_add' := Matrix.trace_add
        map_smul' := fun c X => by
          simp only [Matrix.trace, Matrix.diag, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => Complex.real_smul }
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
  have h_exp_cont : Continuous (NormedSpace.exp : M → M) :=
    ((contDiff_iff_contDiffAt (n := ω)).mpr fun x =>
      (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt).continuous
  let U₀ : Set M := φ.source ∩ (star ⁻¹' φ.source) ∩ (Neg.neg ⁻¹' φ.source) ∩ B_tr ∩
    (NormedSpace.exp ⁻¹' interior W_symm)
  have hU₀_open : IsOpen U₀ :=
    (((φ.open_source.inter (φ.open_source.preimage h_star_cont)).inter
      (φ.open_source.preimage continuous_neg)).inter hB_open).inter
      (isOpen_interior.preimage h_exp_cont)
  have h1_intW : (1 : M) ∈ interior W_symm := mem_interior_iff_mem_nhds.mpr hW_symm_nhds
  have h0U₀ : (0 : M) ∈ U₀ := by
    refine ⟨⟨⟨⟨h0_src, ?_⟩, ?_⟩, h0B⟩, ?_⟩
    · change star (0 : M) ∈ φ.source; rw [star_zero]; exact h0_src
    · change -(0 : M) ∈ φ.source; rw [neg_zero]; exact h0_src
    · change NormedSpace.exp (0 : M) ∈ interior W_symm; rw [NormedSpace.exp_zero]; exact h1_intW
  let V₀ : Set M := φ.target ∩ (φ.symm ⁻¹' U₀) ∩ interior W_symm
  have hV₀_open : IsOpen V₀ :=
    (φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hU₀_open).inter isOpen_interior
  have h1V₀ : (1 : M) ∈ V₀ := by
    have h1_eq : (1 : M) = φ 0 := by
      rw [hφ_coe 0]; exact NormedSpace.exp_zero.symm
    refine ⟨⟨?_, ?_⟩, h1_intW⟩
    · rw [h1_eq]; exact φ.map_source h0_src
    · rw [Set.mem_preimage, h1_eq, φ.left_inv h0_src]; exact h0U₀
  let U : Set (LieSU N) := Subtype.val ⁻¹' U₀
  let V : Set (SUN N) := Subtype.val ⁻¹' V₀
  have h_symm_mem : ∀ g : SUN N, g.1 ∈ V₀ →
      φ.symm g.1 ∈ LieSU N ∧ NormedSpace.exp (φ.symm g.1) = g.1 := fun g hg => by
    have hg_tgt : g.1 ∈ φ.target := hg.1.1
    have hX₁_U₀ : φ.symm g.1 ∈ U₀ := hg.1.2
    let X₁ := φ.symm g.1
    have h_exp_X₁ : NormedSpace.exp X₁ = g.1 := by
      rw [← hφ_coe X₁]
      exact φ.right_inv hg_tgt
    have h_skew : star X₁ = -X₁ := by
      have h_exp_star : NormedSpace.exp (star X₁) = NormedSpace.exp (-X₁) := by
        have h_star_exp : NormedSpace.exp (star X₁) = star (NormedSpace.exp X₁) := by
          change NormedSpace.exp X₁ᴴ = (NormedSpace.exp X₁)ᴴ
          exact Matrix.exp_conjTranspose X₁
        rw [h_star_exp, h_exp_X₁]
        have hg_u : g.1 * star g.1 = 1 :=
          Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
        have h_inv : NormedSpace.exp (-X₁) * NormedSpace.exp X₁ = 1 := by
          rw [← Matrix.exp_add_of_commute (-X₁) X₁ ((Commute.refl X₁).neg_left), neg_add_cancel,
            NormedSpace.exp_zero]
        rw [h_exp_X₁] at h_inv
        calc star g.1 = 1 * star g.1 := (Matrix.one_mul _).symm
          _ = (NormedSpace.exp (-X₁) * g.1) * star g.1 := by rw [h_inv]
          _ = NormedSpace.exp (-X₁) * (g.1 * star g.1) := Matrix.mul_assoc _ _ _
          _ = NormedSpace.exp (-X₁) := by rw [hg_u, Matrix.mul_one]
      exact φ.injOn hX₁_U₀.1.1.1.2 hX₁_U₀.1.1.2 (by
        rw [hφ_coe (star X₁), hφ_coe (-X₁)]
        exact h_exp_star)
    have h_tr0 : Matrix.trace X₁ = 0 := by
      have h_det : Complex.exp (Matrix.trace X₁) = 1 := by
        rw [← sun_matrix_det_exp, h_exp_X₁]
        exact (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h_det
      have h_lt : ‖Matrix.trace X₁‖ < 2 * Real.pi := hX₁_U₀.1.2
      rw [hn] at h_lt
      have hn0 : n = 0 := by
        have h_norm_eq : ‖(n : ℂ) * (2 * ↑Real.pi * Complex.I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
          simp [abs_of_pos Real.pi_pos]
        rw [h_norm_eq] at h_lt
        have h_abs : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos]
        have h_int : |n| < 1 := by exact_mod_cast h_abs
        exact Int.abs_lt_one_iff.mp h_int
      simp [hn, hn0]
    exact ⟨⟨h_skew, h_tr0⟩, h_exp_X₁⟩
  let log : SUN N → LieSU N := fun g => sunProj N (φ.symm g.1)
  refine ⟨log, U, V, interior W_symm, φ, hU₀_open.preimage continuous_subtype_val, h0U₀,
    hV₀_open.preimage continuous_subtype_val, h1V₀, isOpen_interior, h1_intW,
    (fun g hg => hg.2), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro X hX
      have hX_src : X.1 ∈ φ.source := hX.1.1.1.1
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change NormedSpace.exp X.1 ∈ φ.target
        rw [← hφ_coe X.1]; exact φ.map_source hX_src
      · change φ.symm (NormedSpace.exp X.1) ∈ U₀
        rw [← hφ_coe X.1, φ.left_inv hX_src]
        exact hX
      · exact hX.2
    · intro X hX Y hY hXY
      apply Subtype.ext
      have hX_src : X.1 ∈ φ.source := hX.1.1.1.1
      have hY_src : Y.1 ∈ φ.source := hY.1.1.1.1
      have h_eq : φ X.1 = φ Y.1 := by
        rw [hφ_coe X.1, hφ_coe Y.1]
        exact congrArg Subtype.val hXY
      exact φ.injOn hX_src hY_src h_eq
    · intro g hg
      obtain ⟨h_lie, h_exp⟩ := h_symm_mem g hg
      exact ⟨⟨φ.symm g.1, h_lie⟩, hg.1.2, Subtype.ext h_exp⟩
  · have h_sub_tgt : Subtype.val '' V ⊆ φ.target := by
      rintro _ ⟨g, hg, rfl⟩
      exact hg.1.1
    exact (sunProj N).continuous.comp_continuousOn
      ((φ.continuousOn_symm.mono h_sub_tgt).comp continuous_subtype_val.continuousOn
        (fun g hg => ⟨g, hg, rfl⟩))
  · intro X hX
    have hX_src : X.1 ∈ φ.source := hX.1.1.1.1
    change sunProj N (φ.symm (NormedSpace.exp X.1)) = X
    rw [← hφ_coe X.1, φ.left_inv hX_src]
    exact sunProj_coe X
  · intro g hg
    obtain ⟨h_lie, h_exp⟩ := h_symm_mem g hg
    apply Subtype.ext
    change NormedSpace.exp (sunProj N (φ.symm g.1)).1 = g.1
    have h_eq : sunProj N (φ.symm g.1) = ⟨φ.symm g.1, h_lie⟩ := sunProj_coe ⟨φ.symm g.1, h_lie⟩
    rw [h_eq]
    exact h_exp
  · intro g hg
    exact ⟨hg.1.1, rfl⟩
  · intro X hX
    exact ⟨hX.1.1.1.1, hφ_coe X.1⟩
  · exact hW_symm_cont.mono interior_subset
  · intro x hx O hO hxO
    have hUO_open : IsOpen (U ∩ O) := (hU₀_open.preimage continuous_subtype_val).inter hO
    obtain ⟨O₀, hO₀_open, hO₀_eq⟩ := isOpen_induced_iff.mp hUO_open
    let W : Set (SUN N) := V ∩ {g : SUN N | φ.symm g.1 ∈ O₀}
    have hW_open : IsOpen W := by
      have h_eq_set : V₀ ∩ φ.symm ⁻¹' O₀ = V₀ ∩ (φ.target ∩ φ.symm ⁻¹' O₀) := by
        ext y; exact ⟨fun ⟨hyV, hyO⟩ => ⟨hyV, hyV.1.1, hyO⟩, fun ⟨hyV, _, hyO⟩ => ⟨hyV, hyO⟩⟩
      have h_open_M : IsOpen (V₀ ∩ φ.symm ⁻¹' O₀) := by
        rw [h_eq_set]
        exact hV₀_open.inter (φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hO₀_open)
      exact h_open_M.preimage continuous_subtype_val
    have hx_W : sunExp N x ∈ W := by
      have hx_src : x.1 ∈ φ.source := hx.1.1.1.1
      have hx_UO : x ∈ U ∩ O := ⟨hx, hxO⟩
      rw [← hO₀_eq] at hx_UO
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · change NormedSpace.exp x.1 ∈ φ.target
        rw [← hφ_coe x.1]; exact φ.map_source hx_src
      · change φ.symm (NormedSpace.exp x.1) ∈ U₀
        rw [← hφ_coe x.1, φ.left_inv hx_src]
        exact hx
      · exact hx.2
      · change φ.symm (NormedSpace.exp x.1) ∈ O₀
        rw [← hφ_coe x.1, φ.left_inv hx_src]
        exact hx_UO
    have hW_sub : W ⊆ sunExp N '' (U ∩ O) := by
      intro g ⟨hgV, hgO⟩
      obtain ⟨h_lie, h_exp⟩ := h_symm_mem g hgV
      let X : LieSU N := ⟨φ.symm g.1, h_lie⟩
      have hX_UO : X ∈ U ∩ O := by rw [← hO₀_eq]; exact hgO
      exact ⟨X, hX_UO, Subtype.ext h_exp⟩
    exact mem_nhds_iff.mpr ⟨W, hW_sub, hW_open, hx_W⟩

theorem sun_lieSU_finrank_gt_one (N : ℕ) [Fact (2 ≤ N)] :
    1 < Module.finrank ℝ (LieSU N) := by
  have hN : 2 ≤ N := Fact.out
  have h0N : 0 < N := by omega
  have h1N : 1 < N := by omega
  let i0 : Fin N := ⟨0, h0N⟩
  let i1 : Fin N := ⟨1, h1N⟩
  have h01 : i0 ≠ i1 := fun h => by
    have hv := congrArg Fin.val h
    simp [i0, i1] at hv
  let X1 : LieSU N :=
    ⟨Matrix.of fun r c => if r = i0 ∧ c = i1 then 1 else if r = i1 ∧ c = i0 then -1 else 0, by
      refine ⟨?_, ?_⟩
      · ext r c
        change star _ = -_
        by_cases hr0 : r = i0 <;> by_cases hr1 : r = i1 <;>
          by_cases hc0 : c = i0 <;> by_cases hc1 : c = i1 <;>
          simp [hr0, hr1, hc0, hc1, h01, h01.symm]
      · simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk0 : k = i0 <;> simp [hk0, h01]⟩
  let X2 : LieSU N :=
    ⟨Matrix.of fun r c => if r = i0 ∧ c = i0 then Complex.I else if r = i1 ∧ c = i1 then -Complex.I else 0, by
      refine ⟨?_, ?_⟩
      · ext r c
        change star _ = -_
        by_cases hr0 : r = i0 <;> by_cases hr1 : r = i1 <;>
          by_cases hc0 : c = i0 <;> by_cases hc1 : c = i1 <;>
          simp [hr0, hr1, hc0, hc1, h01, h01.symm, Complex.conj_I]
      · simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
        rw [Fintype.sum_eq_add i0 i1 h01]
        · simp [h01.symm]
        · intro k hk; simp [hk.1, hk.2]⟩
  let v : Fin 2 → LieSU N := ![X1, X2]
  have hv_ind : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h01_e := congrArg (fun M : LieSU N => M.1 i0 i1) hc
    have h00_e := congrArg (fun M : LieSU N => M.1 i0 i0) hc
    simp only [Fin.sum_univ_two, SetLike.val_smul, Submodule.coe_add, Submodule.coe_zero,
      Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.real_smul] at h01_e h00_e
    simp only [X1, X2, Matrix.of_apply, h01, h01.symm, and_self, and_false, and_true,
      ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at h01_e h00_e
    fin_cases i
    · exact Complex.ofReal_inj.mp h01_e
    · exact Complex.ofReal_inj.mp ((mul_eq_zero.mp h00_e).resolve_right Complex.I_ne_zero)
  have h2 : 2 ≤ Module.finrank ℝ (LieSU N) := by
    simpa [Fintype.card_fin] using hv_ind.fintype_card_le_finrank
  omega

theorem sun_has_lie_algebra (N : ℕ) [Fact (2 ≤ N)] :
    ∃ (Lie : Type) (_ : LieRing Lie) (_ : LieAlgebra ℝ Lie) (_ : FiniteDimensional ℝ Lie)
      (_ : NormedAddCommGroup Lie) (_ : NormedSpace ℝ Lie) (_ : ContinuousSMul ℝ Lie)
      (adjoint_action : SUN N → Lie →ₗ[ℝ] Lie)
      (exp : Lie → SUN N) (log : SUN N → Lie),
      1 < Module.finrank ℝ Lie ∧
      Continuous exp ∧ exp 0 = 1 ∧
      (∀ (x : Lie) (s t : ℝ), exp ((s + t) • x) = exp (s • x) * exp (t • x)) ∧
      adjoint_action 1 = LinearMap.id ∧
      (∀ (g h : SUN N) (X : Lie), adjoint_action (g * h) X = adjoint_action g (adjoint_action h X)) ∧
      (∀ (g : SUN N) (X Y : Lie), adjoint_action g ⁅X, Y⁆ = ⁅adjoint_action g X, adjoint_action g Y⁆) ∧
      (∀ (g : SUN N) (X : Lie), exp (adjoint_action g X) = g * exp X * g⁻¹) ∧
      (∀ X Y : Lie, HasDerivAt (fun t : ℝ => adjoint_action (exp (t • X)) Y) ⁅X, Y⁆ 0) ∧
      ∃ (U : Set Lie) (V : Set (SUN N)),
        IsOpen U ∧ (0 : Lie) ∈ U ∧ IsOpen V ∧ (1 : SUN N) ∈ V ∧
        Set.BijOn exp U V ∧ ContinuousOn log V ∧
        (∀ x ∈ U, log (exp x) = x) ∧ (∀ g ∈ V, exp (log g) = g) ∧
        ∀ ⦃x⦄, x ∈ U → ∀ ⦃O : Set Lie⦄, IsOpen O → x ∈ O →
          exp '' (U ∩ O) ∈ nhds (exp x) := by
  obtain ⟨log, U, V, _, _, hU_open, h0U, hV_open, h1V, _, _, _, hBij, h_log_cont, h_left, h_right,
    _, _, _, h_open_img⟩ := sunExp_analytic_local_homeomorph N
  exact ⟨LieSU N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, sunAdjointLin N, sunExp N, log, sun_lieSU_finrank_gt_one N,
    sunExp_continuous N, sunExp_zero N, sunExp_smul_add N, sunAdjointLin_one N, sunAdjoint_mul N,
    sunAdjoint_bracket N, sunExp_adjoint_conj N, sun_hasDerivAt_adjoint_exp N,
    U, V, hU_open, h0U, hV_open, h1V, hBij, h_log_cont, h_left, h_right, h_open_img⟩

set_option maxHeartbeats 600000 in
theorem sun_admits_lie_group (N : ℕ) [Fact (2 ≤ N)] :
    AdmitsLieGroupStructure (SUN N) := by
  classical
  obtain ⟨log, U, V, V₀, φ, hU_open, h0U, hV_open, h1V, hV₀_open, h1V₀, hV_sub, hBij,
    h_log_cont, h_left, h_right, h_log_eq, h_exp_eq, h_symm_cont, _⟩ :=
    sunExp_analytic_local_homeomorph N
  let m := Module.finrank ℝ (LieSU N)
  let b := Module.finBasis ℝ (LieSU N)
  let e_lin : LieSU N ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    b.equivFun.trans (EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearEquiv
  let e : LieSU N ≃L[ℝ] EuclideanSpace ℝ (Fin m) := e_lin.toContinuousLinearEquiv
  let chart1 : OpenPartialHomeomorph (SUN N) (EuclideanSpace ℝ (Fin m)) :=
    { toFun := fun g => e (log g)
      invFun := fun v => sunExp N (e.symm v)
      source := V
      target := e '' U
      map_source' := fun g hg => ⟨log g, by
        obtain ⟨X, hXU, hXg⟩ := hBij.surjOn hg
        rw [← hXg, h_left X hXU]; exact hXU, rfl⟩
      map_target' := fun v hv => by
        obtain ⟨X, hXU, rfl⟩ := hv
        rw [e.symm_apply_apply]
        exact hBij.mapsTo hXU
      left_inv' := fun g hg => by
        rw [e.symm_apply_apply]
        exact h_right g hg
      right_inv' := fun v hv => by
        obtain ⟨X, hXU, rfl⟩ := hv
        rw [e.symm_apply_apply, h_left X hXU]
      open_source := hV_open
      open_target := by
        rw [ContinuousLinearEquiv.image_eq_preimage_symm]
        exact hU_open.preimage e.symm.continuous
      continuousOn_toFun := e.continuous.comp_continuousOn h_log_cont
      continuousOn_invFun := (sunExp_continuous N).continuousOn.comp e.symm.continuous.continuousOn
        (fun _ _ => Set.mem_univ _) }
  let chartAtFun : SUN N → OpenPartialHomeomorph (SUN N) (EuclideanSpace ℝ (Fin m)) :=
    fun g₀ => (Homeomorph.mulLeft g₀⁻¹).transOpenPartialHomeomorph chart1
  have h_chart_apply : ∀ g₀ g : SUN N, (chartAtFun g₀) g = e (log (g₀⁻¹ * g)) := fun _ _ => rfl
  have h_chart_symm : ∀ g₀ v, (chartAtFun g₀).symm v = g₀ * sunExp N (e.symm v) :=
    fun g₀ v => by
      change (Homeomorph.mulLeft g₀⁻¹).symm (sunExp N (e.symm v)) = g₀ * sunExp N (e.symm v)
      rw [Homeomorph.mulLeft_symm, inv_inv]
      rfl
  let charted : ChartedSpace (EuclideanSpace ℝ (Fin m)) (SUN N) :=
    { atlas := Set.range chartAtFun
      chartAt := chartAtFun
      mem_chart_source := fun g₀ => by
        change g₀⁻¹ * g₀ ∈ V
        rw [inv_mul_cancel]
        exact h1V
      chart_mem_atlas := fun g₀ => ⟨g₀, rfl⟩ }
  let M := Matrix (Fin N) (Fin N) ℂ
  let valL : LieSU N →L[ℝ] M :=
    { toLinearMap := (LieSU N).subtype
      cont := continuous_subtype_val }
  let projE : M →L[ℝ] EuclideanSpace ℝ (Fin m) := e.toContinuousLinearMap.comp (sunProj N)
  have h_exp_contDiff : ContDiff ℝ ω (NormedSpace.exp : M → M) :=
    contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic x).contDiffAt
  have h_chart_trans : ∀ (g₀ g₁ : SUN N) (v : EuclideanSpace ℝ (Fin m)),
      v ∈ ((chartAtFun g₀).symm.trans (chartAtFun g₁)).source →
      ContDiffAt ℝ ω (fun w => chartAtFun g₁ ((chartAtFun g₀).symm w)) v := by
    intro g₀ g₁ v hv
    have hv_open : IsOpen ((chartAtFun g₀).symm.trans (chartAtFun g₁)).source :=
      ((chartAtFun g₀).symm.trans (chartAtFun g₁)).open_source
    let f_inner : EuclideanSpace ℝ (Fin m) → M := fun w =>
      star g₁.1 * (g₀.1 * NormedSpace.exp (valL (e.symm w)))
    have hf_inner : ContDiff ℝ ω f_inner := by
      have h_exp_w : ContDiff ℝ ω (fun w => NormedSpace.exp (valL (e.symm w))) :=
        h_exp_contDiff.comp (valL.comp (e.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] LieSU N)).contDiff
      have h_mul1 : ContDiff ℝ ω (fun w => g₀.1 * NormedSpace.exp (valL (e.symm w))) :=
        (ContinuousLinearMap.mul ℝ M g₀.1).contDiff.comp h_exp_w
      exact (ContinuousLinearMap.mul ℝ M (star g₁.1)).contDiff.comp h_mul1
    have h_f_eq : ∀ w, (g₁⁻¹ * (g₀ * sunExp N (e.symm w))).1 = f_inner w := fun w => by
      change (star g₁.1) * (g₀.1 * NormedSpace.exp (valL (e.symm w))) = f_inner w
      rfl
    have hv1 : g₁⁻¹ * (g₀ * sunExp N (e.symm v)) ∈ V := by
      have hv2 : (chartAtFun g₀).symm v ∈ (chartAtFun g₁).source := hv.2
      rw [h_chart_symm] at hv2
      exact hv2
    have h_mem : f_inner v ∈ V₀ := by
      rw [← h_f_eq v]
      exact hV_sub _ hv1
    have h_symm_at : ContDiffAt ℝ ω φ.symm (f_inner v) :=
      h_symm_cont.contDiffAt (hV₀_open.mem_nhds h_mem)
    have h_comp : ContDiffAt ℝ ω (fun w => projE (φ.symm (f_inner w))) v :=
      projE.contDiff.contDiffAt.comp v (h_symm_at.comp v hf_inner.contDiffAt)
    refine h_comp.congr_of_eventuallyEq ?_
    filter_upwards [hv_open.mem_nhds hv] with w hw
    have hw1 : g₁⁻¹ * (g₀ * sunExp N (e.symm w)) ∈ V := by
      have hw2 : (chartAtFun g₀).symm w ∈ (chartAtFun g₁).source := hw.2
      rw [h_chart_symm] at hw2
      exact hw2
    have h_eq := (h_log_eq _ hw1).2
    change (chartAtFun g₁) ((chartAtFun g₀).symm w) = projE (φ.symm (f_inner w))
    rw [h_chart_apply, h_chart_symm]
    change e (log (g₁⁻¹ * (g₀ * sunExp N (e.symm w)))) = e (sunProj N (φ.symm (f_inner w)))
    rw [h_eq, h_f_eq w]
  have hasGroupoid : HasGroupoid (SUN N) (contDiffGroupoid ω (𝓡 m)) :=
    HasGroupoid.mk fun {e₁ e₂} he₁ he₂ => by
      rcases he₁ with ⟨g₀, rfl⟩
      rcases he₂ with ⟨g₁, rfl⟩
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
      refine ⟨?_, ?_⟩
      · intro v hv
        exact (h_chart_trans g₀ g₁ v (by simpa using hv.1)).contDiffWithinAt
      · intro v hv
        have hv' : v ∈ ((chartAtFun g₁).symm.trans (chartAtFun g₀)).source := by
          simpa [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_symm] using hv.1
        exact (h_chart_trans g₁ g₀ v hv').contDiffWithinAt
  let isManifold : IsManifold (𝓡 m) ω (SUN N) := { compatible := hasGroupoid.compatible }
  have h_mul_smooth : ContMDiff ((𝓡 m).prod (𝓡 m)) (𝓡 m) ω (fun p : SUN N × SUN N => p.1 * p.2) := by
    intro ⟨g₀, h₀⟩
    rw [contMDiffAt_iff]
    refine ⟨(continuous_fst.mul continuous_snd).continuousAt, ?_⟩
    let F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → M := fun p =>
      star (g₀ * h₀).1 * ((g₀.1 * NormedSpace.exp (valL (e.symm p.1))) *
        (h₀.1 * NormedSpace.exp (valL (e.symm p.2))))
    have hF_smooth : ContDiff ℝ ω F := by
      have h1 : ContDiff ℝ ω (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
          g₀.1 * NormedSpace.exp (valL (e.symm p.1))) :=
        (ContinuousLinearMap.mul ℝ M g₀.1).contDiff.comp
          (h_exp_contDiff.comp ((valL.comp (e.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] LieSU N)).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)))).contDiff)
      have h2 : ContDiff ℝ ω (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
          h₀.1 * NormedSpace.exp (valL (e.symm p.2))) :=
        (ContinuousLinearMap.mul ℝ M h₀.1).contDiff.comp
          (h_exp_contDiff.comp ((valL.comp (e.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] LieSU N)).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)))).contDiff)
      exact (ContinuousLinearMap.mul ℝ M (star (g₀ * h₀).1)).contDiff.comp (h1.mul h2)
    have h_F_eq : ∀ u v, ((g₀ * h₀)⁻¹ * ((g₀ * sunExp N (e.symm u)) * (h₀ * sunExp N (e.symm v)))).1 =
        F (u, v) := fun u v => by
      change (star (g₀ * h₀).1) * ((g₀.1 * NormedSpace.exp (valL (e.symm u))) *
        (h₀.1 * NormedSpace.exp (valL (e.symm v)))) = F (u, v)
      rfl
    have hF0 : F (0, 0) = 1 := by
      rw [← h_F_eq 0 0]
      simp [sunExp_zero]
    have h_symm_at : ContDiffAt ℝ ω φ.symm (F (0, 0)) := by
      rw [hF0]
      exact h_symm_cont.contDiffAt (hV₀_open.mem_nhds h1V₀)
    have h_comp : ContDiffAt ℝ ω (fun p => projE (φ.symm (F p))) (0, 0) :=
      projE.contDiff.contDiffAt.comp (0, 0) (h_symm_at.comp (0, 0) hF_smooth.contDiffAt)
    have h_eq_nhds : ∀ᶠ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) in nhds (0, 0),
        (extChartAt (𝓡 m) (g₀ * h₀)
          ((extChartAt ((𝓡 m).prod (𝓡 m)) (g₀, h₀)).symm p |> fun x => x.1 * x.2)) =
        projE (φ.symm (F p)) := by
      have h_cont_inner : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
          (g₀ * h₀)⁻¹ * ((g₀ * sunExp N (e.symm p.1)) * (h₀ * sunExp N (e.symm p.2)))) := by
        have hf1 : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
            g₀ * sunExp N (e.symm p.1)) :=
          (continuous_const_mul g₀).comp ((sunExp_continuous N).comp (e.symm.continuous.comp continuous_fst))
        have hf2 : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
            h₀ * sunExp N (e.symm p.2)) :=
          (continuous_const_mul h₀).comp ((sunExp_continuous N).comp (e.symm.continuous.comp continuous_snd))
        exact (continuous_const_mul (g₀ * h₀)⁻¹).comp (hf1.mul hf2)
      have h_nhds_V : (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
          (g₀ * h₀)⁻¹ * ((g₀ * sunExp N (e.symm p.1)) * (h₀ * sunExp N (e.symm p.2)))) ⁻¹' V ∈
          nhds (0, 0) := by
        apply h_cont_inner.continuousAt.preimage_mem_nhds
        simp only [map_zero, sunExp_zero, mul_one, inv_mul_cancel]
        exact hV_open.mem_nhds h1V
      filter_upwards [h_nhds_V] with p hp
      have h_eq := (h_log_eq _ hp).2
      change (chartAtFun (g₀ * h₀))
        (((chartAtFun g₀).symm p.1) * ((chartAtFun h₀).symm p.2)) = projE (φ.symm (F p))
      rw [h_chart_apply, h_chart_symm, h_chart_symm]
      change e (log ((g₀ * h₀)⁻¹ * ((g₀ * sunExp N (e.symm p.1)) * (h₀ * sunExp N (e.symm p.2))))) =
        e (sunProj N (φ.symm (F p)))
      rw [h_eq, h_F_eq p.1 p.2]
    have h_cont_diff_within : ContDiffWithinAt ℝ ω
        (extChartAt (𝓡 m) (g₀ * h₀) ∘ (fun p : SUN N × SUN N => p.1 * p.2) ∘
          (extChartAt ((𝓡 m).prod (𝓡 m)) (g₀, h₀)).symm)
        (Set.range ((𝓡 m).prod (𝓡 m)))
        (extChartAt ((𝓡 m).prod (𝓡 m)) (g₀, h₀) (g₀, h₀)) := by
      have h_src0 : extChartAt ((𝓡 m).prod (𝓡 m)) (g₀, h₀) (g₀, h₀) = (0, 0) := by
        ext i
        · change (e (log (g₀⁻¹ * g₀))) i = 0
          rw [inv_mul_cancel, ← sunExp_zero N, h_left 0 h0U]; simp
        · change (e (log (h₀⁻¹ * h₀))) i = 0
          rw [inv_mul_cancel, ← sunExp_zero N, h_left 0 h0U]; simp
      rw [h_src0]
      exact (h_comp.congr_of_eventuallyEq h_eq_nhds).contDiffWithinAt
    exact h_cont_diff_within
  have h_inv_smooth : ContMDiff (𝓡 m) (𝓡 m) ω (fun g : SUN N => g⁻¹) := by
    intro g₀
    rw [contMDiffAt_iff]
    refine ⟨continuous_inv.continuousAt, ?_⟩
    let F : EuclideanSpace ℝ (Fin m) → M := fun u =>
      g₀.1 * star (g₀.1 * NormedSpace.exp (valL (e.symm u)))
    have hF_smooth : ContDiff ℝ ω F := by
      let starL : M →L[ℝ] M :=
        { toLinearMap :=
            { toFun := star
              map_add' := star_add
              map_smul' := fun c X => by simp }
          cont := by
            let s : M →ₗ[ℝ] M :=
              { toFun := star, map_add' := star_add, map_smul' := fun c X => by simp }
            exact s.continuous_of_finiteDimensional }
      have h1 : ContDiff ℝ ω (fun u => g₀.1 * NormedSpace.exp (valL (e.symm u))) :=
        (ContinuousLinearMap.mul ℝ M g₀.1).contDiff.comp
          (h_exp_contDiff.comp (valL.comp (e.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] LieSU N)).contDiff)
      exact (ContinuousLinearMap.mul ℝ M g₀.1).contDiff.comp (starL.contDiff.comp h1)
    have h_F_eq : ∀ u, ((g₀⁻¹)⁻¹ * (g₀ * sunExp N (e.symm u))⁻¹).1 = F u := fun u => by
      change (star (star g₀.1)) * star (g₀.1 * NormedSpace.exp (valL (e.symm u))) = F u
      rw [star_star]
    have hF0 : F 0 = 1 := by
      rw [← h_F_eq 0]
      simp [sunExp_zero]
    have h_symm_at : ContDiffAt ℝ ω φ.symm (F 0) := by
      rw [hF0]
      exact h_symm_cont.contDiffAt (hV₀_open.mem_nhds h1V₀)
    have h_comp : ContDiffAt ℝ ω (fun u => projE (φ.symm (F u))) 0 :=
      projE.contDiff.contDiffAt.comp 0 (h_symm_at.comp 0 hF_smooth.contDiffAt)
    have h_eq_nhds : ∀ᶠ u : EuclideanSpace ℝ (Fin m) in nhds 0,
        extChartAt (𝓡 m) g₀⁻¹ (((extChartAt (𝓡 m) g₀).symm u)⁻¹) = projE (φ.symm (F u)) := by
      have h_cont_inner : Continuous (fun u : EuclideanSpace ℝ (Fin m) =>
          (g₀⁻¹)⁻¹ * (g₀ * sunExp N (e.symm u))⁻¹) :=
        continuous_const.mul ((continuous_const.mul ((sunExp_continuous N).comp e.symm.continuous)).inv)
      have h_nhds_V : (fun u : EuclideanSpace ℝ (Fin m) =>
          (g₀⁻¹)⁻¹ * (g₀ * sunExp N (e.symm u))⁻¹) ⁻¹' V ∈ nhds 0 := by
        apply h_cont_inner.continuousAt.preimage_mem_nhds
        simp only [map_zero, sunExp_zero, mul_one, inv_inv, mul_inv_cancel]
        exact hV_open.mem_nhds h1V
      filter_upwards [h_nhds_V] with u hu
      have h_eq := (h_log_eq _ hu).2
      change (chartAtFun g₀⁻¹) (((chartAtFun g₀).symm u)⁻¹) = projE (φ.symm (F u))
      rw [h_chart_apply, h_chart_symm]
      change e (log ((g₀⁻¹)⁻¹ * (g₀ * sunExp N (e.symm u))⁻¹)) = e (sunProj N (φ.symm (F u)))
      rw [h_eq, h_F_eq u]
    have h_src0 : extChartAt (𝓡 m) g₀ g₀ = 0 := by
      change (chartAtFun g₀) g₀ = 0
      rw [h_chart_apply, inv_mul_cancel, ← sunExp_zero N, h_left 0 h0U, map_zero]
    rw [h_src0]
    exact (h_comp.congr_of_eventuallyEq h_eq_nhds).contDiffWithinAt
  let contMDiffMul : ContMDiffMul (𝓡 m) ω (SUN N) := ⟨h_mul_smooth⟩
  let lieGroup : LieGroup (𝓡 m) ω (SUN N) := LieGroup.mk h_inv_smooth
  exact ⟨m, ⟨{ targetGroup := SUN N, equiv := ContinuousMulEquiv.refl (SUN N) }⟩⟩

end SUNAnalytic

/-! ============================================================================
    SECTION 7: UNCONDITIONAL `CompactSimpleLieGroup (SUN N)` INSTANCE
    ============================================================================ -/

/-- **Universal Unconditional `CompactSimpleLieGroup (SUN N)` Instance** (`N ≥ 2`):
    Proves all 8 PR 7636 structural/topological/Lie axioms for `SUN N` with 0 `sorry`
    and 0 custom axioms for every `N ≥ 2`. -/
instance sun_compactSimpleLieGroup (N : ℕ) [Fact (2 ≤ N)] :
    CompactSimpleLieGroup (SUN N) where
  is_compact := YangMills.sun_is_compact N
  is_connected := sun_is_connected N
  non_abelian := sun_is_nonabelian N
  normal_subgroups_central := sun_normal_subgroups_central N
  finite_center := sun_finite_center N
  has_fundamental_character := sun_has_fundamental_character N
  admits_lie_group := sun_admits_lie_group N
  has_lie_algebra := sun_has_lie_algebra N

/-- Unconditional discharge of `YangMills.SunCompactSimpleLieGroupStatement N` for all `N ≥ 2`. -/
theorem sun_compactSimpleLieGroup_holds (N : ℕ) [Fact (2 ≤ N)] :
    SunCompactSimpleLieGroupStatement N :=
  sun_compactSimpleLieGroup N

end YangMills.SUNGroup
