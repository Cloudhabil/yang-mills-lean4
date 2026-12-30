/-
  WidderOSPositive.lean
  =====================
  Errata-free, completely self-contained Lean 4 proof of Widder's (1934)
  representation theorem for continuous OS-positive functions on a closed
  interval `[0, 2T]` (Klein & Landau, *J. Funct. Anal.* **44** (1981), Lemma 1,
  p. 124 — closing the external citation and endpoint-closure gap):

      If r : ℝ → ℝ is continuous on [0, 2T] and OS-positive on [0, T],
      i.e., ∑_{i,j} conj(c_i) c_j r(s_i + s_j) ≥ 0 for all s_i ∈ [0, T],
      then there exists a UNIQUE finite Borel measure ν on ℝ such that
        (1) ∀ t ∈ [0, 2T], Integrable (fun a => exp (-t * a)) ν, and
        (2) ∀ t ∈ [0, 2T], r t = ∫ a, exp (-t * a) ∂ν.

  Proof architecture (0 sorry, 0 opaque, 0 custom axioms):
    1. `discrete_stieltjes_finite`: Exact finite atomic spectral measure for any
       PSD Hankel pair (H₀ ⪰ 0 on degree ≤ N, H₁ ⪰ 0 on degree < N) via quotient
       inner-product space + `LinearMap.IsSymmetric.eigenvectorBasis`.
    2. Tightness of the rescaled spectral measures `ν_N` on ℝ (from continuity at `0`
       and the endpoint bound at `2T - h_N`), plus Prokhorov compactness
       (`isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le`).
    3. Uniform integrability on `(0, 2T)` giving `r t = ∫ exp (-t * a) ∂ν` on `(0, 2T)`,
       then monotone/dominated convergence closing both endpoints `t = 0` and `t = 2T`.
    4. `widder_measure_unique`: Identity theorem on the strip `0 < Re z < 2T` followed
       by `Measure.ext_of_charFun` on the tilted measures `e^{-T a} dν`.
-/

import Mathlib

open scoped BigOperators NNReal ENNReal Topology RealInnerProductSpace
open MeasureTheory Filter Set Complex

namespace YangMills
namespace WidderOSPositive

/-! ============================================================================
    SECTION 1: OS-POSITIVE FUNCTIONS & BASIC CONSEQUENCES
    ============================================================================ -/

/-- A real function `r` is *OS-positive* on `[0, T]` if every finite Hankel matrix
    `(r (s i + s j))` with `s i ∈ [0, T]` is positive semidefinite over `ℂ`. -/
def IsOSPositiveOn (r : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ (n : ℕ) (s : Fin n → ℝ) (c : Fin n → ℂ),
    (∀ i, s i ∈ Set.Icc 0 T) →
    0 ≤ (∑ i : Fin n, ∑ j : Fin n,
      starRingEnd ℂ (c i) * c j * (r (s i + s j) : ℂ)).re

theorem IsOSPositiveOn.real_quad_nonneg {r : ℝ → ℝ} {T : ℝ} (h : IsOSPositiveOn r T)
    (n : ℕ) (s : Fin n → ℝ) (a : Fin n → ℝ) (hs : ∀ i, s i ∈ Set.Icc 0 T) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * r (s i + s j) := by
  have h1 := h n s (fun i => (a i : ℂ)) hs
  have h_eq : (∑ i : Fin n, ∑ j : Fin n,
      starRingEnd ℂ (a i : ℂ) * (a j : ℂ) * (r (s i + s j) : ℂ)).re =
      ∑ i : Fin n, ∑ j : Fin n, a i * a j * r (s i + s j) := by
    simp [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  linarith

theorem IsOSPositiveOn.nonneg {r : ℝ → ℝ} {T : ℝ} (h : IsOSPositiveOn r T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (2 * T)) : 0 ≤ r t := by
  have hs : ∀ _ : Fin 1, t / 2 ∈ Set.Icc 0 T := fun _ => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1 := h.real_quad_nonneg 1 (fun _ => t / 2) (fun _ => 1) hs
  simp only [Fin.sum_univ_one, one_mul] at h1
  rwa [show t / 2 + t / 2 = t by ring] at h1

theorem IsOSPositiveOn.cauchy_schwarz {r : ℝ → ℝ} {T : ℝ} (h : IsOSPositiveOn r T)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Icc 0 T) (hs₂ : s₂ ∈ Set.Icc 0 T) :
    r (s₁ + s₂) ^ 2 ≤ r (2 * s₁) * r (2 * s₂) := by
  have hs : ∀ i : Fin 2, (![s₁, s₂] : Fin 2 → ℝ) i ∈ Set.Icc 0 T := by
    intro i; fin_cases i <;> assumption
  have h_quad : ∀ x : ℝ,
      0 ≤ x ^ 2 * r (2 * s₁) + 2 * x * r (s₁ + s₂) + r (2 * s₂) := by
    intro x
    have hq := h.real_quad_nonneg 2 ![s₁, s₂] ![x, 1] hs
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hq
    rw [show s₁ + s₁ = 2 * s₁ by ring, show s₂ + s₂ = 2 * s₂ by ring,
      show s₂ + s₁ = s₁ + s₂ by ring] at hq
    linarith
  have ha : 0 ≤ r (2 * s₁) := h.nonneg ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
  by_cases ha0 : r (2 * s₁) = 0
  · rw [ha0, zero_mul]
    have hb0 : r (s₁ + s₂) = 0 := by
      by_contra hne
      have hspec := h_quad (-(r (2 * s₂) + 1) / (2 * r (s₁ + s₂)))
      rw [ha0] at hspec
      have hmul : 2 * (-(r (2 * s₂) + 1) / (2 * r (s₁ + s₂))) * r (s₁ + s₂) =
          -(r (2 * s₂) + 1) := by field_simp [hne]
      linarith
    simp [hb0]
  · have hspec := h_quad (-r (s₁ + s₂) / r (2 * s₁))
    have hsimp : r (2 * s₁) * ((-r (s₁ + s₂) / r (2 * s₁)) ^ 2 * r (2 * s₁) +
        2 * (-r (s₁ + s₂) / r (2 * s₁)) * r (s₁ + s₂) + r (2 * s₂)) =
        r (2 * s₁) * r (2 * s₂) - r (s₁ + s₂) ^ 2 := by
      field_simp [ha0]; ring
    have hnn : 0 ≤ r (2 * s₁) * r (2 * s₂) - r (s₁ + s₂) ^ 2 := by
      rw [← hsimp]; exact mul_nonneg ha hspec
    linarith

theorem IsOSPositiveOn.le_max_endpoints {r : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (h : IsOSPositiveOn r T) (h_cont : ContinuousOn r (Set.Icc 0 (2 * T)))
    {t : ℝ} (ht : t ∈ Set.Icc 0 (2 * T)) :
    r t ≤ max (r 0) (r (2 * T)) := by
  set M := max (r 0) (r (2 * T)) with hM_def
  have h_dyadic : ∀ (m k : ℕ), k ≤ 2 ^ m →
      r ((k : ℝ) / (2 ^ m : ℝ) * (2 * T)) ≤ M := by
    intro m
    induction m with
    | zero =>
      intro k hk
      interval_cases k
      · rw [Nat.cast_zero, zero_div, zero_mul, hM_def]; exact le_max_left _ _
      · simp only [Nat.cast_one, pow_zero, div_one, one_mul, hM_def]; exact le_max_right _ _
    | succ m ih =>
      intro k hk
      by_cases he : k % 2 = 0
      · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero he
        have hle : q ≤ 2 ^ m := by
          have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          omega
        have harg : ((2 * q : ℕ) : ℝ) / (2 ^ (m + 1) : ℝ) * (2 * T) =
            (q : ℝ) / (2 ^ m : ℝ) * (2 * T) := by
          rw [pow_succ]; push_cast; field_simp
        rw [harg]; exact ih q hle
      · set q := k / 2
        have hk' : k = 2 * q + 1 := by omega
        have hle1 : q ≤ 2 ^ m := by
          have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          omega
        have hle2 : q + 1 ≤ 2 ^ m := by
          have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          omega
        set s₁ : ℝ := (q : ℝ) / (2 ^ m : ℝ) * T
        set s₂ : ℝ := ((q + 1 : ℕ) : ℝ) / (2 ^ m : ℝ) * T
        have hs₁ : s₁ ∈ Set.Icc 0 T := by
          refine ⟨by positivity, ?_⟩
          have : (q : ℝ) / (2 ^ m : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]; exact_mod_cast hle1
          nlinarith
        have hs₂ : s₂ ∈ Set.Icc 0 T := by
          refine ⟨by positivity, ?_⟩
          have : ((q + 1 : ℕ) : ℝ) / (2 ^ m : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]; exact_mod_cast hle2
          nlinarith
        have hmid : (k : ℝ) / (2 ^ (m + 1) : ℝ) * (2 * T) = s₁ + s₂ := by
          dsimp only [s₁, s₂]; rw [hk']; push_cast; field_simp; ring
        have h1 : r (2 * s₁) ≤ M := by
          rw [show 2 * s₁ = (q : ℝ) / (2 ^ m : ℝ) * (2 * T) by dsimp [s₁]; ring]
          exact ih q hle1
        have h2 : r (2 * s₂) ≤ M := by
          rw [show 2 * s₂ = ((q + 1 : ℕ) : ℝ) / (2 ^ m : ℝ) * (2 * T) by dsimp [s₂]; ring]
          exact ih (q + 1) hle2
        have hcs := h.cauchy_schwarz hs₁ hs₂
        have hnn1 : 0 ≤ r (2 * s₁) := h.nonneg ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
        have hnn2 : 0 ≤ r (2 * s₂) := h.nonneg ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
        have hnn_mid : 0 ≤ r (s₁ + s₂) := h.nonneg ⟨by linarith [hs₁.1, hs₂.1], by linarith [hs₁.2, hs₂.2]⟩
        rw [hmid]; nlinarith
  set u := t / (2 * T)
  have hu0 : 0 ≤ u := div_nonneg ht.1 (by linarith)
  have hu1 : u ≤ 1 := (div_le_one (by linarith)).mpr ht.2
  let seq : ℕ → ℝ := fun m => (Nat.floor (u * (2 ^ m : ℝ)) : ℝ) / (2 ^ m : ℝ) * (2 * T)
  have h_mem : ∀ m, seq m ∈ Set.Icc 0 (2 * T) := by
    intro m
    have hfl : (Nat.floor (u * (2 ^ m : ℝ)) : ℝ) ≤ (2 ^ m : ℝ) :=
      le_trans (Nat.floor_le (by positivity)) (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m])
    refine ⟨by positivity, ?_⟩
    have : (Nat.floor (u * (2 ^ m : ℝ)) : ℝ) / (2 ^ m : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr hfl
    nlinarith
  have h_le : ∀ m, r (seq m) ≤ M := by
    intro m
    apply h_dyadic m (Nat.floor (u * (2 ^ m : ℝ)))
    have : (Nat.floor (u * (2 ^ m : ℝ)) : ℝ) ≤ (2 ^ m : ℝ) :=
      le_trans (Nat.floor_le (by positivity)) (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m])
    exact_mod_cast this
  have h_tend : Tendsto seq atTop (𝓝 t) := by
    have h_dist : ∀ m, ‖seq m - t‖ ≤ (2 * T) / (2 ^ m : ℝ) := by
      intro m
      have h1 : (Nat.floor (u * (2 ^ m : ℝ)) : ℝ) ≤ u * (2 ^ m : ℝ) := Nat.floor_le (by positivity)
      have h2 : u * (2 ^ m : ℝ) - 1 < (Nat.floor (u * (2 ^ m : ℝ)) : ℝ) :=
        sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
      have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      have ht_eq : t = u * (2 * T) := by dsimp [u]; field_simp
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have hlo : -1 / (2 ^ m : ℝ) ≤ (Nat.floor (u * (2 ^ m : ℝ)) : ℝ) / (2 ^ m : ℝ) - u := by
          rw [le_sub_iff_add_le,
            show -1 / (2 ^ m : ℝ) + u = (u * (2 ^ m : ℝ) - 1) / (2 ^ m : ℝ) by field_simp; ring]
          exact div_le_div_of_nonneg_right h2.le hpos.le
        have hmul := mul_le_mul_of_nonneg_right hlo (by linarith : (0 : ℝ) ≤ 2 * T)
        have hl : -1 / (2 ^ m : ℝ) * (2 * T) = -(2 * T / (2 ^ m : ℝ)) := by ring
        have hr : ((Nat.floor (u * (2 ^ m : ℝ)) : ℝ) / (2 ^ m : ℝ) - u) * (2 * T) = seq m - t := by
          dsimp [seq]; linarith
        linarith
      · have hhi : (Nat.floor (u * (2 ^ m : ℝ)) : ℝ) / (2 ^ m : ℝ) ≤ u :=
          (div_le_iff₀ hpos).mpr h1
        have hmul : seq m ≤ t := by
          calc seq m = (Nat.floor (u * (2 ^ m : ℝ)) : ℝ) / (2 ^ m : ℝ) * (2 * T) := rfl
            _ ≤ u * (2 * T) := mul_le_mul_of_nonneg_right hhi (by linarith)
            _ = t := ht_eq.symm
        linarith [show (0 : ℝ) ≤ (2 * T) / (2 ^ m : ℝ) by positivity]
    exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ => norm_nonneg _) h_dist <| by
        have h0 : Tendsto (fun m : ℕ => ((1 : ℝ) / 2) ^ m) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa [one_div, inv_pow, div_eq_mul_inv] using h0.const_mul (2 * T)
  exact le_of_tendsto
    ((h_cont.continuousWithinAt ht).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_tend (Eventually.of_forall h_mem)))
    (Eventually.of_forall h_le)

/-! ============================================================================
    SECTION 2: FINITE DISCRETE STIELTJES MOMENT REPRESENTATION
    ============================================================================ -/

private theorem psd_cauchy_schwarz {V : Type*} [AddCommGroup V] [Module ℝ V] (B : V → V → ℝ)
    (h_add_l : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v)
    (h_smul_l : ∀ (c : ℝ) u v, B (c • u) v = c * B u v)
    (h_symm : ∀ u v, B u v = B v u)
    (h_nn : ∀ u, 0 ≤ B u u)
    (u v : V) :
    B u v ^ 2 ≤ B u u * B v v := by
  have h_quad : ∀ x : ℝ, 0 ≤ x ^ 2 * B u u + 2 * x * B u v + B v v := by
    intro x
    have hq := h_nn (x • u + v)
    rw [h_add_l, h_smul_l, h_symm u (x • u + v), h_add_l, h_smul_l,
      h_symm v (x • u + v), h_add_l, h_smul_l, h_symm v u] at hq
    linarith
  have hu : 0 ≤ B u u := h_nn u
  by_cases hu0 : B u u = 0
  · rw [hu0, zero_mul]
    have hb0 : B u v = 0 := by
      by_contra hne
      have hspec := h_quad (-(B v v + 1) / (2 * B u v))
      rw [hu0] at hspec
      have hmul : 2 * (-(B v v + 1) / (2 * B u v)) * B u v = -(B v v + 1) := by field_simp [hne]
      linarith
    simp [hb0]
  · have hspec := h_quad (-B u v / B u u)
    have hsimp : B u u * ((-B u v / B u u) ^ 2 * B u u +
        2 * (-B u v / B u u) * B u v + B v v) = B u u * B v v - B u v ^ 2 := by
      field_simp [hu0]; ring
    have hsub : 0 ≤ B u u * B v v - B u v ^ 2 := by rw [← hsimp]; exact mul_nonneg hu hspec
    linarith

/-- **Finite Discrete Stieltjes Moment Theorem**:
    Given `N ≥ 1` and `m : ℕ → ℝ` whose Hankel matrices `H₀` (size `N + 1`) and `H₁`
    (size `N`) are both positive semidefinite, there exist `d : ℕ`, weights `w ≥ 0`,
    and nodes `lam ≥ 0` representing `m k = ∑ r, w r * (lam r)^k` for all `k ≤ 2N - 1`. -/
private def StieltjesSpace {N : ℕ} (K : Submodule ℝ (Fin N → ℝ)) : Type :=
  (Fin N → ℝ) ⧸ K

private noncomputable instance {N : ℕ} (K : Submodule ℝ (Fin N → ℝ)) :
    AddCommGroup (StieltjesSpace K) :=
  inferInstanceAs (AddCommGroup ((Fin N → ℝ) ⧸ K))

private noncomputable instance {N : ℕ} (K : Submodule ℝ (Fin N → ℝ)) :
    Module ℝ (StieltjesSpace K) :=
  inferInstanceAs (Module ℝ ((Fin N → ℝ) ⧸ K))

private instance {N : ℕ} (K : Submodule ℝ (Fin N → ℝ)) :
    FiniteDimensional ℝ (StieltjesSpace K) :=
  inferInstanceAs (FiniteDimensional ℝ ((Fin N → ℝ) ⧸ K))

set_option linter.style.haveILetI false in
theorem discrete_stieltjes_finite (N : ℕ) (hN : 1 ≤ N) (m : ℕ → ℝ)
    (hH0 : ∀ c : Fin (N + 1) → ℝ,
      0 ≤ ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), c i * c j * m (i.val + j.val))
    (hH1 : ∀ c : Fin N → ℝ,
      0 ≤ ∑ i : Fin N, ∑ j : Fin N, c i * c j * m (i.val + j.val + 1)) :
    ∃ (d : ℕ) (w lam : Fin d → ℝ),
      (∀ r, 0 ≤ w r) ∧
      (∀ r, 0 ≤ lam r) ∧
      (∀ k : ℕ, k ≤ 2 * N - 1 → ∑ r : Fin d, w r * (lam r) ^ k = m k) := by
  let H0ext : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) → ℝ :=
    fun u v => ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), u i * v j * m (i.val + j.val)
  have hH0ext_add_l : ∀ u₁ u₂ v, H0ext (u₁ + u₂) v = H0ext u₁ v + H0ext u₂ v := by
    intro u₁ u₂ v; simp only [H0ext, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hH0ext_smul_l : ∀ (c : ℝ) u v, H0ext (c • u) v = c * H0ext u v := by
    intro c u v; simp only [H0ext, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hH0ext_symm : ∀ u v, H0ext u v = H0ext v u := by
    intro u v; dsimp only [H0ext]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [add_comm i.val j.val]; ring
  have hH0ext_cs := psd_cauchy_schwarz H0ext hH0ext_add_l hH0ext_smul_l hH0ext_symm hH0
  let H0 : (Fin N → ℝ) → (Fin N → ℝ) → ℝ :=
    fun u v => ∑ i : Fin N, ∑ j : Fin N, u i * v j * m (i.val + j.val)
  let H1 : (Fin N → ℝ) → (Fin N → ℝ) → ℝ :=
    fun u v => ∑ i : Fin N, ∑ j : Fin N, u i * v j * m (i.val + j.val + 1)
  have hH0_eq_ext : ∀ u v : Fin N → ℝ, H0 u v = H0ext (Fin.snoc u 0) (Fin.snoc v 0) := by
    intro u v; dsimp only [H0, H0ext]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_last, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero, zero_mul, add_zero, Fin.val_castSucc]
  have hH1_eq_ext : ∀ u v : Fin N → ℝ, H1 u v = H0ext (Fin.snoc u 0) (Fin.cons 0 v) := by
    intro u v; dsimp only [H1, H0ext]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_last, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, mul_zero, zero_mul, zero_add, Fin.snoc_castSucc, Fin.cons_succ,
      Fin.val_castSucc, Fin.val_succ, add_assoc]
  have hH0_add_l : ∀ u₁ u₂ v, H0 (u₁ + u₂) v = H0 u₁ v + H0 u₂ v := by
    intro u₁ u₂ v; simp only [H0, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hH0_smul_l : ∀ (c : ℝ) u v, H0 (c • u) v = c * H0 u v := by
    intro c u v; simp only [H0, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hH0_symm : ∀ u v, H0 u v = H0 v u := by
    intro u v; dsimp only [H0]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [add_comm i.val j.val]; ring
  have hH0_nn : ∀ u, 0 ≤ H0 u u := fun u => by rw [hH0_eq_ext]; exact hH0 _
  have hH0_cs := psd_cauchy_schwarz H0 hH0_add_l hH0_smul_l hH0_symm hH0_nn
  have hH1_add_l : ∀ u₁ u₂ v, H1 (u₁ + u₂) v = H1 u₁ v + H1 u₂ v := by
    intro u₁ u₂ v; simp only [H1, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hH1_smul_l : ∀ (c : ℝ) u v, H1 (c • u) v = c * H1 u v := by
    intro c u v; simp only [H1, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hH1_symm : ∀ u v, H1 u v = H1 v u := by
    intro u v; dsimp only [H1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [show i.val + j.val + 1 = j.val + i.val + 1 by omega]; ring
  have hH0_zero_left : ∀ u v, H0 u u = 0 → H0 u v = 0 := fun u v hu => by
    have := hH0_cs u v; rw [hu, zero_mul] at this; nlinarith [sq_nonneg (H0 u v)]
  have hH1_zero_left : ∀ u v, H0 u u = 0 → H1 u v = 0 := fun u v hu => by
    have := hH0ext_cs (Fin.snoc u 0) (Fin.cons 0 v)
    rw [← hH0_eq_ext, ← hH1_eq_ext, hu, zero_mul] at this; nlinarith [sq_nonneg (H1 u v)]
  let K : Submodule ℝ (Fin N → ℝ) :=
    { carrier := { u | H0 u u = 0 }
      zero_mem' := by simp [H0]
      add_mem' := fun {u v} hu hv => by
        change H0 (u + v) (u + v) = 0
        have h1 : H0 (u + v) (u + v) = H0 u u + H0 u v + H0 v u + H0 v v := by
          rw [hH0_add_l, hH0_symm u (u + v), hH0_add_l, hH0_symm v (u + v), hH0_add_l]; ring
        rw [h1, hu, hv, hH0_zero_left u v hu, hH0_zero_left v u hv]; ring
      smul_mem' := fun c {u} hu => by
        change H0 (c • u) (c • u) = 0
        rw [hH0_smul_l, hH0_symm, hH0_smul_l, hH0_symm, hu]; ring }
  let E : Type := StieltjesSpace K
  let innerRaw : E → E → ℝ :=
    Quotient.lift₂ H0 fun u₁ v₁ u₂ v₂ hu hv => by
      have hdu : H0 (u₁ - u₂) (u₁ - u₂) = 0 := (Submodule.quotientRel_def K).mp hu
      have hdv : H0 (v₁ - v₂) (v₁ - v₂) = 0 := (Submodule.quotientRel_def K).mp hv
      have hs1 : H0 u₁ v₁ - H0 u₂ v₁ = 0 := by
        have h := hH0_add_l (u₁ - u₂) u₂ v₁
        rw [sub_add_cancel] at h
        linarith [hH0_zero_left _ v₁ hdu]
      have hs2 : H0 u₂ v₁ - H0 u₂ v₂ = 0 := by
        have h := hH0_add_l (v₁ - v₂) v₂ u₂
        rw [sub_add_cancel] at h
        rw [hH0_symm u₂ v₁, hH0_symm u₂ v₂]
        linarith [hH0_zero_left _ u₂ hdv]
      linarith
  let core : InnerProductSpace.Core ℝ E :=
    { inner := innerRaw
      conj_inner_symm := fun x y => by
        induction x using Quotient.inductionOn with | _ u =>
        induction y using Quotient.inductionOn with | _ v =>
        exact hH0_symm v u
      re_inner_nonneg := fun x => by
        induction x using Quotient.inductionOn with | _ u =>
        exact hH0_nn u
      definite := fun x hx => by
        induction x using Quotient.inductionOn with | _ u =>
        exact (Submodule.Quotient.mk_eq_zero K).mpr hx
      add_left := fun x y z => by
        induction x using Quotient.inductionOn with | _ u₁ =>
        induction y using Quotient.inductionOn with | _ u₂ =>
        induction z using Quotient.inductionOn with | _ v =>
        exact hH0_add_l u₁ u₂ v
      smul_left := fun x y c => by
        induction x using Quotient.inductionOn with | _ u =>
        induction y using Quotient.inductionOn with | _ v =>
        exact hH0_smul_l c u v }
  letI : NormedAddCommGroup E := @InnerProductSpace.Core.toNormedAddCommGroup ℝ E _ _ _ core
  letI : InnerProductSpace ℝ E := @InnerProductSpace.ofCore ℝ E Real.instRCLike _ _ core.toCore
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let B : E → E → ℝ :=
    Quotient.lift₂ H1 fun u₁ v₁ u₂ v₂ hu hv => by
      have hdu : H0 (u₁ - u₂) (u₁ - u₂) = 0 := (Submodule.quotientRel_def K).mp hu
      have hdv : H0 (v₁ - v₂) (v₁ - v₂) = 0 := (Submodule.quotientRel_def K).mp hv
      have hs1 : H1 u₁ v₁ - H1 u₂ v₁ = 0 := by
        have h := hH1_add_l (u₁ - u₂) u₂ v₁
        rw [sub_add_cancel] at h
        linarith [hH1_zero_left _ v₁ hdu]
      have hs2 : H1 u₂ v₁ - H1 u₂ v₂ = 0 := by
        have h := hH1_add_l (v₁ - v₂) v₂ u₂
        rw [sub_add_cancel] at h
        rw [hH1_symm u₂ v₁, hH1_symm u₂ v₂]
        linarith [hH1_zero_left _ u₂ hdv]
      linarith
  let B_lin (x : E) : StrongDual ℝ E :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y => B x y
        map_add' := fun y₁ y₂ => by
          induction x using Quotient.inductionOn with | _ u =>
          induction y₁ using Quotient.inductionOn with | _ v₁ =>
          induction y₂ using Quotient.inductionOn with | _ v₂ =>
          change H1 u (v₁ + v₂) = H1 u v₁ + H1 u v₂
          rw [hH1_symm u (v₁ + v₂), hH1_add_l, hH1_symm v₁ u, hH1_symm v₂ u]
        map_smul' := fun c y => by
          induction x using Quotient.inductionOn with | _ u =>
          induction y using Quotient.inductionOn with | _ v =>
          change H1 u (c • v) = c * H1 u v
          rw [hH1_symm u (c • v), hH1_smul_l, hH1_symm v u] }
  let M : E →ₗ[ℝ] E :=
    { toFun := fun x => (InnerProductSpace.toDual ℝ E).symm (B_lin x)
      map_add' := fun x₁ x₂ => by
        apply (InnerProductSpace.toDual ℝ E).injective; ext y
        simp only [LinearIsometryEquiv.apply_symm_apply, map_add, add_apply]
        change B (x₁ + x₂) y = B x₁ y + B x₂ y
        induction x₁ using Quotient.inductionOn with | _ u₁ =>
        induction x₂ using Quotient.inductionOn with | _ u₂ =>
        induction y using Quotient.inductionOn with | _ v =>
        exact hH1_add_l u₁ u₂ v
      map_smul' := fun c x => by
        apply (InnerProductSpace.toDual ℝ E).injective; ext y
        simp only [LinearIsometryEquiv.apply_symm_apply, map_smul, smul_apply,
          RingHom.id_apply, smul_eq_mul]
        change B (c • x) y = c * B x y
        induction x using Quotient.inductionOn with | _ u =>
        induction y using Quotient.inductionOn with | _ v =>
        exact hH1_smul_l c u v }
  have hM_inner : ∀ x y : E, ⟪M x, y⟫ = B x y := fun x y => by
    change (InnerProductSpace.toDual ℝ E ((InnerProductSpace.toDual ℝ E).symm (B_lin x))) y = B x y
    rw [LinearIsometryEquiv.apply_symm_apply]; rfl
  have hM_symm : M.IsSymmetric := fun x y => by
    rw [hM_inner, real_inner_comm, hM_inner]
    induction x using Quotient.inductionOn with | _ u =>
    induction y using Quotient.inductionOn with | _ v =>
    exact hH1_symm u v
  have hM_nn : ∀ x : E, 0 ≤ ⟪M x, x⟫ := fun x => by
    rw [hM_inner]
    induction x using Quotient.inductionOn with | _ u =>
    exact hH1 u
  let mkE : (Fin N → ℝ) → E := Submodule.Quotient.mk
  let e : Fin N → E := fun j => mkE (Pi.single j 1)
  have hM_shift : ∀ j : Fin N, (h : j.val + 1 < N) → M (e j) = e ⟨j.val + 1, h⟩ := by
    intro j h
    refine ext_inner_right ℝ fun y => ?_
    induction y using Quotient.inductionOn with | _ v =>
    trans B (e j) (Quotient.mk _ v)
    · exact hM_inner (e j) (Quotient.mk _ v)
    change H1 (Pi.single j 1) v = H0 (Pi.single ⟨j.val + 1, h⟩ 1) v
    dsimp only [H1, H0]
    have hL : ∑ i : Fin N, ∑ k : Fin N, (Pi.single j (1 : ℝ) : Fin N → ℝ) i * v k * m (i.val + k.val + 1) =
        ∑ k : Fin N, v k * m (j.val + k.val + 1) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    have hR : ∑ i : Fin N, ∑ k : Fin N, (Pi.single ⟨j.val + 1, h⟩ (1 : ℝ) : Fin N → ℝ) i * v k * m (i.val + k.val) =
        ∑ k : Fin N, v k * m (j.val + 1 + k.val) := by
      rw [Finset.sum_eq_single ⟨j.val + 1, h⟩]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    rw [hL, hR]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show j.val + k.val + 1 = j.val + 1 + k.val by omega]
  have hM_pow : ∀ (j : ℕ) (hj : j < N), (M ^ j) (e ⟨0, hN⟩) = e ⟨j, hj⟩ := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; rw [pow_succ', mul_apply_eq_comp, ih (by omega)]
      exact hM_shift ⟨j, by omega⟩ hj
  have h_e_inner : ∀ i j : Fin N, ⟪e i, e j⟫ = m (i.val + j.val) := by
    intro i j; change H0 (Pi.single i 1) (Pi.single j 1) = m (i.val + j.val); dsimp only [H0]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]; · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have h_e_M_inner : ∀ i j : Fin N, ⟪M (e i), e j⟫ = m (i.val + j.val + 1) := by
    intro i j; rw [hM_inner]; change H1 (Pi.single i 1) (Pi.single j 1) = m (i.val + j.val + 1); dsimp only [H1]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]; · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  let d := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ E := hM_symm.eigenvectorBasis rfl
  let lam : Fin d → ℝ := hM_symm.eigenvalues rfl
  let e0 : E := e ⟨0, hN⟩
  refine ⟨d, fun r => ⟪b r, e0⟫ ^ 2, lam, fun _ => sq_nonneg _, ?_, ?_⟩
  · intro r
    have hnn := hM_nn (b r)
    rw [hM_symm.apply_eigenvectorBasis rfl r, real_inner_smul_left] at hnn
    have h1 : ⟪b r, b r⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 r, one_pow]
    rw [show ⟪(hM_symm.eigenvectorBasis rfl) r, b r⟫ = 1 from h1, mul_one] at hnn
    exact hnn
  · intro k hk
    have hM_pow_eig : ∀ (p : ℕ) (r : Fin d), (M ^ p) (b r) = (lam r) ^ p • b r := by
      intro p r; induction p with
      | zero => simp
      | succ p ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hM_symm.apply_eigenvectorBasis rfl r,
          smul_smul, pow_succ']
        change (lam r ^ p * lam r) • b r = (lam r * lam r ^ p) • b r
        rw [mul_comm]
    have h_spectral : ∀ p : ℕ, ⟪(M ^ p) e0, e0⟫ = ∑ r : Fin d, ⟪b r, e0⟫ ^ 2 * (lam r) ^ p := by
      intro p
      have he0 : e0 = ∑ r : Fin d, ⟪b r, e0⟫ • b r := (b.sum_repr' e0).symm
      conv_lhs => rw [he0]
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul, hM_pow_eig p r, smul_smul, real_inner_smul_left]
      have hbr : ⟪b r, ∑ r' : Fin d, ⟪b r', e0⟫ • b r'⟫ = ⟪b r, e0⟫ := by rw [← he0]
      rw [hbr]; ring
    rw [← h_spectral k]
    have h_pow_symm : ∀ (q : ℕ) (u v : E), ⟪(M ^ q) u, v⟫ = ⟪u, (M ^ q) v⟫ := by
      intro q; induction q with
      | zero => intro u v; simp
      | succ q ih =>
        intro u v
        calc ⟪(M ^ (q + 1)) u, v⟫
            = ⟪M ((M ^ q) u), v⟫ := by rw [pow_succ', mul_apply_eq_comp]
          _ = ⟪(M ^ q) u, M v⟫ := hM_symm _ _
          _ = ⟪u, (M ^ q) (M v)⟫ := ih _ _
          _ = ⟪u, (M ^ (q + 1)) v⟫ := by rw [pow_succ, mul_apply_eq_comp]
    have h_move : ∀ p q : ℕ, ⟪(M ^ (p + q)) e0, e0⟫ = ⟪(M ^ p) e0, (M ^ q) e0⟫ := by
      intro p q
      rw [add_comm, pow_add, mul_apply_eq_comp, h_pow_symm]
    by_cases he : k % 2 = 0
    · set j := k / 2
      have hj : j < N := by omega
      rw [show k = j + j by omega, h_move j j, hM_pow j hj, h_e_inner ⟨j, hj⟩ ⟨j, hj⟩]
    · set j := k / 2
      have hj : j < N := by omega
      rw [show k = j + 1 + j by omega, h_move (j + 1) j, pow_succ', mul_apply_eq_comp,
        hM_pow j hj, h_e_M_inner ⟨j, hj⟩ ⟨j, hj⟩]
      congr 1; dsimp only; omega

/-! ============================================================================
    SECTION 3: ATOMIC FINITE-SUM MEASURE HELPERS
    ============================================================================ -/

private noncomputable def atomicMeasure {ι : Type*} (S : Finset ι)
    (w x : ι → ℝ) : Measure ℝ :=
  S.sum fun i => ENNReal.ofReal (w i) • Measure.dirac (x i)

private theorem atomicMeasure_apply {ι : Type*} (S : Finset ι) (w x : ι → ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    atomicMeasure S w x A = S.sum fun i => ENNReal.ofReal (w i) * A.indicator 1 (x i) := by
  classical
  unfold atomicMeasure
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih,
      smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]

private theorem atomicMeasure_isFinite {ι : Type*} (S : Finset ι) (w x : ι → ℝ) :
    IsFiniteMeasure (atomicMeasure S w x) := by
  refine ⟨?_⟩
  rw [atomicMeasure_apply S w x MeasurableSet.univ]
  exact ENNReal.sum_lt_top.mpr fun i _ => by simp [ENNReal.ofReal_lt_top]

private theorem atomicMeasure_integrable {ι : Type*} (S : Finset ι) (w x : ι → ℝ)
    (f : ℝ → ℝ) :
    Integrable f (atomicMeasure S w x) := by
  classical
  unfold atomicMeasure
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih

private theorem atomicMeasure_integral {ι : Type*} (S : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (f : ℝ → ℝ) :
    ∫ a : ℝ, f a ∂(atomicMeasure S w x) = S.sum fun i => w i * f (x i) := by
  classical
  unfold atomicMeasure
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change ∫ z : ℝ, f z ∂(ENNReal.ofReal (w a) • Measure.dirac (x a) + atomicMeasure s w x) = _
    rw [integral_add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        (atomicMeasure_integrable s w x f),
      integral_smul_measure, ENNReal.toReal_ofReal (hw a (Finset.mem_insert_self a s)),
      smul_eq_mul, integral_dirac]
    congr 1
    exact ih (fun i hi => hw i (Finset.mem_insert_of_mem hi))

/-! ============================================================================
    SECTION 4: APPROXIMATING MEASURES, TIGHTNESS & PROKHOROV LIMIT
    ============================================================================ -/

private noncomputable def approxMeasure {T : ℝ} (hT : 0 < T) (r : ℝ → ℝ)
    (h_os : IsOSPositiveOn r T) (N : ℕ) (hN : 1 ≤ N) :
    { ν : FiniteMeasure ℝ //
        (ν : Measure ℝ) univ ≤ ENNReal.ofReal (r 0) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ 2 * N - 1 →
          Integrable (fun a : ℝ => Real.exp (-(k * (T / N)) * a)) (ν : Measure ℝ) ∧
          ∫ a : ℝ, Real.exp (-(k * (T / N)) * a) ∂(ν : Measure ℝ) = r (k * (T / N))) } := by
  classical
  let h : ℝ := T / N
  have hh_pos : 0 < h := div_pos hT (by exact_mod_cast hN)
  have hH0 : ∀ c : Fin (N + 1) → ℝ,
      0 ≤ ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), c i * c j * r ((i.val + j.val : ℕ) * h) := by
    intro c
    have hs : ∀ i : Fin (N + 1), (i.val : ℝ) * h ∈ Set.Icc 0 T := fun i => by
      refine ⟨by positivity, ?_⟩
      have hi : (i.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
      calc (i.val : ℝ) * (T / N) ≤ (N : ℝ) * (T / N) := mul_le_mul_of_nonneg_right hi hh_pos.le
        _ = T := mul_div_cancel₀ T (by positivity)
    convert h_os.real_quad_nonneg (N + 1) (fun i => (i.val : ℝ) * h) c hs using 2 with i
    refine Finset.sum_congr rfl fun j _ => ?_; congr 2; push_cast; ring
  have hH1 : ∀ c : Fin N → ℝ,
      0 ≤ ∑ i : Fin N, ∑ j : Fin N, c i * c j * r ((i.val + j.val + 1 : ℕ) * h) := by
    intro c
    have hs : ∀ i : Fin N, ((i.val : ℝ) + 1 / 2) * h ∈ Set.Icc 0 T := fun i => by
      refine ⟨by positivity, ?_⟩
      have hi : (i.val : ℝ) + 1 / 2 ≤ (N : ℝ) := by
        have : (i.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
        linarith
      calc ((i.val : ℝ) + 1 / 2) * (T / N) ≤ (N : ℝ) * (T / N) :=
            mul_le_mul_of_nonneg_right hi hh_pos.le
        _ = T := mul_div_cancel₀ T (by positivity)
    convert h_os.real_quad_nonneg N (fun i => ((i.val : ℝ) + 1 / 2) * h) c hs using 2 with i
    refine Finset.sum_congr rfl fun j _ => ?_; congr 2; push_cast; ring
  let hex := discrete_stieltjes_finite N hN (fun k => r (k * h)) hH0 hH1
  let d := hex.choose
  let w := hex.choose_spec.choose
  let lam := hex.choose_spec.choose_spec.choose
  have hw_nn : ∀ i : Fin d, 0 ≤ w i := hex.choose_spec.choose_spec.choose_spec.1
  have hlam_nn : ∀ i : Fin d, 0 ≤ lam i := hex.choose_spec.choose_spec.choose_spec.2.1
  have hmom : ∀ k : ℕ, k ≤ 2 * N - 1 → ∑ i : Fin d, w i * (lam i) ^ k = r (k * h) :=
    hex.choose_spec.choose_spec.choose_spec.2.2
  let S : Finset (Fin d) := Finset.univ.filter (fun i => 0 < lam i)
  let atom (i : Fin d) : ℝ := -(Real.log (lam i)) / h
  let μ : Measure ℝ := atomicMeasure S w atom
  haveI : IsFiniteMeasure μ := atomicMeasure_isFinite S w atom
  refine ⟨⟨μ, inferInstance⟩, ?_, ?_⟩
  · change μ univ ≤ ENNReal.ofReal (r 0)
    have h0 : ∑ i : Fin d, w i = r 0 := by simpa using hmom 0 (by omega)
    have hle : ∑ i ∈ S, w i ≤ r 0 := by
      rw [← h0]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hw_nn i
    rw [atomicMeasure_apply S w atom MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hw_nn i]
    exact ENNReal.ofReal_le_ofReal hle
  · intro k hk1 hk2
    refine ⟨atomicMeasure_integrable S w atom _, ?_⟩
    change ∫ a : ℝ, Real.exp (-(k * h) * a) ∂μ = r (k * h)
    rw [atomicMeasure_integral S w atom (fun i _ => hw_nn i)]
    have h_term : ∀ i ∈ S, w i * Real.exp (-(k * h) * atom i) = w i * (lam i) ^ k := by
      intro i hi
      have hpos : 0 < lam i := (Finset.mem_filter.mp hi).2
      congr 1; dsimp only [atom]
      rw [show -((k : ℝ) * h) * (-Real.log (lam i) / h) = (k : ℝ) * Real.log (lam i) by
        field_simp [hh_pos.ne'], Real.exp_nat_mul, Real.exp_log hpos]
    rw [Finset.sum_congr rfl h_term, ← hmom k hk2]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have h0 : lam i = 0 := le_antisymm
      (not_lt.mp fun hlt => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)) (hlam_nn i)
    simp [h0, zero_pow (Nat.ne_of_gt hk1)]

private theorem finiteMeasure_toReal_le_of_le_ofReal {μ : Measure ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : μ univ ≤ ENNReal.ofReal M) :
    (μ univ).toReal ≤ M :=
  le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top h) (by rw [ENNReal.toReal_ofReal hM])

/-- Helper: `e^{-t a} - min(e^{-t a}, L) ≤ e^{-δ (log L / t)} * e^{-(t+δ) a}`. -/
private theorem exp_trunc_tail_le {t δ L : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hL : 0 < L) (a : ℝ) :
    Real.exp (-t * a) - min (Real.exp (-t * a)) L ≤
      Real.exp (-δ * (Real.log L / t)) * Real.exp (-(t + δ) * a) := by
  by_cases hle : Real.exp (-t * a) ≤ L
  · rw [min_eq_left hle, sub_self]; positivity
  · have h_log : Real.log L < -t * a := by
      have := Real.log_lt_log hL (not_le.mp hle); rwa [Real.log_exp] at this
    have h_a : Real.log L / t < -a := (div_lt_iff₀' ht).mpr (by linarith)
    have h_exp : Real.exp (-t * a) ≤ Real.exp (-δ * (Real.log L / t)) * Real.exp (-(t + δ) * a) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    linarith [le_min (Real.exp_pos (-t * a)).le hL.le]

/-- Helper: pointwise bound on `|e^{-t₁ a} - e^{-t a}|` for `t ≤ t₁ ≤ t + δ/2`. -/
private theorem exp_shift_diff_le {t t₁ δ M : ℝ} (hδ : 0 < δ) (ht_lo : t ≤ t₁)
    (ht_hi : t₁ - t ≤ δ / 2) (hδt : δ / 2 ≤ t) (hM : 0 ≤ M) (a : ℝ) :
    ‖Real.exp (-t₁ * a) - Real.exp (-t * a)‖ ≤
      (Real.exp ((t₁ - t) * M) - 1) * (Real.exp (-t * a) + Real.exp (-t₁ * a)) +
      Real.exp (-(δ / 2) * M) * (Real.exp (-(t + δ) * a) + 1) := by
  rw [Real.norm_eq_abs]
  have hfac_nn : 0 ≤ Real.exp ((t₁ - t) * M) - 1 := by
    linarith [Real.one_le_exp (by nlinarith : 0 ≤ (t₁ - t) * M)]
  by_cases hMa : |a| ≤ M
  · have h1 : |Real.exp (-t₁ * a) - Real.exp (-t * a)| ≤
        (Real.exp ((t₁ - t) * M) - 1) * max (Real.exp (-t₁ * a)) (Real.exp (-t * a)) := by
      by_cases ha0 : 0 ≤ a
      · have hle_e : Real.exp (-t₁ * a) ≤ Real.exp (-t * a) := Real.exp_le_exp.mpr (by nlinarith)
        rw [abs_of_nonpos (by linarith), neg_sub, max_eq_right hle_e]
        have hpos : 0 < Real.exp ((t₁ - t) * a) := Real.exp_pos _
        have hge1 : 1 ≤ Real.exp ((t₁ - t) * a) := Real.one_le_exp (by nlinarith)
        have h_f : 1 - Real.exp (-(t₁ - t) * a) ≤ Real.exp ((t₁ - t) * M) - 1 := by
          have h1' : Real.exp ((t₁ - t) * a) ≤ Real.exp ((t₁ - t) * M) :=
            Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hMa).2])
          have hinv : Real.exp (-(t₁ - t) * a) = (Real.exp ((t₁ - t) * a))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
          rw [hinv]
          have hmul : Real.exp ((t₁ - t) * a) * (1 - (Real.exp ((t₁ - t) * a))⁻¹) =
              Real.exp ((t₁ - t) * a) - 1 := by field_simp [hpos.ne']
          nlinarith [sq_nonneg (Real.exp ((t₁ - t) * a) - 1)]
        have heq : Real.exp (-t * a) - Real.exp (-t₁ * a) =
            (1 - Real.exp (-(t₁ - t) * a)) * Real.exp (-t * a) := by
          rw [sub_mul, one_mul, ← Real.exp_add]; congr 2; ring
        rw [heq]; exact mul_le_mul_of_nonneg_right h_f (Real.exp_pos _).le
      · have ha_neg : a < 0 := not_le.mp ha0
        have hle_e : Real.exp (-t * a) ≤ Real.exp (-t₁ * a) := Real.exp_le_exp.mpr (by nlinarith)
        rw [abs_of_nonneg (by linarith), max_eq_left hle_e]
        have h_f : Real.exp ((t₁ - t) * (-a)) - 1 ≤ Real.exp ((t₁ - t) * M) - 1 := by
          linarith [Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hMa).1] : (t₁ - t) * (-a) ≤ (t₁ - t) * M)]
        have heq : Real.exp (-t₁ * a) - Real.exp (-t * a) =
            (Real.exp ((t₁ - t) * (-a)) - 1) * Real.exp (-t * a) := by
          rw [sub_mul, one_mul, ← Real.exp_add]; congr 2; ring
        rw [heq]; exact mul_le_mul h_f hle_e (Real.exp_pos _).le hfac_nn
    have hmax : max (Real.exp (-t₁ * a)) (Real.exp (-t * a)) ≤ Real.exp (-t * a) + Real.exp (-t₁ * a) :=
      max_le (by linarith [Real.exp_pos (-t * a)]) (by linarith [Real.exp_pos (-t₁ * a)])
    nlinarith [show 0 ≤ Real.exp (-(δ / 2) * M) * (Real.exp (-(t + δ) * a) + 1) by positivity]
  · have ha_gt : M < |a| := not_le.mp hMa
    have h_abs_max : |Real.exp (-t₁ * a) - Real.exp (-t * a)| ≤
        max (Real.exp (-t₁ * a)) (Real.exp (-t * a)) := by
      rw [abs_le]; constructor <;>
        linarith [Real.exp_pos (-t₁ * a), Real.exp_pos (-t * a),
          le_max_left (Real.exp (-t₁ * a)) (Real.exp (-t * a)),
          le_max_right (Real.exp (-t₁ * a)) (Real.exp (-t * a))]
    have h_tail : max (Real.exp (-t₁ * a)) (Real.exp (-t * a)) ≤
        Real.exp (-(δ / 2) * M) * (Real.exp (-(t + δ) * a) + 1) := by
      by_cases ha0 : 0 ≤ a
      · have ha_M : M < a := by rwa [abs_of_nonneg ha0] at ha_gt
        have hle_e : Real.exp (-t₁ * a) ≤ Real.exp (-t * a) := Real.exp_le_exp.mpr (by nlinarith)
        rw [max_eq_right hle_e]
        have h1 : Real.exp (-t * a) ≤ Real.exp (-(δ / 2) * M) := Real.exp_le_exp.mpr (by nlinarith)
        nlinarith [Real.exp_pos (-(δ / 2) * M), Real.exp_pos (-(t + δ) * a)]
      · have ha_neg : a < 0 := not_le.mp ha0
        have ha_M : M < -a := by rwa [abs_of_neg ha_neg] at ha_gt
        have hle_e : Real.exp (-t * a) ≤ Real.exp (-t₁ * a) := Real.exp_le_exp.mpr (by nlinarith)
        rw [max_eq_left hle_e]
        have h1 : Real.exp (-t₁ * a) ≤ Real.exp (-(δ / 2) * M) * Real.exp (-(t + δ) * a) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        nlinarith [Real.exp_pos (-(δ / 2) * M)]
    nlinarith [mul_nonneg hfac_nn (show 0 ≤ Real.exp (-t * a) + Real.exp (-t₁ * a) by positivity)]

set_option maxHeartbeats 800000 in
/-- **Widder's (1934) Representation Theorem** for continuous OS-positive functions
    on `[0, 2T]` (errata-free: covers BOTH closed endpoints `0` and `2T`). -/
theorem widder_os_positive_rep {T : ℝ} (hT : 0 < T) (r : ℝ → ℝ)
    (h_cont : ContinuousOn r (Set.Icc 0 (2 * T)))
    (h_os : IsOSPositiveOn r T) :
    ∃ ν : Measure ℝ,
      IsFiniteMeasure ν ∧
      (∀ t ∈ Set.Icc 0 (2 * T), Integrable (fun a : ℝ => Real.exp (-t * a)) ν) ∧
      (∀ t ∈ Set.Icc 0 (2 * T), r t = ∫ a : ℝ, Real.exp (-t * a) ∂ν) := by
  set M_r : ℝ := max (r 0) (r (2 * T))
  have hr0_nn : 0 ≤ r 0 := h_os.nonneg ⟨le_rfl, by linarith⟩
  have hMr_nn : 0 ≤ M_r := le_trans hr0_nn (le_max_left _ _)
  let M_nn : ℝ≥0 := ⟨M_r, hMr_nn⟩
  let seq (n : ℕ) := approxMeasure hT r h_os (n + 1) (Nat.succ_pos n)
  let νseq (n : ℕ) : FiniteMeasure ℝ := (seq n).1
  have h_r_le : ∀ t ∈ Set.Icc 0 (2 * T), r t ≤ M_r :=
    fun t ht => h_os.le_max_endpoints hT h_cont ht
  have h_mass_le : ∀ n, ((νseq n : Measure ℝ) univ).toReal ≤ M_r := fun n =>
    finiteMeasure_toReal_le_of_le_ofReal hMr_nn
      (le_trans (seq n).2.1 (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hmass : ∀ n, (νseq n).mass ≤ M_nn := fun n => by
    change ((νseq n : Measure ℝ) univ).toNNReal ≤ M_nn
    rw [← NNReal.coe_le_coe]
    exact h_mass_le n
  -- Step 1: Uniform left tail
  have h_left_tail : ∀ (n : ℕ) (R : ℝ), 0 < R →
      ((νseq n : Measure ℝ) (Set.Iio (-R))).toReal ≤ Real.exp (-T * R) * M_r := by
    intro n R hR
    set k : ℕ := 2 * (n + 1) - 1
    set s : ℝ := (k : ℝ) * (T / ((n + 1 : ℕ) : ℝ))
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hTs : T ≤ s := by
      have hk_ge : ((n + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ k)
      calc T = ((n + 1 : ℕ) : ℝ) * (T / ((n + 1 : ℕ) : ℝ)) := (mul_div_cancel₀ T hn_pos.ne').symm
        _ ≤ s := mul_le_mul_of_nonneg_right hk_ge (by positivity)
    have hs_mem : s ∈ Set.Icc 0 (2 * T) := by
      refine ⟨by linarith, ?_⟩
      have hk_le : (k : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * (n + 1))
      calc s ≤ (2 * ((n + 1 : ℕ) : ℝ)) * (T / ((n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hk_le (by positivity)
        _ = 2 * T := by field_simp [hn_pos.ne']
    have ⟨h_int, h_eq⟩ := (seq n).2.2 k (by omega) le_rfl
    have h_markov : Real.exp (T * R) * ((νseq n : Measure ℝ) (Set.Iio (-R))).toReal ≤ r s := by
      rw [← h_eq]
      calc Real.exp (T * R) * ((νseq n : Measure ℝ) (Set.Iio (-R))).toReal
          = ∫ a : ℝ, (Set.Iio (-R)).indicator (fun _ => Real.exp (T * R)) a ∂(νseq n : Measure ℝ) := by
            rw [integral_indicator_const _ measurableSet_Iio, smul_eq_mul, mul_comm]; rfl
        _ ≤ ∫ a : ℝ, Real.exp (-s * a) ∂(νseq n : Measure ℝ) :=
            integral_mono ((integrable_const _).indicator measurableSet_Iio) h_int fun a => by
              by_cases ha : a ∈ Set.Iio (-R)
              · simp only [Set.indicator_of_mem ha]; exact Real.exp_le_exp.mpr (by nlinarith [Set.mem_Iio.mp ha])
              · simp only [Set.indicator_of_notMem ha]; exact (Real.exp_pos _).le
    calc ((νseq n : Measure ℝ) (Set.Iio (-R))).toReal
        ≤ Real.exp (-(T * R)) * r s := by
          rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]; exact h_markov
      _ ≤ Real.exp (-T * R) * M_r := by
          rw [neg_mul]; exact mul_le_mul_of_nonneg_left (h_r_le s hs_mem) (Real.exp_pos _).le
  -- Step 2: Uniform tightness on ℝ via continuity at 0
  have h_tight_aux : ∀ η : ℝ, 0 < η → ∃ R : ℝ, 0 < R ∧
      ∀ n : ℕ, ((νseq n : Measure ℝ) (Set.Icc (-R) R)ᶜ).toReal ≤ η := by
    intro η hη
    have h_exp_zero : Tendsto (fun M : ℝ => Real.exp (-(T / 2) * M) * M_r) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by linarith : -(T / 2) < 0) tendsto_id)).mul_const M_r
    obtain ⟨M, _hM_pos, hM_bnd⟩ : ∃ M : ℝ, 0 < M ∧ Real.exp (-(T / 2) * M) * M_r ≤ η / 16 := by
      obtain ⟨M, h1, h2⟩ := ((h_exp_zero.eventually (Iic_mem_nhds (by linarith : 0 < η / 16))).and
        (eventually_gt_atTop (0 : ℝ))).exists
      exact ⟨M, h2, h1⟩
    obtain ⟨δ₁, hδ₁, hδ₁_bnd⟩ := Metric.continuousWithinAt_iff.mp
      (h_cont.continuousWithinAt (⟨le_rfl, by linarith⟩ : (0 : ℝ) ∈ Set.Icc 0 (2 * T))) (η / 8) (by linarith)
    have h_eM : Tendsto (fun ε : ℝ => (Real.exp (2 * ε * M) - 1) * M_r) (𝓝 0) (𝓝 0) := by
      simpa using (by fun_prop : Continuous fun ε : ℝ => (Real.exp (2 * ε * M) - 1) * M_r).tendsto 0
    obtain ⟨δ₂, hδ₂, hδ₂_bnd⟩ := Metric.tendsto_nhds_nhds.mp h_eM (η / 16) (by linarith)
    set ε : ℝ := min (min (T / 4) (δ₁ / 3)) (δ₂ / 2)
    have hε_pos : 0 < ε := by positivity
    have hε_T4 : ε ≤ T / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hr_diff : ∀ t : ℝ, 0 ≤ t → t ≤ 2 * ε → r 0 - r t ≤ η / 8 := by
      intro t ht0 ht1
      have h2ε : 2 * ε < δ₁ := by
        have : ε ≤ δ₁ / 3 := le_trans (min_le_left (min (T / 4) (δ₁ / 3)) (δ₂ / 2)) (min_le_right _ _)
        linarith
      have hd : dist t 0 < δ₁ := by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]; linarith
      have := hδ₁_bnd ⟨ht0, by linarith⟩ hd
      rw [Real.dist_eq] at this; linarith [(abs_le.mp this.le).1]
    have heM_diff : (Real.exp (2 * ε * M) - 1) * M_r ≤ η / 16 := by
      have hd : dist ε 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        linarith [min_le_right (min (T / 4) (δ₁ / 3)) (δ₂ / 2)]
      have := hδ₂_bnd hd; rw [Real.dist_eq, sub_zero] at this; linarith [(abs_le.mp this.le).2]
    let N₀ : ℕ := Nat.ceil (T / ε)
    have h_R_zero : Tendsto (fun R : ℝ => Real.exp (-T * R) * M_r) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by linarith : -T < 0) tendsto_id)).mul_const M_r
    obtain ⟨R₁, hR₁_pos, hR₁_bnd⟩ : ∃ R₁ : ℝ, 0 < R₁ ∧ Real.exp (-T * R₁) * M_r ≤ η / 2 := by
      obtain ⟨R₁, h1, h2⟩ := ((h_R_zero.eventually (Iic_mem_nhds (by linarith : 0 < η / 2))).and
        (eventually_gt_atTop (0 : ℝ))).exists
      exact ⟨R₁, h2, h1⟩
    set R₂ : ℝ := max (Real.log 2 / ε) 1
    have h_one_sub : Real.exp (-ε * R₂) ≤ 1 / 2 := by
      have h2 : Real.log 2 ≤ ε * R₂ := by
        have := mul_le_mul_of_nonneg_left (le_max_left (Real.log 2 / ε) 1) hε_pos.le
        rwa [mul_div_cancel₀ _ hε_pos.ne'] at this
      rw [show -ε * R₂ = -(ε * R₂) by ring, Real.exp_neg]
      have he : (2 : ℝ) ≤ Real.exp (ε * R₂) := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]; exact Real.exp_le_exp.mpr h2
      simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) he
    have h_half_bnd : ∀ n : ℕ, N₀ ≤ n → ((νseq n : Measure ℝ) (Set.Ioi R₂)).toReal ≤ η / 2 := by
      intro n hn
      set h : ℝ := T / ((n + 1 : ℕ) : ℝ)
      have hh_pos : 0 < h := div_pos hT (by positivity)
      have hh_le_ε : h ≤ ε := by
        dsimp only [h]; rw [div_le_iff₀ (by positivity)]
        have h12 : T / ε ≤ ((n + 1 : ℕ) : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : N₀ ≤ n + 1))
        have := mul_le_mul_of_nonneg_left h12 hε_pos.le
        rwa [mul_div_cancel₀ _ hε_pos.ne'] at this
      set k : ℕ := Nat.ceil (ε / h)
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
      have hkh_lo : ε ≤ (k : ℝ) * h := by
        have := mul_le_mul_of_nonneg_right (Nat.le_ceil (ε / h)) hh_pos.le
        rwa [div_mul_cancel₀ _ hh_pos.ne'] at this
      have hkh_hi : (k : ℝ) * h ≤ 2 * ε := by
        have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ ε / h)).le hh_pos.le
        rw [show (ε / h + 1) * h = ε + h by field_simp [hh_pos.ne']] at this; linarith
      have hk2 : k ≤ 2 * (n + 1) - 1 := by
        have hlt : (k : ℝ) * h < 2 * T := by linarith
        have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hlt_nat : k < 2 * (n + 1) := by
          have : (k : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) := by
            have := mul_lt_mul_of_pos_right hlt hn_pos
            dsimp only [h] at this; field_simp [hn_pos.ne'] at this; nlinarith
          exact_mod_cast this
        omega
      set t : ℝ := (k : ℝ) * h
      have ⟨h_int_t, h_eq_t⟩ := (seq n).2.2 k hk1 hk2
      have h_int_one : Integrable (fun _ : ℝ => (1 : ℝ)) (νseq n : Measure ℝ) := integrable_const 1
      have h_diff_int : Integrable (fun a : ℝ => 1 - Real.exp (-t * a)) (νseq n : Measure ℝ) :=
        h_int_one.sub h_int_t
      have h_lhs : ((1 : ℝ) / 2) * ((νseq n : Measure ℝ) (Set.Ioi R₂)).toReal ≤
          ∫ a : ℝ, (Set.Ioi R₂).indicator (fun a => 1 - Real.exp (-t * a)) a ∂(νseq n : Measure ℝ) := by
        calc ((1 : ℝ) / 2) * ((νseq n : Measure ℝ) (Set.Ioi R₂)).toReal
            = ∫ a : ℝ, (Set.Ioi R₂).indicator (fun _ => (1 : ℝ) / 2) a ∂(νseq n : Measure ℝ) := by
              rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_comm]; rfl
          _ ≤ ∫ a : ℝ, (Set.Ioi R₂).indicator (fun a => 1 - Real.exp (-t * a)) a ∂(νseq n : Measure ℝ) :=
              integral_mono ((integrable_const _).indicator measurableSet_Ioi)
                (h_diff_int.indicator measurableSet_Ioi) fun a => by
                by_cases ha : a ∈ Set.Ioi R₂
                · simp only [Set.indicator_of_mem ha]
                  have hR2_pos : 0 < R₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
                  have := Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ioi.mp ha, hkh_lo, hR2_pos, hε_pos] : -t * a ≤ -ε * R₂)
                  linarith [h_one_sub]
                · simp only [Set.indicator_of_notMem ha, le_refl]
      have h_split :
          ∫ a : ℝ, (Set.Ioi R₂).indicator (fun a => 1 - Real.exp (-t * a)) a ∂(νseq n : Measure ℝ) ≤
            (∫ a : ℝ, (1 - Real.exp (-t * a)) ∂(νseq n : Measure ℝ)) +
              ∫ a : ℝ, (Set.Iio 0).indicator (fun a => Real.exp (-t * a) - 1) a ∂(νseq n : Measure ℝ) := by
        rw [← integral_add h_diff_int
          ((show Integrable (fun a : ℝ => Real.exp (-t * a) - 1) (νseq n : Measure ℝ) from h_int_t.sub h_int_one).indicator measurableSet_Iio)]
        refine integral_mono (h_diff_int.indicator measurableSet_Ioi)
          (h_diff_int.add ((show Integrable (fun a : ℝ => Real.exp (-t * a) - 1) (νseq n : Measure ℝ) from h_int_t.sub h_int_one).indicator measurableSet_Iio))
          fun a => ?_
        dsimp only [Pi.add_apply]
        by_cases ha0 : a < 0
        · have haR : a ∉ Set.Ioi R₂ := fun hlt => by
            linarith [Set.mem_Ioi.mp hlt, le_max_right (Real.log 2 / ε) 1]
          simp only [Set.indicator_of_notMem haR, Set.indicator_of_mem (Set.mem_Iio.mpr ha0)]; linarith
        · by_cases haR : a ∈ Set.Ioi R₂
          · simp only [Set.indicator_of_mem haR, Set.indicator_of_notMem (show a ∉ Set.Iio 0 from ha0)]; linarith
          · simp only [Set.indicator_of_notMem haR, Set.indicator_of_notMem (show a ∉ Set.Iio 0 from ha0)]
            linarith [Real.exp_le_one_iff.mpr (by nlinarith [not_lt.mp ha0] : -t * a ≤ 0)]
      have h_first : ∫ a : ℝ, (1 - Real.exp (-t * a)) ∂(νseq n : Measure ℝ) ≤ η / 8 := by
        rw [integral_sub h_int_one h_int_t, integral_const, smul_eq_mul, mul_one, h_eq_t]
        have hm : ((νseq n : Measure ℝ) univ).toReal ≤ r 0 :=
          finiteMeasure_toReal_le_of_le_ofReal hr0_nn (seq n).2.1
        change ((νseq n : Measure ℝ) univ).toReal - r t ≤ η / 8
        linarith [hr_diff t (by linarith) hkh_hi]
      set ktop : ℕ := 2 * (n + 1) - 1
      set stop : ℝ := (ktop : ℝ) * h
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hT_le_stop : T ≤ stop := by
        have hk_ge : ((n + 1 : ℕ) : ℝ) ≤ (ktop : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ ktop)
        calc T = ((n + 1 : ℕ) : ℝ) * (T / ((n + 1 : ℕ) : ℝ)) := (mul_div_cancel₀ T hn_pos.ne').symm
          _ ≤ stop := mul_le_mul_of_nonneg_right hk_ge (by positivity)
      have hstop_mem : stop ∈ Set.Icc 0 (2 * T) := by
        refine ⟨by linarith, ?_⟩
        have hk_le : (ktop : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ktop ≤ 2 * (n + 1))
        calc stop ≤ (2 * ((n + 1 : ℕ) : ℝ)) * (T / ((n + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hk_le (by positivity)
          _ = 2 * T := by field_simp [hn_pos.ne']
      have ⟨h_int_top, h_eq_top⟩ := (seq n).2.2 ktop (by omega) le_rfl
      have h_second :
          ∫ a : ℝ, (Set.Iio 0).indicator (fun a => Real.exp (-t * a) - 1) a ∂(νseq n : Measure ℝ) ≤
            η / 8 := by
        have h_mono :
            ∫ a : ℝ, (Set.Iio 0).indicator (fun a => Real.exp (-t * a) - 1) a ∂(νseq n : Measure ℝ) ≤
            ∫ a : ℝ, ((Real.exp (2 * ε * M) - 1) +
              Real.exp (-(T / 2) * M) * Real.exp (-stop * a)) ∂(νseq n : Measure ℝ) :=
          integral_mono
            ((show Integrable (fun a : ℝ => Real.exp (-t * a) - 1) (νseq n : Measure ℝ) from
              h_int_t.sub h_int_one).indicator measurableSet_Iio)
            ((integrable_const _).add (h_int_top.const_mul _)) fun a => by
            have hc1 : 0 ≤ Real.exp (2 * ε * M) - 1 := by linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * ε * M)]
            by_cases ha : a ∈ Set.Iio 0
            · rw [Set.indicator_of_mem ha]
              by_cases hMa : -M ≤ a
              · have := Real.exp_le_exp.mpr (by nlinarith [Set.mem_Iio.mp ha] : -t * a ≤ 2 * ε * M)
                linarith [show 0 ≤ Real.exp (-(T / 2) * M) * Real.exp (-stop * a) by positivity]
              · have h1 : Real.exp (-t * a) ≤ Real.exp (-(T / 2) * M) * Real.exp (-stop * a) := by
                  rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [not_le.mp hMa])
                linarith
            · rw [Set.indicator_of_notMem ha]
              linarith [show 0 ≤ Real.exp (-(T / 2) * M) * Real.exp (-stop * a) by positivity]
        rw [integral_add (integrable_const _) (h_int_top.const_mul _),
          integral_const, smul_eq_mul, integral_const_mul, h_eq_top] at h_mono
        have h_t1 : ((νseq n : Measure ℝ) univ).toReal * (Real.exp (2 * ε * M) - 1) ≤ η / 16 := by
          calc ((νseq n : Measure ℝ) univ).toReal * (Real.exp (2 * ε * M) - 1)
              ≤ M_r * (Real.exp (2 * ε * M) - 1) :=
                mul_le_mul_of_nonneg_right (h_mass_le n) (by linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * ε * M)])
            _ = (Real.exp (2 * ε * M) - 1) * M_r := mul_comm _ _
            _ ≤ η / 16 := heM_diff
        have h_t2 : Real.exp (-(T / 2) * M) * r stop ≤ η / 16 :=
          le_trans (mul_le_mul_of_nonneg_left (h_r_le stop hstop_mem) (Real.exp_pos _).le) hM_bnd
        have h_real : (νseq n : Measure ℝ).real univ = ((νseq n : Measure ℝ) univ).toReal := rfl
        rw [h_real] at h_mono
        linarith
      linarith
    have h_fin_R : ∀ m : ℕ, ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ n < m, ((νseq n : Measure ℝ) (Set.Icc (-r₀) r₀)ᶜ).toReal ≤ η := by
      intro m; induction m with
      | zero => exact ⟨1, one_pos, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
      | succ m ih =>
        obtain ⟨r₀, hr₀, hb₀⟩ := ih
        have h_inter : (⋂ k : ℕ, (Set.Icc (-(k : ℝ)) (k : ℝ))ᶜ) = ∅ := by
          rw [← compl_iUnion, show (⋃ k : ℕ, Set.Icc (-(k : ℝ)) (k : ℝ)) = univ by
            ext x; simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
            exact ⟨Nat.ceil |x|, by linarith [Nat.le_ceil |x|, (abs_le.mp (le_refl |x|)).1],
              by linarith [Nat.le_ceil |x|, (abs_le.mp (le_refl |x|)).2]⟩, compl_univ]
        have h_anti : Antitone (fun k : ℕ => (Set.Icc (-(k : ℝ)) (k : ℝ))ᶜ) := by
          intro a b hab x hx hxb
          have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
          exact hx ⟨by linarith [hxb.1], by linarith [hxb.2]⟩
        have h_nat : Tendsto (fun k : ℕ => (νseq m : Measure ℝ) (Set.Icc (-(k : ℝ)) (k : ℝ))ᶜ) atTop (𝓝 0) := by
          have := tendsto_measure_iInter_atTop
            (fun k : ℕ => (measurableSet_Icc (a := -(k : ℝ)) (b := k)).compl.nullMeasurableSet)
            h_anti ⟨0, measure_ne_top (νseq m : Measure ℝ) _⟩
          rwa [h_inter, measure_empty] at this
        have h_nat_r : Tendsto (fun k : ℕ => ((νseq m : Measure ℝ) (Set.Icc (-(k : ℝ)) (k : ℝ))ᶜ).toReal) atTop (𝓝 0) := by
          simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_nat
        obtain ⟨k₁, hk₁⟩ := (h_nat_r.eventually (Iic_mem_nhds hη)).exists
        set r₁ : ℝ := max (k₁ : ℝ) 1
        refine ⟨max r₀ r₁, lt_of_lt_of_le hr₀ (le_max_left _ _), fun n hn => ?_⟩
        by_cases hnm : n = m
        · subst hnm
          exact le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono
            (show (Set.Icc (-max r₀ r₁) (max r₀ r₁))ᶜ ⊆ (Set.Icc (-(k₁ : ℝ)) (k₁ : ℝ))ᶜ from
              fun x hx hxr => hx ⟨by linarith [le_max_left (k₁ : ℝ) 1, le_max_right r₀ r₁, hxr.1],
                by linarith [le_max_left (k₁ : ℝ) 1, le_max_right r₀ r₁, hxr.2]⟩))) hk₁
        · exact le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono
            (show (Set.Icc (-max r₀ r₁) (max r₀ r₁))ᶜ ⊆ (Set.Icc (-r₀) r₀)ᶜ from
              fun x hx hxr => hx ⟨by linarith [le_max_left r₀ r₁, hxr.1],
                by linarith [le_max_left r₀ r₁, hxr.2]⟩))) (hb₀ n (by omega))
    obtain ⟨R₀, hR₀_pos, hR₀_bnd⟩ := h_fin_R N₀
    refine ⟨max (max R₁ R₂) R₀, lt_of_lt_of_le hR₀_pos (le_max_right _ _), fun n => ?_⟩
    set R := max (max R₁ R₂) R₀
    by_cases hn : N₀ ≤ n
    · have hsub : (Set.Icc (-R) R)ᶜ ⊆ Set.Iio (-R₁) ∪ Set.Ioi R₂ := by
        intro x hx
        by_contra hnot
        have hnot1 : ¬ x < -R₁ := fun h => hnot (Or.inl h)
        have hnot2 : ¬ R₂ < x := fun h => hnot (Or.inr h)
        have hR1 : R₁ ≤ R := le_trans (le_max_left R₁ R₂) (le_max_left _ R₀)
        have hR2 : R₂ ≤ R := le_trans (le_max_right R₁ R₂) (le_max_left _ R₀)
        exact hx ⟨by linarith [not_lt.mp hnot1], by linarith [not_lt.mp hnot2]⟩
      have h1 : ((νseq n : Measure ℝ) (Set.Icc (-R) R)ᶜ).toReal ≤
          ((νseq n : Measure ℝ) (Set.Iio (-R₁))).toReal +
          ((νseq n : Measure ℝ) (Set.Ioi R₂)).toReal := by
        calc ((νseq n : Measure ℝ) (Set.Icc (-R) R)ᶜ).toReal
            ≤ ((νseq n : Measure ℝ) (Set.Iio (-R₁)) + (νseq n : Measure ℝ) (Set.Ioi R₂)).toReal :=
              ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
                (le_trans (measure_mono hsub) (measure_union_le _ _))
          _ = _ := ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
      linarith [h_left_tail n R₁ hR₁_pos, h_half_bnd n hn]
    · exact le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono
        (show (Set.Icc (-R) R)ᶜ ⊆ (Set.Icc (-R₀) R₀)ᶜ from fun x hx hxr =>
          hx ⟨by linarith [le_max_right (max R₁ R₂) R₀, hxr.1],
              by linarith [le_max_right (max R₁ R₂) R₀, hxr.2]⟩))) (hR₀_bnd n (not_le.mp hn))
  -- Step 3: Prokhorov compactness
  choose Rseq _hRpos hRbnd using fun m : ℕ => h_tight_aux (1 / (m + 1 : ℝ)) (by positivity)
  let K : ℕ → Set ℝ := fun m => Set.Icc (-(Rseq m)) (Rseq m)
  let u : ℕ → ℝ≥0 := fun m => ⟨1 / (m + 1 : ℝ), by positivity⟩
  have hu_tend : Tendsto u atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    change Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 (0 : ℝ))
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hcomp : IsCompact {μ : FiniteMeasure ℝ | μ.mass ≤ M_nn ∧ ∀ m, μ (K m)ᶜ ≤ u m} :=
    isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le M_nn hu_tend
      (fun _ => isCompact_Icc) (Or.inl inferInstance)
  have hmem_set : ∀ n, νseq n ∈ {μ : FiniteMeasure ℝ | μ.mass ≤ M_nn ∧ ∀ m, μ (K m)ᶜ ≤ u m} :=
    fun n => ⟨hmass n, fun m => by
      change ((νseq n : Measure ℝ) (K m)ᶜ).toNNReal ≤ u m
      rw [← NNReal.coe_le_coe]
      exact hRbnd m n⟩
  obtain ⟨ν, hν_mem, hclust⟩ := hcomp.exists_clusterPt (f := Filter.map νseq atTop)
    (le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall hmem_set)))
  let F : Filter ℕ := atTop ⊓ Filter.comap νseq (𝓝 ν)
  have : F.NeBot := by
    rw [Filter.neBot_iff]; intro hbot
    have hdisj : Disjoint (𝓝 ν) (Filter.map νseq atTop) := by
      rw [Filter.disjoint_iff]
      rcases Filter.mem_inf_iff.mp (Filter.empty_mem_iff_bot.mpr hbot) with ⟨A, hA, B, hB, hAB⟩
      rcases Filter.mem_comap.mp hB with ⟨U, hU, hUB⟩
      refine ⟨U, hU, νseq '' A, Filter.image_mem_map hA, Set.disjoint_left.mpr ?_⟩
      rintro x hxU ⟨n, hnA, rfl⟩
      have : n ∈ A ∩ B := ⟨hnA, hUB hxU⟩
      rw [← hAB] at this; exact this
    exact hclust.neBot.ne hdisj.eq_bot
  have hF_le : F ≤ atTop := inf_le_left
  have hF_tend : Tendsto νseq F (𝓝 ν) := tendsto_comap.mono_left inf_le_right
  -- Step 4: Uniform exponential moment bound
  have h_unif_exp_int : ∀ t : ℝ, 0 < t → t < 2 * T →
      ∀ᶠ n in atTop,
        Integrable (fun a : ℝ => Real.exp (-t * a)) (νseq n : Measure ℝ) ∧
        ∫ a : ℝ, Real.exp (-t * a) ∂(νseq n : Measure ℝ) ≤ 2 * M_r := by
    intro t ht0 ht2
    set δ : ℝ := min (t / 2) ((2 * T - t) / 2)
    have hδ_pos : 0 < δ := by positivity
    filter_upwards [eventually_ge_atTop (Nat.ceil (T / δ) + 1)] with n hn
    set h : ℝ := T / ((n + 1 : ℕ) : ℝ)
    have hh_pos : 0 < h := div_pos hT (by positivity)
    have hh_le : h ≤ δ := by
      dsimp only [h]; rw [div_le_iff₀ (by positivity)]
      have h12 : T / δ ≤ ((n + 1 : ℕ) : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (T / δ) ≤ n + 1))
      have := mul_le_mul_of_nonneg_left h12 hδ_pos.le
      rwa [mul_div_cancel₀ _ hδ_pos.ne'] at this
    set k : ℕ := Nat.ceil (t / h)
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    have hkh_lo : t ≤ (k : ℝ) * h := by
      have := mul_le_mul_of_nonneg_right (Nat.le_ceil (t / h)) hh_pos.le
      rwa [div_mul_cancel₀ _ hh_pos.ne'] at this
    have hkh_hi : (k : ℝ) * h ≤ t + δ := by
      have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ t / h)).le hh_pos.le
      rw [show (t / h + 1) * h = t + h by field_simp [hh_pos.ne']] at this; linarith
    have hk2 : k ≤ 2 * (n + 1) - 1 := by
      have hlt : (k : ℝ) * h < 2 * T := by linarith [min_le_right (t / 2) ((2 * T - t) / 2)]
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlt_nat : k < 2 * (n + 1) := by
        have : (k : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) := by
          have := mul_lt_mul_of_pos_right hlt hn_pos
          dsimp only [h] at this; field_simp [hn_pos.ne'] at this; nlinarith
        exact_mod_cast this
      omega
    have ⟨h_int_k, h_eq_k⟩ := (seq n).2.2 k hk1 hk2
    have h_dom : ∀ a : ℝ, Real.exp (-t * a) ≤ 1 + Real.exp (-((k : ℝ) * h) * a) := fun a => by
      by_cases ha : 0 ≤ a
      · linarith [Real.exp_le_one_iff.mpr (by nlinarith : -t * a ≤ 0), Real.exp_pos (-((k : ℝ) * h) * a)]
      · linarith [Real.exp_le_exp.mpr (by nlinarith : -t * a ≤ -((k : ℝ) * h) * a)]
    have h_int_t : Integrable (fun a : ℝ => Real.exp (-t * a)) (νseq n : Measure ℝ) :=
      ((integrable_const (1 : ℝ)).add h_int_k).mono' (by fun_prop)
        (Eventually.of_forall fun a => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact h_dom a)
    refine ⟨h_int_t, ?_⟩
    have h_mono :
        ∫ a : ℝ, Real.exp (-t * a) ∂(νseq n : Measure ℝ) ≤
        ∫ a : ℝ, ((1 : ℝ) + Real.exp (-((k : ℝ) * h) * a)) ∂(νseq n : Measure ℝ) :=
      integral_mono h_int_t ((integrable_const (1 : ℝ)).add h_int_k) h_dom
    rw [integral_add (integrable_const 1) h_int_k, integral_const, smul_eq_mul, mul_one, h_eq_k] at h_mono
    have hkh_mem : (k : ℝ) * h ∈ Set.Icc 0 (2 * T) :=
      ⟨by positivity, by linarith [min_le_right (t / 2) ((2 * T - t) / 2)]⟩
    have h_real : (νseq n : Measure ℝ).real univ = ((νseq n : Measure ℝ) univ).toReal := rfl
    linarith [h_mass_le n, h_r_le ((k : ℝ) * h) hkh_mem]
  -- Step 5: Exact identity on the open interval (0, 2T)
  have h_open : ∀ t : ℝ, 0 < t → t < 2 * T →
      Integrable (fun a : ℝ => Real.exp (-t * a)) (ν : Measure ℝ) ∧
      r t = ∫ a : ℝ, Real.exp (-t * a) ∂(ν : Measure ℝ) := by
    intro t ht0 ht2
    set δ : ℝ := min (t / 2) ((2 * T - t) / 2)
    have hδ_pos : 0 < δ := by positivity
    have h_int_ν : ∀ s : ℝ, 0 < s → s < 2 * T →
        Integrable (fun a : ℝ => Real.exp (-s * a)) (ν : Measure ℝ) ∧
        ∫ a : ℝ, Real.exp (-s * a) ∂(ν : Measure ℝ) ≤ 2 * M_r := by
      intro s hs0 hs2
      have h_trunc : ∀ L : ℕ, ∫ a : ℝ, min (Real.exp (-s * a)) (L : ℝ) ∂(ν : Measure ℝ) ≤ 2 * M_r := by
        intro L
        let g : BoundedContinuousFunction ℝ ℝ :=
          BoundedContinuousFunction.mkOfBound ⟨fun a => min (Real.exp (-s * a)) (L : ℝ), by fun_prop⟩ L
            (fun a b => by
              rw [Real.dist_eq, abs_le]; dsimp only [ContinuousMap.coe_mk]
              have h1 := le_min (Real.exp_pos (-s * a)).le (Nat.cast_nonneg L)
              have h2 := le_min (Real.exp_pos (-s * b)).le (Nat.cast_nonneg L)
              have h3 := min_le_right (Real.exp (-s * a)) (L : ℝ)
              have h4 := min_le_right (Real.exp (-s * b)) (L : ℝ)
              constructor <;> linarith)
        have h_lim := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hF_tend) g
        have h_ev : ∀ᶠ n in F, ∫ a : ℝ, g a ∂(νseq n : Measure ℝ) ≤ 2 * M_r := by
          filter_upwards [hF_le (h_unif_exp_int s hs0 hs2)] with n ⟨hint, hbnd⟩
          exact le_trans (integral_mono (g.integrable _) hint fun a => min_le_left _ _) hbnd
        exact le_of_tendsto h_lim h_ev
      have h_lint : ∫⁻ a : ℝ, ENNReal.ofReal (Real.exp (-s * a)) ∂(ν : Measure ℝ) ≤ ENNReal.ofReal (2 * M_r) := by
        have h_sup : (fun a : ℝ => ENNReal.ofReal (Real.exp (-s * a))) =
            fun a : ℝ => ⨆ L : ℕ, ENNReal.ofReal (min (Real.exp (-s * a)) (L : ℝ)) := by
          ext a; refine le_antisymm ?_ (iSup_le fun L => ENNReal.ofReal_le_ofReal (min_le_left _ _))
          refine le_trans ?_ (le_iSup (fun L : ℕ => ENNReal.ofReal (min (Real.exp (-s * a)) (L : ℝ)))
            (Nat.ceil (Real.exp (-s * a))))
          rw [min_eq_left (Nat.le_ceil _)]
        rw [h_sup, lintegral_iSup
          (fun L => (by fun_prop : Continuous fun a => min (Real.exp (-s * a)) (L : ℝ)).measurable.ennreal_ofReal)
          (fun a b hab x => ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hab)))]
        refine iSup_le fun L => ?_
        have h_int_L : Integrable (fun a : ℝ => min (Real.exp (-s * a)) (L : ℝ)) (ν : Measure ℝ) :=
          (integrable_const (L : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun a => by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Real.exp_pos _).le (Nat.cast_nonneg L))]
            exact min_le_right _ _)
        rw [← ofReal_integral_eq_lintegral_ofReal h_int_L
          (Eventually.of_forall fun a => le_min (Real.exp_pos _).le (Nat.cast_nonneg L))]
        exact ENNReal.ofReal_le_ofReal (h_trunc L)
      have h_int : Integrable (fun a : ℝ => Real.exp (-s * a)) (ν : Measure ℝ) := by
        refine ⟨(by fun_prop : Continuous fun a : ℝ => Real.exp (-s * a)).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have : (fun a : ℝ => ‖Real.exp (-s * a)‖ₑ) = fun a : ℝ => ENNReal.ofReal (Real.exp (-s * a)) := by
          ext a; rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        rw [this]; exact lt_of_le_of_lt h_lint ENNReal.ofReal_lt_top
      refine ⟨h_int, ?_⟩
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_lint
      rw [← ofReal_integral_eq_lintegral_ofReal h_int (Eventually.of_forall fun a => (Real.exp_pos _).le),
        ENNReal.toReal_ofReal (integral_nonneg fun a => (Real.exp_pos _).le),
        ENNReal.toReal_ofReal (by linarith)] at this
      exact this
    have ⟨h_int_t, _⟩ := h_int_ν t ht0 ht2
    have htd_hi : t + δ < 2 * T := by linarith [min_le_right (t / 2) ((2 * T - t) / 2)]
    have ⟨h_int_td, h_bnd_td⟩ := h_int_ν (t + δ) (by linarith) htd_hi
    refine ⟨h_int_t, eq_of_forall_dist_le fun ε hε => ?_⟩
    rw [Real.dist_eq]
    have h_tail_lim : Tendsto (fun L : ℝ => Real.exp (-δ * (Real.log L / t)) * (2 * M_r)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by linarith : -δ < 0)
          (Real.tendsto_log_atTop.atTop_div_const ht0))).mul_const (2 * M_r)
    obtain ⟨L_r, hL_bnd, _hL1⟩ :=
      ((h_tail_lim.eventually (Iic_mem_nhds (by linarith : 0 < ε / 8))).and
        (eventually_ge_atTop (1 : ℝ))).exists
    set L : ℝ := max L_r 1
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hL_tail : Real.exp (-δ * (Real.log L / t)) * (2 * M_r) ≤ ε / 8 := by
      refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by linarith)) hL_bnd
      have hLr_pos : 0 < L_r := by linarith
      have := div_le_div_of_nonneg_right (Real.log_le_log hLr_pos (le_max_left L_r 1)) ht0.le
      nlinarith
    let g : BoundedContinuousFunction ℝ ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨fun a => min (Real.exp (-t * a)) L, by fun_prop⟩ L
        (fun a b => by
          rw [Real.dist_eq, abs_le]; dsimp only [ContinuousMap.coe_mk]
          have h1 := le_min (Real.exp_pos (-t * a)).le hL_pos.le
          have h2 := le_min (Real.exp_pos (-t * b)).le hL_pos.le
          have h3 := min_le_right (Real.exp (-t * a)) L
          have h4 := min_le_right (Real.exp (-t * b)) L
          constructor <;> linarith)
    have h_ν_err : |∫ a : ℝ, g a ∂(ν : Measure ℝ) - ∫ a : ℝ, Real.exp (-t * a) ∂(ν : Measure ℝ)| ≤ ε / 8 := by
      have h_le : ∫ a : ℝ, g a ∂(ν : Measure ℝ) ≤ ∫ a : ℝ, Real.exp (-t * a) ∂(ν : Measure ℝ) :=
        integral_mono (g.integrable _) h_int_t fun a => min_le_left _ _
      rw [abs_of_nonpos (by linarith), neg_sub, ← integral_sub h_int_t (g.integrable _)]
      calc ∫ a : ℝ, (Real.exp (-t * a) - g a) ∂(ν : Measure ℝ)
          ≤ ∫ a : ℝ, Real.exp (-δ * (Real.log L / t)) * Real.exp (-(t + δ) * a) ∂(ν : Measure ℝ) :=
            integral_mono (h_int_t.sub (g.integrable _)) (h_int_td.const_mul _)
              fun a => exp_trunc_tail_le ht0 hδ_pos hL_pos a
        _ = Real.exp (-δ * (Real.log L / t)) * ∫ a : ℝ, Real.exp (-(t + δ) * a) ∂(ν : Measure ℝ) :=
            integral_const_mul _ _
        _ ≤ Real.exp (-δ * (Real.log L / t)) * (2 * M_r) :=
            mul_le_mul_of_nonneg_left h_bnd_td (Real.exp_pos _).le
        _ ≤ ε / 8 := hL_tail
    have h_ev_g : ∀ᶠ n in F,
        |∫ a : ℝ, g a ∂(νseq n : Measure ℝ) - ∫ a : ℝ, g a ∂(ν : Measure ℝ)| ≤ ε / 8 :=
      (Metric.tendsto_nhds.mp ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hF_tend) g)
        (ε / 8) (by linarith)).mono fun n hn => by rw [Real.dist_eq] at hn; exact hn.le
    obtain ⟨γ₁, hγ₁, hγ₁_bnd⟩ := Metric.continuousWithinAt_iff.mp
      (h_cont.continuousWithinAt (⟨ht0.le, ht2.le⟩ : t ∈ Set.Icc 0 (2 * T))) (ε / 4) (by linarith)
    set M_a : ℝ := max (Real.log (8 * (3 * M_r + 1) / ε) / (δ / 2)) 1
    have hMa_pos : 0 < M_a := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set η₀ : ℝ := min (min (γ₁ / 2) (δ / 2)) (Real.log (1 + ε / (8 * (3 * M_r + 1))) / (M_a + 1))
    have hη₀_pos : 0 < η₀ := by
      have h1 : 0 < Real.log (1 + ε / (8 * (3 * M_r + 1))) :=
        Real.log_pos (by linarith [show 0 < ε / (8 * (3 * M_r + 1)) by positivity])
      positivity
    have h_ev_n : ∀ᶠ n in atTop, |r t - ∫ a : ℝ, g a ∂(νseq n : Measure ℝ)| ≤ 3 * ε / 4 := by
      filter_upwards [h_unif_exp_int t ht0 ht2, h_unif_exp_int (t + δ) (by linarith) htd_hi,
        eventually_ge_atTop (Nat.ceil (T / η₀) + 1)] with n ⟨hint_t, hbnd_t⟩ ⟨hint_td, hbnd_td⟩ hn
      set h : ℝ := T / ((n + 1 : ℕ) : ℝ)
      have hh_pos : 0 < h := div_pos hT (by positivity)
      have hh_le : h ≤ η₀ := by
        dsimp only [h]; rw [div_le_iff₀ (by positivity)]
        have h12 : T / η₀ ≤ ((n + 1 : ℕ) : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (T / η₀) ≤ n + 1))
        have := mul_le_mul_of_nonneg_left h12 hη₀_pos.le
        rwa [mul_div_cancel₀ _ hη₀_pos.ne'] at this
      set k : ℕ := Nat.ceil (t / h)
      set tn : ℝ := (k : ℝ) * h
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
      have htn_lo : t ≤ tn := by
        have := mul_le_mul_of_nonneg_right (Nat.le_ceil (t / h)) hh_pos.le
        rwa [div_mul_cancel₀ _ hh_pos.ne'] at this
      have htn_hi : tn - t ≤ h := by
        have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ t / h)).le hh_pos.le
        rw [show (t / h + 1) * h = t + h by field_simp [hh_pos.ne']] at this; linarith
      have hh_δ : h ≤ δ / 2 := le_trans hh_le (le_trans (min_le_left _ _) (min_le_right _ _))
      have hh_γ : h ≤ γ₁ / 2 := le_trans hh_le (le_trans (min_le_left _ _) (min_le_left _ _))
      have hk2 : k ≤ 2 * (n + 1) - 1 := by
        have hlt : tn < 2 * T := by linarith
        have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hlt_nat : k < 2 * (n + 1) := by
          have : (k : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) := by
            have := mul_lt_mul_of_pos_right hlt hn_pos
            dsimp only [tn, h] at this; field_simp [hn_pos.ne'] at this; nlinarith
          exact_mod_cast this
        omega
      have ⟨hint_tn, heq_tn⟩ := (seq n).2.2 k hk1 hk2
      have htn_mem : tn ∈ Set.Icc 0 (2 * T) := ⟨by linarith, by linarith⟩
      have h1 : |r t - r tn| ≤ ε / 4 := by
        have hd : dist tn t < γ₁ := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
        have := hγ₁_bnd htn_mem hd; rw [Real.dist_eq, abs_sub_comm] at this; exact this.le
      have h2 : |∫ a : ℝ, Real.exp (-t * a) ∂(νseq n : Measure ℝ) -
          ∫ a : ℝ, g a ∂(νseq n : Measure ℝ)| ≤ ε / 8 := by
        have h_le := integral_mono (g.integrable _) hint_t fun a => min_le_left (Real.exp (-t * a)) L
        rw [abs_of_nonneg (by linarith), ← integral_sub hint_t (g.integrable _)]
        calc ∫ a : ℝ, (Real.exp (-t * a) - g a) ∂(νseq n : Measure ℝ)
            ≤ ∫ a : ℝ, Real.exp (-δ * (Real.log L / t)) * Real.exp (-(t + δ) * a) ∂(νseq n : Measure ℝ) :=
              integral_mono (hint_t.sub (g.integrable _)) (hint_td.const_mul _)
                fun a => exp_trunc_tail_le ht0 hδ_pos hL_pos a
          _ = Real.exp (-δ * (Real.log L / t)) * ∫ a : ℝ, Real.exp (-(t + δ) * a) ∂(νseq n : Measure ℝ) :=
              integral_const_mul _ _
          _ ≤ Real.exp (-δ * (Real.log L / t)) * (2 * M_r) :=
              mul_le_mul_of_nonneg_left hbnd_td (Real.exp_pos _).le
          _ ≤ ε / 8 := hL_tail
      have h3 : |r tn - ∫ a : ℝ, Real.exp (-t * a) ∂(νseq n : Measure ℝ)| ≤ ε / 4 := by
        rw [← heq_tn, ← integral_sub hint_tn hint_t, ← Real.norm_eq_abs]
        refine le_trans (norm_integral_le_integral_norm _) ?_
        have h_fac : Real.exp ((tn - t) * M_a) - 1 ≤ ε / (8 * (3 * M_r + 1)) := by
          have hmul : (tn - t) * M_a ≤ Real.log (1 + ε / (8 * (3 * M_r + 1))) := by
            have h2' := mul_le_mul_of_nonneg_right (le_trans hh_le (min_le_right _ _)) (by linarith : 0 ≤ M_a + 1)
            rw [div_mul_cancel₀ _ (by linarith)] at h2'; nlinarith
          have := Real.exp_le_exp.mpr hmul; rw [Real.exp_log (by positivity)] at this; linarith
        have h_tail_M : Real.exp (-(δ / 2) * M_a) * (3 * M_r) ≤ ε / 8 := by
          have h2' : Real.log (8 * (3 * M_r + 1) / ε) ≤ (δ / 2) * M_a := by
            have := mul_le_mul_of_nonneg_left (le_max_left (Real.log (8 * (3 * M_r + 1) / ε) / (δ / 2)) 1) (by positivity : 0 ≤ δ / 2)
            rwa [mul_div_cancel₀ _ (by positivity)] at this
          have h3' : Real.exp (-(δ / 2) * M_a) ≤ ε / (8 * (3 * M_r + 1)) := by
            rw [show -(δ / 2) * M_a = -((δ / 2) * M_a) by ring, Real.exp_neg]
            have he := Real.exp_le_exp.mpr h2'; rw [Real.exp_log (by positivity)] at he
            have := inv_anti₀ (by positivity : 0 < 8 * (3 * M_r + 1) / ε) he
            rwa [inv_div] at this
          calc Real.exp (-(δ / 2) * M_a) * (3 * M_r)
              ≤ (ε / (8 * (3 * M_r + 1))) * (3 * M_r) := mul_le_mul_of_nonneg_right h3' (by linarith)
            _ ≤ ε / 8 := by
                rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity : 0 < 8 * (3 * M_r + 1)) (by norm_num : (0 : ℝ) < 8)]
                nlinarith
        have hint_t1 : Integrable (fun a : ℝ => Real.exp (-t * a) + Real.exp (-tn * a)) (νseq n : Measure ℝ) :=
          hint_t.add hint_tn
        have hint_t2 : Integrable (fun a : ℝ => Real.exp (-(t + δ) * a) + 1) (νseq n : Measure ℝ) :=
          hint_td.add (integrable_const (1 : ℝ))
        have h_mono :
            ∫ a : ℝ, ‖Real.exp (-tn * a) - Real.exp (-t * a)‖ ∂(νseq n : Measure ℝ) ≤
            ∫ a : ℝ, ((Real.exp ((tn - t) * M_a) - 1) * (Real.exp (-t * a) + Real.exp (-tn * a)) +
              Real.exp (-(δ / 2) * M_a) * (Real.exp (-(t + δ) * a) + 1)) ∂(νseq n : Measure ℝ) :=
          integral_mono (hint_tn.sub hint_t).norm
            ((hint_t1.const_mul _).add (hint_t2.const_mul _))
            (fun a => exp_shift_diff_le hδ_pos htn_lo (by linarith) (by linarith [min_le_left (t / 2) ((2 * T - t) / 2)]) hMa_pos.le a)
        rw [integral_add (hint_t1.const_mul _) (hint_t2.const_mul _),
          integral_const_mul, integral_const_mul, integral_add hint_t hint_tn,
          integral_add hint_td (integrable_const 1), integral_const, smul_eq_mul, mul_one] at h_mono
        change ∫ a : ℝ, ‖Real.exp (-tn * a) - Real.exp (-t * a)‖ ∂(νseq n : Measure ℝ) ≤ ε / 4
        have h_eq_tn' : ∫ a : ℝ, Real.exp (-tn * a) ∂(νseq n : Measure ℝ) = r tn := heq_tn
        rw [h_eq_tn'] at h_mono
        have h_t1 : (Real.exp ((tn - t) * M_a) - 1) * (∫ a, Real.exp (-t * a) ∂(νseq n : Measure ℝ) + r tn) ≤ ε / 8 := by
          calc _ ≤ (ε / (8 * (3 * M_r + 1))) * (3 * M_r) :=
                mul_le_mul h_fac (by linarith [h_r_le tn htn_mem])
                  (add_nonneg (integral_nonneg fun a => (Real.exp_pos _).le) (h_os.nonneg htn_mem)) (by positivity)
            _ ≤ ε / 8 := by
                rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity : 0 < 8 * (3 * M_r + 1)) (by norm_num : (0 : ℝ) < 8)]
                nlinarith
        have h_real : (νseq n : Measure ℝ).real univ = ((νseq n : Measure ℝ) univ).toReal := rfl
        have h_t2 : Real.exp (-(δ / 2) * M_a) *
            (∫ a, Real.exp (-(t + δ) * a) ∂(νseq n : Measure ℝ) + ((νseq n : Measure ℝ) univ).toReal) ≤ ε / 8 :=
          le_trans (mul_le_mul_of_nonneg_left (by linarith [h_mass_le n]) (Real.exp_pos _).le) h_tail_M
        rw [h_real] at h_mono
        linarith
      linarith [abs_sub_le (r t) (r tn) (∫ a, Real.exp (-t * a) ∂(νseq n : Measure ℝ)),
        abs_sub_le (r t) (∫ a, Real.exp (-t * a) ∂(νseq n : Measure ℝ)) (∫ a, g a ∂(νseq n : Measure ℝ))]
    obtain ⟨n, hn1, hn2⟩ := ((h_ev_n.filter_mono hF_le).and h_ev_g).exists
    linarith [abs_sub_le (r t) (∫ a, g a ∂(νseq n : Measure ℝ)) (∫ a, g a ∂(ν : Measure ℝ)),
      abs_sub_le (r t) (∫ a, g a ∂(ν : Measure ℝ)) (∫ a, Real.exp (-t * a) ∂(ν : Measure ℝ))]
  -- Step 6: Close both endpoints t = 0 and t = 2T
  have h_ν_mass : (ν : Measure ℝ) univ ≤ ENNReal.ofReal M_r := by
    have hm : (ν.mass : ℝ) ≤ M_r := by exact_mod_cast hν_mem.1
    rw [show (ν : Measure ℝ) univ = (ν.mass : ℝ≥0∞) from (ENNReal.coe_toNNReal (measure_ne_top _ _)).symm]
    calc (ν.mass : ℝ≥0∞) = ENNReal.ofReal (ν.mass : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal M_r := ENNReal.ofReal_le_ofReal hm
  have h_int_2T : Integrable (fun a : ℝ => Real.exp (-(2 * T) * a)) (ν : Measure ℝ) := by
    let ts : ℕ → ℝ := fun n => (2 * T) - T / ((n + 1 : ℕ) : ℝ)
    have h_ts_mem : ∀ n, 0 < ts n ∧ ts n < 2 * T := fun n => by
      have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos n)
      have hle : T / ((n + 1 : ℕ) : ℝ) ≤ T := div_le_self hT.le hn
      have hpos : 0 < T / ((n + 1 : ℕ) : ℝ) := div_pos hT (Nat.cast_pos.mpr (Nat.succ_pos n))
      exact ⟨by dsimp [ts]; linarith, by dsimp [ts]; linarith⟩
    have h_neg_sup : ∀ a : ℝ, a < 0 →
        ENNReal.ofReal (Real.exp (-(2 * T) * a)) = ⨆ n : ℕ, ENNReal.ofReal (Real.exp (-(ts n) * a)) := by
      intro a ha
      have h_mono : Monotone fun n : ℕ => ENNReal.ofReal (Real.exp (-(ts n) * a)) := by
        intro i j hij; apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.mpr
        have hle : T / ((j + 1 : ℕ) : ℝ) ≤ T / ((i + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left hT.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
        dsimp only [ts]; nlinarith
      have ht_lim : Tendsto ts atTop (𝓝 (2 * T)) := by
        simpa [ts] using tendsto_const_nhds.sub
          ((tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1))
      exact tendsto_nhds_unique
        ((ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp (ht_lim.neg.mul_const a))
        (tendsto_atTop_iSup h_mono)
    have h_neg_le : ∫⁻ a in Set.Iio (0 : ℝ), ENNReal.ofReal (Real.exp (-(2 * T) * a)) ∂(ν : Measure ℝ) ≤
        ENNReal.ofReal M_r := by
      rw [← lintegral_indicator measurableSet_Iio,
        show (Set.Iio (0 : ℝ)).indicator (fun a => ENNReal.ofReal (Real.exp (-(2 * T) * a))) =
          fun a => ⨆ n : ℕ, (Set.Iio (0 : ℝ)).indicator (fun a => ENNReal.ofReal (Real.exp (-(ts n) * a))) a by
          ext a; by_cases ha : a ∈ Set.Iio 0
          · simp only [Set.indicator_of_mem ha]; exact h_neg_sup a ha
          · simp [Set.indicator_of_notMem ha],
        lintegral_iSup
          (fun n => ((by fun_prop : Continuous fun a : ℝ => Real.exp (-(ts n) * a)).measurable.ennreal_ofReal).indicator measurableSet_Iio)
          (fun i j hij a => by
            by_cases ha : a ∈ Set.Iio 0
            · simp only [Set.indicator_of_mem ha]
              apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.mpr
              have hle : T / ((j + 1 : ℕ) : ℝ) ≤ T / ((i + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_left hT.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
              dsimp only [ts]; nlinarith [Set.mem_Iio.mp ha]
            · simp [Set.indicator_of_notMem ha])]
      refine iSup_le fun n => ?_
      rw [lintegral_indicator measurableSet_Iio]
      have ⟨h_int_n, h_eq_n⟩ := h_open (ts n) (h_ts_mem n).1 (h_ts_mem n).2
      calc ∫⁻ a in Set.Iio (0 : ℝ), ENNReal.ofReal (Real.exp (-(ts n) * a)) ∂(ν : Measure ℝ)
          ≤ ∫⁻ a : ℝ, ENNReal.ofReal (Real.exp (-(ts n) * a)) ∂(ν : Measure ℝ) := setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (r (ts n)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal h_int_n (Eventually.of_forall fun _ => (Real.exp_pos _).le), ← h_eq_n]
        _ ≤ ENNReal.ofReal M_r := ENNReal.ofReal_le_ofReal (h_r_le (ts n) ⟨(h_ts_mem n).1.le, (h_ts_mem n).2.le⟩)
    have h_pos_le : ∫⁻ a in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-(2 * T) * a)) ∂(ν : Measure ℝ) ≤
        ENNReal.ofReal M_r :=
      calc ∫⁻ a in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-(2 * T) * a)) ∂(ν : Measure ℝ)
          ≤ ∫⁻ _ in Set.Ici (0 : ℝ), 1 ∂(ν : Measure ℝ) :=
            setLIntegral_mono (by fun_prop) fun a ha => by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ici.mp ha]))
        _ = (ν : Measure ℝ) (Set.Ici 0) := by simp
        _ ≤ (ν : Measure ℝ) univ := measure_mono (subset_univ _)
        _ ≤ ENNReal.ofReal M_r := h_ν_mass
    refine ⟨(by fun_prop : Continuous fun a : ℝ => Real.exp (-(2 * T) * a)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun a : ℝ => ‖Real.exp (-(2 * T) * a)‖ₑ) =
      fun a : ℝ => ENNReal.ofReal (Real.exp (-(2 * T) * a)) by
        ext a; rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)],
      ← setLIntegral_univ, show (univ : Set ℝ) = Set.Ici 0 ∪ Set.Iio 0 by ext x; simp,
      lintegral_union measurableSet_Iio (Set.Ici_disjoint_Iio le_rfl)]
    exact ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt h_pos_le ENNReal.ofReal_lt_top,
      lt_of_le_of_lt h_neg_le ENNReal.ofReal_lt_top⟩
  refine ⟨(ν : Measure ℝ), inferInstance, ?_, ?_⟩
  · intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simp
    · by_cases ht2 : t = 2 * T
      · subst ht2; exact h_int_2T
      · exact (h_open t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (lt_of_le_of_ne ht.2 ht2)).1
  · intro t ht
    have h_end_eq : ∀ (ts : ℕ → ℝ) (t₀ : ℝ), t₀ ∈ Set.Icc 0 (2 * T) →
        (∀ n, 0 < ts n ∧ ts n < 2 * T) → Tendsto ts atTop (𝓝 t₀) →
        r t₀ = ∫ a : ℝ, Real.exp (-t₀ * a) ∂(ν : Measure ℝ) := by
      intro ts t₀ ht₀ hmem hlim
      have h_r_lim : Tendsto (fun n => r (ts n)) atTop (𝓝 (r t₀)) :=
        (h_cont.continuousWithinAt ht₀).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
            (Eventually.of_forall fun n => ⟨(hmem n).1.le, (hmem n).2.le⟩))
      have h_int_lim : Tendsto (fun n => ∫ a : ℝ, Real.exp (-(ts n) * a) ∂(ν : Measure ℝ)) atTop
          (𝓝 (∫ a : ℝ, Real.exp (-t₀ * a) ∂(ν : Measure ℝ))) :=
        tendsto_integral_of_dominated_convergence (fun a => 1 + Real.exp (-(2 * T) * a))
          (fun n => (by fun_prop : Continuous fun a : ℝ => Real.exp (-(ts n) * a)).aestronglyMeasurable)
          ((integrable_const 1).add h_int_2T)
          (fun n => Eventually.of_forall fun a => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            by_cases ha : 0 ≤ a
            · linarith [Real.exp_le_one_iff.mpr (by nlinarith [(hmem n).1] : -(ts n) * a ≤ 0),
                Real.exp_pos (-(2 * T) * a)]
            · linarith [Real.exp_le_exp.mpr (by nlinarith [(hmem n).2] : -(ts n) * a ≤ -(2 * T) * a)])
          (Eventually.of_forall fun a => Real.continuous_exp.continuousAt.tendsto.comp (hlim.neg.mul_const a))
      exact tendsto_nhds_unique h_r_lim (h_int_lim.congr fun n => (h_open (ts n) (hmem n).1 (hmem n).2).2.symm)
    by_cases ht0 : t = 0
    · subst ht0
      exact h_end_eq (fun n => T / ((n + 1 : ℕ) : ℝ)) 0 ⟨le_rfl, by linarith⟩
        (fun n => by
          have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos n)
          have hle : T / ((n + 1 : ℕ) : ℝ) ≤ T := div_le_self hT.le hn
          exact ⟨div_pos hT (Nat.cast_pos.mpr (Nat.succ_pos n)), by linarith⟩)
        ((tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1))
    · by_cases ht2 : t = 2 * T
      · subst ht2
        exact h_end_eq (fun n => 2 * T - T / ((n + 1 : ℕ) : ℝ)) (2 * T) ⟨by linarith, le_rfl⟩
          (fun n => by
            have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos n)
            have hle : T / ((n + 1 : ℕ) : ℝ) ≤ T := div_le_self hT.le hn
            have hpos : 0 < T / ((n + 1 : ℕ) : ℝ) := div_pos hT (Nat.cast_pos.mpr (Nat.succ_pos n))
            exact ⟨by linarith, by linarith⟩)
          (by simpa using tendsto_const_nhds.sub ((tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1)))
      · exact (h_open t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (lt_of_le_of_ne ht.2 ht2)).2

/-! ============================================================================
    SECTION 5: UNIQUENESS OF THE WIDDER MEASURE
    ============================================================================ -/

/-- Uniqueness of the Widder representing measure on `[0, 2T]` via identity theorem
    on the strip `{0 < Re z < 2T}` and `Measure.ext_of_charFun` on the tilted measures. -/
theorem widder_measure_unique {T : ℝ} (hT : 0 < T) {ν₁ ν₂ : Measure ℝ}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h_int₁ : ∀ t ∈ Set.Icc 0 (2 * T), Integrable (fun a : ℝ => Real.exp (-t * a)) ν₁)
    (h_int₂ : ∀ t ∈ Set.Icc 0 (2 * T), Integrable (fun a : ℝ => Real.exp (-t * a)) ν₂)
    (h_eq : ∀ t ∈ Set.Icc 0 (2 * T),
      ∫ a : ℝ, Real.exp (-t * a) ∂ν₁ = ∫ a : ℝ, Real.exp (-t * a) ∂ν₂) :
    ν₁ = ν₂ := by
  let S : Set ℂ := { z : ℂ | 0 < z.re ∧ z.re < 2 * T }
  have hS_open : IsOpen S := by
    change IsOpen ({ z : ℂ | 0 < z.re } ∩ { z : ℂ | z.re < 2 * T })
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hS_conv : Convex ℝ S :=
    (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt (2 * T))
  let g (ν : Measure ℝ) (z : ℂ) : ℂ := ∫ a : ℝ, Complex.exp (-z * (a : ℂ)) ∂ν
  have h_hol : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
      (∀ t ∈ Set.Icc 0 (2 * T), Integrable (fun a : ℝ => Real.exp (-t * a)) ν) →
      DifferentiableOn ℂ (g ν) S := by
    intro ν _ h_int z₀ hz₀
    set δ : ℝ := min (z₀.re / 2) ((2 * T - z₀.re) / 2)
    have hδ : 0 < δ := lt_min (by linarith [hz₀.1]) (by linarith [hz₀.2])
    let bound (a : ℝ) : ℝ := (2 / δ) * (Real.exp (-0 * a) + Real.exp (-(2 * T) * a))
    have h_dom : ∀ z ∈ Metric.ball z₀ (δ / 2), ∀ a : ℝ,
        ‖-(a : ℂ) * Complex.exp (-z * (a : ℂ))‖ ≤ bound a := by
      intro z hz a
      have hre : |z.re - z₀.re| < δ / 2 :=
        lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (z - z₀))
          (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
      have hre_lo : δ / 2 ≤ z.re := by linarith [(abs_lt.mp hre).1, min_le_left (z₀.re / 2) ((2 * T - z₀.re) / 2)]
      have hre_hi : z.re ≤ 2 * T - δ / 2 := by linarith [(abs_lt.mp hre).2, min_le_right (z₀.re / 2) ((2 * T - z₀.re) / 2)]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        show (-z * (a : ℂ)).re = -z.re * a by simp]
      dsimp only [bound]
      have hδ2 : 0 < δ / 2 := half_pos hδ
      by_cases ha : 0 ≤ a
      · have h2 : (δ / 2) * a ≤ Real.exp ((δ / 2) * a) := by linarith [Real.add_one_le_exp ((δ / 2) * a)]
        have h3 : Real.exp ((δ / 2) * a) * Real.exp (-z.re * a) ≤ 1 := by
          rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith)
        rw [abs_of_nonneg ha]
        have h4 : a * Real.exp (-z.re * a) ≤ (2 / δ) * 1 :=
          calc a * Real.exp (-z.re * a)
              = (2 / δ) * (((δ / 2) * a) * Real.exp (-z.re * a)) := by field_simp [hδ.ne']
            _ ≤ (2 / δ) * (Real.exp ((δ / 2) * a) * Real.exp (-z.re * a)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) (by positivity)
            _ ≤ (2 / δ) * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
        simp only [neg_zero, zero_mul, Real.exp_zero]
        linarith [show 0 ≤ (2 / δ) * Real.exp (-(2 * T) * a) by positivity]
      · have ha_neg : a < 0 := not_le.mp ha
        have h2 : (δ / 2) * (-a) ≤ Real.exp ((δ / 2) * (-a)) := by linarith [Real.add_one_le_exp ((δ / 2) * (-a))]
        have h3 : Real.exp ((δ / 2) * (-a)) * Real.exp (-z.re * a) ≤ Real.exp (-(2 * T) * a) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        rw [abs_of_neg ha_neg]
        have h4 : (-a) * Real.exp (-z.re * a) ≤ (2 / δ) * Real.exp (-(2 * T) * a) :=
          calc (-a) * Real.exp (-z.re * a)
              = (2 / δ) * (((δ / 2) * (-a)) * Real.exp (-z.re * a)) := by field_simp [hδ.ne']
            _ ≤ (2 / δ) * (Real.exp ((δ / 2) * (-a)) * Real.exp (-z.re * a)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) (by positivity)
            _ ≤ (2 / δ) * Real.exp (-(2 * T) * a) := mul_le_mul_of_nonneg_left h3 (by positivity)
        linarith [show 0 ≤ (2 / δ) * Real.exp (-0 * a) by positivity]
    have h_bound_int : Integrable bound ν :=
      ((h_int 0 ⟨le_rfl, by linarith⟩).add (h_int (2 * T) ⟨by linarith, le_rfl⟩)).const_mul (2 / δ)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.ball z₀ (δ / 2)) (Metric.ball_mem_nhds z₀ (half_pos hδ))
      (Eventually.of_forall fun z => (by fun_prop : Continuous fun a : ℝ => Complex.exp (-z * (a : ℂ))).aestronglyMeasurable)
      (((h_int 0 ⟨le_rfl, by linarith⟩).add (h_int (2 * T) ⟨by linarith, le_rfl⟩)).mono'
        (by fun_prop) (Eventually.of_forall fun a => by
          rw [Complex.norm_exp, show (-z₀ * (a : ℂ)).re = -z₀.re * a by simp]; dsimp only [Pi.add_apply]
          by_cases ha : 0 ≤ a
          · linarith [Real.exp_le_exp.mpr (by nlinarith [hz₀.1] : -z₀.re * a ≤ -0 * a), Real.exp_pos (-(2 * T) * a)]
          · linarith [Real.exp_le_exp.mpr (by nlinarith [hz₀.2] : -z₀.re * a ≤ -(2 * T) * a), Real.exp_pos (-0 * a)]))
      (by fun_prop : Continuous fun a : ℝ => -(a : ℂ) * Complex.exp (-z₀ * (a : ℂ))).aestronglyMeasurable
      (Eventually.of_forall fun a z hz => h_dom z hz a)
      h_bound_int
      (Eventually.of_forall fun a z _ => by
        simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_id z).neg.mul_const (a : ℂ)).cexp)).2.differentiableAt.differentiableWithinAt
  have h_an₁ : AnalyticOnNhd ℂ (g ν₁) S := (h_hol ν₁ h_int₁).analyticOnNhd hS_open
  have h_an₂ : AnalyticOnNhd ℂ (g ν₂) S := (h_hol ν₂ h_int₂).analyticOnNhd hS_open
  have h_T_mem : (T : ℂ) ∈ S := by simp [S, hT]
  have h_freq : ∃ᶠ z in 𝓝[≠] (T : ℂ), g ν₁ z = g ν₂ z := by
    rw [Filter.frequently_iff]; intro U hU
    rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU with ⟨V, hV, hVU⟩
    rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hεV⟩
    let t : ℝ := T + min (ε / 2) (T / 2)
    refine ⟨(t : ℂ), hVU ⟨hεV ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by dsimp [t]; linarith [lt_min (half_pos hε) (half_pos hT)] : 0 < t - T)]
      have hmin : t - T ≤ ε / 2 := by dsimp [t]; linarith [min_le_left (ε / 2) (T / 2)]
      exact lt_of_le_of_lt hmin (half_lt_self hε)
    · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]
      dsimp [t]; linarith [lt_min (half_pos hε) (half_pos hT)]
    · have ht_mem : t ∈ Set.Icc 0 (2 * T) :=
        ⟨by dsimp [t]; positivity, by dsimp [t]; linarith [min_le_right (ε / 2) (T / 2)]⟩
      have hc : ∀ (ν : Measure ℝ), Integrable (fun a : ℝ => Real.exp (-t * a)) ν →
          g ν (t : ℂ) = ((∫ a : ℝ, Real.exp (-t * a) ∂ν : ℝ) : ℂ) := fun ν hint => by
        dsimp only [g]
        have : (fun a : ℝ => Complex.exp (-(t : ℂ) * (a : ℂ))) = fun a : ℝ => ((Real.exp (-t * a) : ℝ) : ℂ) := by
          ext a; rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp]
        rw [this, show (∫ a : ℝ, ((Real.exp (-t * a) : ℝ) : ℂ) ∂ν) = ((∫ a : ℝ, Real.exp (-t * a) ∂ν : ℝ) : ℂ)
          from Complex.ofRealCLM.integral_comp_comm hint]
      rw [hc ν₁ (h_int₁ t ht_mem), hc ν₂ (h_int₂ t ht_mem), h_eq t ht_mem]
  have h_eq_strip : Set.EqOn (g ν₁) (g ν₂) S :=
    h_an₁.eqOn_of_preconnected_of_frequently_eq h_an₂ hS_conv.isPreconnected h_T_mem h_freq
  let densNeg (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-T * a))
  let densPos (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (T * a))
  have hmNeg : Measurable densNeg := (by fun_prop : Continuous fun a : ℝ => Real.exp (-T * a)).measurable.ennreal_ofReal
  have hmPos : Measurable densPos := (by fun_prop : Continuous fun a : ℝ => Real.exp (T * a)).measurable.ennreal_ofReal
  have : IsFiniteMeasure (ν₁.withDensity densNeg) :=
    isFiniteMeasure_withDensity_ofReal (h_int₁ T ⟨hT.le, by linarith⟩).hasFiniteIntegral
  have : IsFiniteMeasure (ν₂.withDensity densNeg) :=
    isFiniteMeasure_withDensity_ofReal (h_int₂ T ⟨hT.le, by linarith⟩).hasFiniteIntegral
  have h_char : charFun (ν₁.withDensity densNeg) = charFun (ν₂.withDensity densNeg) := by
    ext y
    have h_cf : ∀ ν : Measure ℝ,
        charFun (ν.withDensity densNeg) y = g ν ((T : ℂ) - (y : ℂ) * Complex.I) := fun ν => by
      rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul hmNeg
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun a => ?_)
      change (ENNReal.ofReal (Real.exp (-T * a))).toReal • Complex.exp ((y : ℂ) * (a : ℂ) * Complex.I) =
        Complex.exp (-((T : ℂ) - (y : ℂ) * Complex.I) * (a : ℂ))
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul,
        Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [h_cf ν₁, h_cf ν₂]
    exact h_eq_strip (by simp [S, hT])
  have hμ_eq : ν₁.withDensity densNeg = ν₂.withDensity densNeg := Measure.ext_of_charFun h_char
  have h_untilt : ∀ ν : Measure ℝ, (ν.withDensity densNeg).withDensity densPos = ν := fun ν => by
    rw [← withDensity_mul ν hmNeg hmPos]
    have h1 : densNeg * densPos = (1 : ℝ → ℝ≥0∞) := by
      ext a; change ENNReal.ofReal (Real.exp (-T * a)) * ENNReal.ofReal (Real.exp (T * a)) = 1
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, show -T * a + T * a = 0 by ring,
        Real.exp_zero, ENNReal.ofReal_one]
    rw [h1, withDensity_one]
  rw [← h_untilt ν₁, ← h_untilt ν₂, hμ_eq]

end WidderOSPositive
end YangMills
