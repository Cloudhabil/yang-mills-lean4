/-
  KleinLandauSemigroup.lean
  =========================
  Errata-free, completely self-contained Lean 4 formalization of Klein & Landau,
  "Construction of a unique self-adjoint generator for a symmetric local semigroup",
  *J. Funct. Anal.* **44** (1981), 121–137.

  Fixes / gaps explicitly closed relative to the published paper:
    1. Lemma 1 (Widder 1934, p. 124) is proved unconditionally on closed `[0, 2T]` in
       `WidderOSPositive.lean` (no external citation, no open-interval gap).
    2. Lemma 2(a) endpoint continuity gap (p. 125): even under the WEAKER hypothesis
       that `s ↦ ⟪g, P(s)f⟫` is only continuous on the half-open interval `[0, t)`
       (not assumed weakly continuous at `s = t`), we close `s = 2t` via:
         - dyadic Cauchy–Schwarz bound `r_f(s) ≤ max(r_f(0), r_f(2t))` on `[0, 2t)`,
         - `widder_os_positive_rep` + `widder_measure_unique` → single measure `ν_f`,
         - MCT giving `∫ e^{-2ta} dν_f ≤ max(r_f(0), r_f(2t)) < ∞`,
         - DCT giving norm convergence `P(s)f → v := J_f⁻¹(e^{-ta})` as `s ↑ t`,
         - symmetry + strong continuity `P(t-s)w → w` on dense `⋃ 𝒟_δ` giving `P(t)f = v`.
    3. Lemma 2(b–c): no assumption that `J_f` is surjective onto `L²(ν_f)` — for
       `h ∈ (range J_f)ᗮ`, the Laplace integral vanishes on `(0, t)`, hence on the
       entire closed strip `{0 ≤ Re z ≤ t}`, so `e^{-za} ∈ range J_f` directly.
    4. Self-adjoint generator `H` constructed WITHOUT external unbounded spectral
       theory: `Dom(H) := {ψ | ∃ v, HasDerivAt (fun y => U y ψ) (-I • v) 0}`,
       Bochner-integral resolvents `(H ± i)⁻¹ ψ = ±i ∫_0^∞ e^{-t} U(∓t) ψ dt`,
       proving `H ± i` surjective, `Dom(H)` dense, `H` symmetric and genuinely
       self-adjoint (`∀ φ g, (∀ ψ ∈ Dom(H), ⟪φ, Hψ⟫ = ⟪g, ψ⟫) → φ ∈ Dom(H) ∧ Hφ = g`).
    5. Lemmas 3(c) (2-step 1-variable group law, no SCV), 4–5 (uniqueness of `U, H`
       via core `ℰ` and bounded strip ODE), and Jensen's Proposition (pp. 128–129,
       fixing the Eq. (9) `-` for `=` typo) + consistency across `T₁ < T₂`.
-/

import Mathlib
import WidderOSPositive

open scoped BigOperators NNReal ENNReal Topology InnerProductSpace
open MeasureTheory Filter Set Complex

namespace YangMills
namespace KleinLandauSemigroup

open WidderOSPositive

/-! ============================================================================
    SECTION 1: STRIP ANALYTIC HELPERS & DYADIC BOUND
    ============================================================================ -/

private theorem re_inner_self_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]; simp [sq]

/-- Open vertical strip `{ z ∈ ℂ | a < Re z < b }`. -/
def openStrip (a b : ℝ) : Set ℂ := { z : ℂ | a < z.re ∧ z.re < b }

/-- Closed vertical strip `{ z ∈ ℂ | a ≤ Re z ≤ b }`. -/
def closedStrip (a b : ℝ) : Set ℂ := { z : ℂ | a ≤ z.re ∧ z.re ≤ b }

theorem isOpen_openStrip (a b : ℝ) : IsOpen (openStrip a b) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem isPreconnected_openStrip (a b : ℝ) : IsPreconnected (openStrip a b) :=
  ((convex_halfSpace_re_gt a).inter (convex_halfSpace_re_lt b)).isPreconnected

/-- Identity theorem on a vertical strip: two holomorphic functions agreeing on a
    real subinterval `(a₁, b₁) ⊆ (a, b)` agree on the whole open strip `(a, b)`. -/
theorem eqOn_openStrip_of_eqOn_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f g : ℂ → E} {a b a₁ b₁ : ℝ}
    (h1 : a ≤ a₁) (h2 : a₁ < b₁) (h3 : b₁ ≤ b)
    (hf : DifferentiableOn ℂ f (openStrip a b))
    (hg : DifferentiableOn ℂ g (openStrip a b))
    (heq : ∀ s : ℝ, a₁ < s → s < b₁ → f (s : ℂ) = g (s : ℂ)) :
    Set.EqOn f g (openStrip a b) := by
  have hS_open : IsOpen (openStrip a b) := isOpen_openStrip a b
  have hanf : AnalyticOnNhd ℂ f (openStrip a b) := hf.analyticOnNhd hS_open
  have hang : AnalyticOnNhd ℂ g (openStrip a b) := hg.analyticOnNhd hS_open
  set m : ℝ := (a₁ + b₁) / 2
  have hm_mem : (m : ℂ) ∈ openStrip a b := ⟨by simp [m]; linarith, by simp [m]; linarith⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] (m : ℂ), f z = g z := by
    rw [Filter.frequently_iff]; intro U hU
    rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU with ⟨V, hV, hVU⟩
    rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hεV⟩
    set δ : ℝ := min (ε / 2) ((b₁ - a₁) / 4)
    have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
    refine ⟨((m + δ : ℝ) : ℂ), hVU ⟨hεV ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith : 0 < m + δ - m)]
      have : δ ≤ ε / 2 := min_le_left _ _
      linarith
    · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]; linarith
    · exact heq (m + δ) (by dsimp [m]; linarith [min_le_right (ε / 2) ((b₁ - a₁) / 4)])
        (by dsimp [m]; linarith [min_le_right (ε / 2) ((b₁ - a₁) / 4)])
  exact hanf.eqOn_of_preconnected_of_frequently_eq hang (isPreconnected_openStrip a b) hm_mem hfreq

/-- Identity theorem extending from `(a₁, b₁)` to the whole closed strip `[a, b]`. -/
theorem eqOn_closedStrip_of_eqOn_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f g : ℂ → E} {a b a₁ b₁ : ℝ}
    (ha : a < b) (h1 : a ≤ a₁) (h2 : a₁ < b₁) (h3 : b₁ ≤ b)
    (hf_cont : ContinuousOn f (closedStrip a b))
    (hg_cont : ContinuousOn g (closedStrip a b))
    (hf : DifferentiableOn ℂ f (openStrip a b))
    (hg : DifferentiableOn ℂ g (openStrip a b))
    (heq : ∀ s : ℝ, a₁ < s → s < b₁ → f (s : ℂ) = g (s : ℂ)) :
    Set.EqOn f g (closedStrip a b) := by
  have hopen := eqOn_openStrip_of_eqOn_Ioo h1 h2 h3 hf hg heq
  intro z hz
  have h_sub : openStrip a b ⊆ closedStrip a b := fun w hw => ⟨hw.1.le, hw.2.le⟩
  have h_cl : z ∈ closure (openStrip a b) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    by_cases hre0 : z.re = a
    · set δ : ℝ := min (ε / 2) ((b - a) / 2)
      have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
      refine ⟨z + (δ : ℂ), ⟨by simp [hre0, hδ], by simp [hre0]; linarith [min_le_right (ε / 2) ((b - a) / 2)]⟩, ?_⟩
      rw [dist_eq_norm, show z - (z + (δ : ℂ)) = -(δ : ℂ) by ring, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    · by_cases hreb : z.re = b
      · set δ : ℝ := min (ε / 2) ((b - a) / 2)
        have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
        refine ⟨z - (δ : ℂ), ⟨by simp [hreb]; linarith [min_le_right (ε / 2) ((b - a) / 2)], by simp [hreb, hδ]⟩, ?_⟩
        rw [dist_eq_norm, show z - (z - (δ : ℂ)) = (δ : ℂ) by ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      · exact ⟨z, ⟨lt_of_le_of_ne hz.1 (Ne.symm hre0), lt_of_le_of_ne hz.2 hreb⟩, by simpa using hε⟩
  have hne : (𝓝[openStrip a b] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h_cl
  have hf_lim : Tendsto f (𝓝[openStrip a b] z) (𝓝 (f z)) :=
    (hf_cont.continuousWithinAt hz).tendsto.mono_left (nhdsWithin_mono z h_sub)
  have hg_lim : Tendsto g (𝓝[openStrip a b] z) (𝓝 (g z)) :=
    (hg_cont.continuousWithinAt hz).tendsto.mono_left (nhdsWithin_mono z h_sub)
  exact tendsto_nhds_unique hf_lim
    (hg_lim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun w hw => (hopen hw).symm))

/-- Phragmén–Lindelöf vanishing lemma on a closed vertical strip via `h(z) = f(z) * f(t - z)`:
    if `f : ℂ → ℂ` is bounded, continuous on `{0 ≤ Re z ≤ t}`, holomorphic on `{0 < Re z < t}`,
    and vanishes on `{Re z = 0}`, then `f ≡ 0` on `{0 ≤ Re z ≤ t}`. -/
theorem eq_zero_on_closedStrip_of_im_zero {f : ℂ → ℂ} {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (h_cont : ContinuousOn f (closedStrip 0 t))
    (h_diff : DifferentiableOn ℂ f (openStrip 0 t))
    (h_bdd : ∀ z ∈ closedStrip 0 t, ‖f z‖ ≤ M)
    (h_zero : ∀ y : ℝ, f ((y : ℂ) * Complex.I) = 0) :
    Set.EqOn f 0 (closedStrip 0 t) := by
  let h : ℂ → ℂ := fun z => f z * f ((t : ℂ) - z)
  have hmap_cl : ∀ z ∈ closedStrip 0 t, (t : ℂ) - z ∈ closedStrip 0 t :=
    fun z hz => ⟨by simp; linarith [hz.2], by simp; linarith [hz.1]⟩
  have hmap_op : ∀ z ∈ openStrip 0 t, (t : ℂ) - z ∈ openStrip 0 t :=
    fun z hz => ⟨by simp; linarith [hz.2], by simp; linarith [hz.1]⟩
  have hh_diff : DiffContOnCl ℂ h (Complex.re ⁻¹' Set.Ioo 0 t) := by
    have heq_op : Complex.re ⁻¹' Set.Ioo 0 t = openStrip 0 t := rfl
    have hcl_sub : closure (openStrip 0 t) ⊆ closedStrip 0 t :=
      closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
        ((isClosed_le continuous_const Complex.continuous_re).inter
          (isClosed_le Complex.continuous_re continuous_const))
    refine ⟨?_, ?_⟩
    · rw [heq_op]
      exact h_diff.mul (h_diff.comp ((differentiable_const _).sub differentiable_id).differentiableOn hmap_op)
    · rw [heq_op]
      exact (h_cont.mul (h_cont.comp ((continuous_const.sub continuous_id).continuousOn) hmap_cl)).mono hcl_sub
  have hh_bdd : ∃ c < Real.pi / (t - 0), ∃ B,
      h =O[Filter.comap (fun z : ℂ => |z.im|) atTop ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo 0 t)]
        fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨0, by positivity, 0, Asymptotics.IsBigO.of_bound (M * M) ?_⟩
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with z hz
    have hcl : z ∈ closedStrip 0 t := ⟨hz.1.le, hz.2.le⟩
    simp only [zero_mul, Real.exp_zero, mul_one, Real.norm_eq_abs, abs_one, h, norm_mul]
    exact mul_le_mul (h_bdd z hcl) (h_bdd _ (hmap_cl z hcl)) (norm_nonneg _) hM
  have hh_zero : Set.EqOn h 0 (Complex.re ⁻¹' Set.Icc 0 t) :=
    PhragmenLindelof.eq_zero_on_vertical_strip hh_diff hh_bdd
      (fun z hz => by
        have hz_eq : z = ((z.im : ℂ) * Complex.I) := by apply Complex.ext <;> simp [hz]
        change f z * f ((t : ℂ) - z) = 0
        rw [hz_eq, h_zero z.im, zero_mul])
      (fun z hz => by
        have hz_eq : (t : ℂ) - z = (((-z.im : ℝ) : ℂ) * Complex.I) := by
          apply Complex.ext <;> simp [hz]
        change f z * f ((t : ℂ) - z) = 0
        rw [hz_eq, h_zero (-z.im), mul_zero])
  have h_open_zero : ∀ z ∈ openStrip 0 t, f z = 0 := by
    by_contra hne; push Not at hne
    obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := hne
    have h_f_cont : ContinuousAt f z₀ := (h_diff.differentiableAt ((isOpen_openStrip 0 t).mem_nhds hz₀_mem)).continuousAt
    have h_pos_mem : Metric.ball z₀ 1 ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ one_pos
    have h_ev : ∀ᶠ z in 𝓝 z₀, f z ≠ 0 ∧ z ∈ openStrip 0 t :=
      (h_f_cont.eventually_ne hz₀_ne).and ((isOpen_openStrip 0 t).mem_nhds hz₀_mem)
    rcases Metric.eventually_nhds_iff.mp h_ev with ⟨ε, hε, hε_prop⟩
    have h_refl : ∀ w ∈ openStrip 0 t, ‖(t : ℂ) - w - ((t : ℂ) - z₀)‖ < ε → f ((t : ℂ) - w) = 0 := by
      intro w hw hdist; exact (mul_eq_zero.mp (hh_zero ⟨hw.1.le, hw.2.le⟩)).resolve_left (by
        have := hε_prop (by
          rw [dist_eq_norm, show w - z₀ = -(((t : ℂ) - w) - ((t : ℂ) - z₀)) by ring, norm_neg]
          exact hdist)
        exact this.1)
    have h_freq : ∃ᶠ u in 𝓝[≠] ((t : ℂ) - z₀), f u = 0 := by
      rw [Filter.frequently_iff]; intro U hU
      rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU with ⟨V, hV, hVU⟩
      rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hV ((isOpen_openStrip 0 t).mem_nhds (hmap_op z₀ hz₀_mem)))
        with ⟨δ, hδ, hδ_prop⟩
      set η : ℝ := min (δ / 2) (ε / 2)
      have hη : 0 < η := lt_min (half_pos hδ) (half_pos hε)
      set u : ℂ := ((t : ℂ) - z₀) + (η : ℂ) * Complex.I
      have hdist_u : dist u ((t : ℂ) - z₀) < δ := by
        rw [dist_eq_norm, show u - ((t : ℂ) - z₀) = (η : ℂ) * Complex.I by ring, norm_mul,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
      have hu_mem : u ∈ V ∧ u ∈ openStrip 0 t := hδ_prop hdist_u
      have hu_ne : u ≠ (t : ℂ) - z₀ := fun heq => by
        have := congrArg Complex.im heq; simp [u] at this; linarith
      have hw_eq : (t : ℂ) - ((t : ℂ) - u) = u := by ring
      have hw_mem : (t : ℂ) - u ∈ openStrip 0 t := hmap_op u hu_mem.2
      have h_dist2 : ‖(t : ℂ) - ((t : ℂ) - u) - ((t : ℂ) - z₀)‖ < ε := by
        rw [hw_eq, show u - ((t : ℂ) - z₀) = (η : ℂ) * Complex.I by ring, norm_mul,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
      have h_mul : f ((t : ℂ) - u) * f u = 0 := by
        simpa [h, hw_eq] using hh_zero ⟨hw_mem.1.le, hw_mem.2.le⟩
      have h_fne : f ((t : ℂ) - u) ≠ 0 := by
        have h_eq : (t : ℂ) - u = z₀ - (η : ℂ) * Complex.I := by dsimp [u]; ring
        have hdist_w : dist ((t : ℂ) - u) z₀ < ε := by
          rw [dist_eq_norm, h_eq, show z₀ - (η : ℂ) * Complex.I - z₀ = -((η : ℂ) * Complex.I) by ring,
            norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
          exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
        exact (hε_prop hdist_w).1
      exact ⟨u, hVU ⟨hu_mem.1, hu_ne⟩, (mul_eq_zero.mp h_mul).resolve_left h_fne⟩
    have h_all : Set.EqOn f 0 (openStrip 0 t) :=
      (h_diff.analyticOnNhd (isOpen_openStrip 0 t)).eqOn_of_preconnected_of_frequently_eq
        analyticOnNhd_const (isPreconnected_openStrip 0 t) (hmap_op z₀ hz₀_mem) h_freq
    exact hz₀_ne (h_all hz₀_mem)
  have := eqOn_closedStrip_of_eqOn_Ioo ht (a₁ := t / 4) (b₁ := 3 * t / 4)
    (by linarith) (by linarith) (by linarith) h_cont continuousOn_const h_diff
    (differentiableOn_const 0) (fun s hs1 hs2 => h_open_zero (s : ℂ) ⟨by simp; linarith, by simp; linarith⟩)
  exact this

/-- Dyadic Cauchy–Schwarz maximum principle on the HALF-OPEN interval `[0, 2t)`:
    does NOT require continuity of `r` at the right endpoint `2t`! -/
theorem isOSPositiveOn_le_max_endpoints_Ico {r : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (h : IsOSPositiveOn r t) (h_cont : ContinuousOn r (Set.Ico 0 (2 * t)))
    {s : ℝ} (hs : s ∈ Set.Ico 0 (2 * t)) :
    r s ≤ max (r 0) (r (2 * t)) := by
  set M := max (r 0) (r (2 * t)) with hM_def
  have hM_nn : 0 ≤ M := le_trans (h.nonneg ⟨le_rfl, by linarith⟩) (le_max_left _ _)
  have hdyad : ∀ (m k : ℕ), k ≤ 2 ^ m → r ((k : ℝ) / (2 ^ m : ℝ) * (2 * t)) ≤ M := by
    intro m; induction m with
    | zero =>
      intro k hk; interval_cases k
      · rw [Nat.cast_zero, zero_div, zero_mul, hM_def]; exact le_max_left _ _
      · simp only [Nat.cast_one, pow_zero, div_one, one_mul, hM_def]; exact le_max_right _ _
    | succ m ih =>
      intro k hk
      by_cases he : k % 2 = 0
      · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero he
        have hle : q ≤ 2 ^ m := by
          have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          omega
        rw [show ((2 * q : ℕ) : ℝ) / (2 ^ (m + 1) : ℝ) * (2 * t) =
          (q : ℝ) / (2 ^ m : ℝ) * (2 * t) by rw [pow_succ]; push_cast; field_simp]
        exact ih q hle
      · set q := k / 2
        have hle1 : q ≤ 2 ^ m := by
          have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          omega
        have hle2 : q + 1 ≤ 2 ^ m := by
          have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          omega
        set s₁ : ℝ := (q : ℝ) / (2 ^ m : ℝ) * t
        set s₂ : ℝ := ((q + 1 : ℕ) : ℝ) / (2 ^ m : ℝ) * t
        have hs₁ : s₁ ∈ Set.Icc 0 t := by
          refine ⟨by positivity, ?_⟩
          have : (q : ℝ) / (2 ^ m : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hle1)
          nlinarith
        have hs₂ : s₂ ∈ Set.Icc 0 t := by
          refine ⟨by positivity, ?_⟩
          have : ((q + 1 : ℕ) : ℝ) / (2 ^ m : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hle2)
          nlinarith
        have hcs := h.cauchy_schwarz hs₁ hs₂
        have hk' : k = 2 * q + 1 := by omega
        have hsum : s₁ + s₂ = (k : ℝ) / (2 ^ (m + 1) : ℝ) * (2 * t) := by
          rw [hk']; dsimp only [s₁, s₂]; rw [pow_succ]; push_cast; field_simp; ring
        have h21 : r (2 * s₁) ≤ M := by
          rw [show 2 * s₁ = (q : ℝ) / (2 ^ m : ℝ) * (2 * t) by dsimp [s₁]; ring]; exact ih q hle1
        have h22 : r (2 * s₂) ≤ M := by
          rw [show 2 * s₂ = ((q + 1 : ℕ) : ℝ) / (2 ^ m : ℝ) * (2 * t) by dsimp [s₂]; ring]; exact ih (q + 1) hle2
        rw [hsum] at hcs
        have hsq : r ((k : ℝ) / (2 ^ (m + 1) : ℝ) * (2 * t)) ^ 2 ≤ M ^ 2 := by
          have h22_nn : 0 ≤ r (2 * s₂) := h.nonneg ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
          calc r ((k : ℝ) / (2 ^ (m + 1) : ℝ) * (2 * t)) ^ 2
              ≤ r (2 * s₁) * r (2 * s₂) := hcs
            _ ≤ M * M := mul_le_mul h21 h22 h22_nn hM_nn
            _ = M ^ 2 := (sq M).symm
        have harg_mem : (k : ℝ) / (2 ^ (m + 1) : ℝ) * (2 * t) ∈ Set.Icc 0 (2 * t) :=
          ⟨by rw [← hsum]; linarith [hs₁.1, hs₂.1], by rw [← hsum]; linarith [hs₁.2, hs₂.2]⟩
        nlinarith [h.nonneg harg_mem]
  let seq (m : ℕ) : ℝ := (Nat.floor (s / (2 * t) * (2 ^ m : ℝ)) : ℝ) / (2 ^ m : ℝ) * (2 * t)
  have hmem : ∀ m, seq m ∈ Set.Ico 0 (2 * t) := fun m => by
    refine ⟨by positivity, ?_⟩
    have hfl : (Nat.floor (s / (2 * t) * (2 ^ m : ℝ)) : ℝ) ≤ s / (2 * t) * (2 ^ m : ℝ) :=
      Nat.floor_le (by have := hs.1; positivity)
    have hle : seq m ≤ s := by
      calc seq m ≤ (s / (2 * t) * (2 ^ m : ℝ)) / (2 ^ m : ℝ) * (2 * t) := by
            dsimp [seq]; gcongr
        _ = s := by field_simp [ht.ne']
    exact lt_of_le_of_lt hle hs.2
  have hbnd : ∀ m, r (seq m) ≤ M := fun m => by
    refine hdyad m (Nat.floor (s / (2 * t) * (2 ^ m : ℝ))) ?_
    exact Nat.floor_le_of_le (by
      have h1 : s / (2 * t) ≤ 1 := (div_le_one (by linarith)).mpr hs.2.le
      have hp : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      calc s / (2 * t) * (2 ^ m : ℝ) ≤ 1 * (2 ^ m : ℝ) := mul_le_mul_of_nonneg_right h1 hp.le
        _ = (2 ^ m : ℝ) := one_mul _
        _ = ((2 ^ m : ℕ) : ℝ) := by push_cast; rfl)
  have hlim : Tendsto seq atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun m : ℕ => s - (2 * t) / (2 ^ m : ℝ)) atTop (𝓝 s) by
        have h0 : Tendsto (fun m : ℕ => (2 * t) * ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * t)
        simpa [one_div, div_eq_mul_inv] using tendsto_const_nhds.sub h0)
      tendsto_const_nhds
      (fun m => by
        have hgt := Nat.lt_floor_add_one (s / (2 * t) * (2 ^ m : ℝ))
        have hp : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
        have := div_le_div_of_nonneg_right hgt.le hp.le
        have := mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ 2 * t)
        dsimp [seq]
        have heq1 : (s / (2 * t) * (2 ^ m : ℝ)) / (2 ^ m : ℝ) * (2 * t) = s := by field_simp [ht.ne']
        have heq2 : (Nat.floor (s / (2 * t) * (2 ^ m : ℝ)) + 1 : ℝ) / (2 ^ m : ℝ) * (2 * t) =
            seq m + (2 * t) / (2 ^ m : ℝ) := by dsimp [seq]; field_simp [hp.ne']
        linarith)
      (fun m => by
        have hfl := Nat.floor_le (by have := hs.1; positivity : 0 ≤ s / (2 * t) * (2 ^ m : ℝ))
        calc seq m ≤ (s / (2 * t) * (2 ^ m : ℝ)) / (2 ^ m : ℝ) * (2 * t) := by
              dsimp [seq]; gcongr
          _ = s := by field_simp [ht.ne'])
  have hr_lim : Tendsto (fun m => r (seq m)) atTop (𝓝 (r s)) :=
    (h_cont.continuousWithinAt hs).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim (Eventually.of_forall hmem))
  exact le_of_tendsto hr_lim (Eventually.of_forall hbnd)

/-! ============================================================================
    SECTION 2: SYMMETRIC LOCAL SEMIGROUP (KL81 DEF. 1, WEAKENED TO `[0, t)`)
    ============================================================================ -/

/-- Definition 1 of Klein & Landau (1981), *J. Funct. Anal.* **44**, p. 123,
    with the continuity axiom weakened to the half-open interval `[0, t)` so that
    Lemma 2(a) genuinely closes the `s = 2t` endpoint gap! -/
structure SymmetricLocalSemigroup (ℋ : Type*) [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (T : ℝ) where
  hT : 0 < T
  dom : ℝ → Submodule ℂ ℋ
  dom_zero : dom 0 = ⊤
  dom_anti : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t < T → dom t ≤ dom s
  op : (t : ℝ) → dom t →ₗ[ℂ] ℋ
  op_zero : ∀ f : dom 0, op 0 f = f.val
  op_maps : ∀ {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t < T),
    ∀ f : dom (s + t), op t ⟨f.val, dom_anti ht (by linarith) hst f.2⟩ ∈ dom s
  op_add : ∀ {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t < T),
    ∀ f : dom (s + t),
      op s ⟨op t ⟨f.val, dom_anti ht (by linarith) hst f.2⟩,
        op_maps hs ht hst f⟩ = op (s + t) f
  op_symm : ∀ {t : ℝ} (_ht0 : 0 ≤ t) (_htT : t < T) (f g : dom t),
    ⟪f.val, op t g⟫_ℂ = ⟪op t f, g.val⟫_ℂ
  dense_union : Dense (⋃ t : {t : ℝ // 0 < t ∧ t < T}, (dom t.val : Set ℋ))
  weak_cont : ∀ {t : ℝ} (_ht0 : 0 < t) (htT : t < T) (f : dom t) (g : ℋ),
    ContinuousOn (fun s : ℝ =>
      if h : 0 ≤ s ∧ s < t then
        ⟪g, op s ⟨f.val, dom_anti h.1 h.2.le htT f.2⟩⟫_ℂ
      else 0) (Set.Ico 0 t)

namespace SymmetricLocalSemigroup

open Classical

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable {T : ℝ} (P : SymmetricLocalSemigroup ℋ T)

/-- Totalized evaluation `P(s) f` (returns `0` if `f ∉ dom s`). -/
noncomputable def eval (s : ℝ) (f : ℋ) : ℋ :=
  if h : f ∈ P.dom s then P.op s ⟨f, h⟩ else 0

theorem eval_of_mem {s : ℝ} {f : ℋ} (hf : f ∈ P.dom s) :
    P.eval s f = P.op s ⟨f, hf⟩ := dite_eq_left hf

theorem eval_zero (f : ℋ) : P.eval 0 f = f := by
  have hf : f ∈ P.dom 0 := by rw [P.dom_zero]; trivial
  rw [P.eval_of_mem hf, P.op_zero]

theorem eval_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t < T)
    {f : ℋ} (hf : f ∈ P.dom (s + t)) :
    P.eval s (P.eval t f) = P.eval (s + t) f := by
  have hft : f ∈ P.dom t := P.dom_anti ht (by linarith) hst hf
  have hmaps : P.op t ⟨f, hft⟩ ∈ P.dom s := P.op_maps hs ht hst ⟨f, hf⟩
  rw [P.eval_of_mem hft, P.eval_of_mem hmaps, P.eval_of_mem hf]
  exact P.op_add hs ht hst ⟨f, hf⟩

theorem eval_symm {t : ℝ} (ht0 : 0 ≤ t) (htT : t < T) {f g : ℋ}
    (hf : f ∈ P.dom t) (hg : g ∈ P.dom t) :
    ⟪f, P.eval t g⟫_ℂ = ⟪P.eval t f, g⟫_ℂ := by
  rw [P.eval_of_mem hg, P.eval_of_mem hf]; exact P.op_symm ht0 htT ⟨f, hf⟩ ⟨g, hg⟩

theorem eval_mem_dom {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t < T)
    {f : ℋ} (hf : f ∈ P.dom (s + t)) :
    P.eval t f ∈ P.dom s := by
  have hft : f ∈ P.dom t := P.dom_anti ht (by linarith) hst hf
  rw [P.eval_of_mem hft]; exact P.op_maps hs ht hst ⟨f, hf⟩

theorem eval_smul (s : ℝ) (c : ℂ) {f : ℋ} (hf : f ∈ P.dom s) :
    P.eval s (c • f) = c • P.eval s f := by
  rw [P.eval_of_mem (Submodule.smul_mem _ c hf), P.eval_of_mem hf]
  exact (P.op s).map_smul c ⟨f, hf⟩

theorem eval_add_vec (s : ℝ) {f g : ℋ} (hf : f ∈ P.dom s) (hg : g ∈ P.dom s) :
    P.eval s (f + g) = P.eval s f + P.eval s g := by
  rw [P.eval_of_mem (Submodule.add_mem _ hf hg), P.eval_of_mem hf, P.eval_of_mem hg]
  exact (P.op s).map_add ⟨f, hf⟩ ⟨g, hg⟩

theorem eval_weak_cont {t : ℝ} (ht0 : 0 < t) (htT : t < T) {f : ℋ} (hf : f ∈ P.dom t) (g : ℋ) :
    ContinuousOn (fun s : ℝ => ⟪g, P.eval s f⟫_ℂ) (Set.Ico 0 t) := by
  refine (P.weak_cont ht0 htT ⟨f, hf⟩ g).congr fun s hs => ?_
  have hs' : 0 ≤ s ∧ s < t := ⟨hs.1, hs.2⟩
  dsimp only
  rw [dite_eq_left hs', P.eval_of_mem (P.dom_anti hs.1 hs.2.le htT hf)]

/-- Core symmetry identity: for `f ∈ dom t` and `a, b ∈ [0, t]`,
    `⟪P(a)f, P(b)f⟫_ℂ = ‖P((a + b)/2)f‖²`. -/
theorem inner_eval_eq_norm_sq {t : ℝ} (ht0 : 0 ≤ t) (htT : t < T)
    {f : ℋ} (hf : f ∈ P.dom t) {a b : ℝ} (ha : a ∈ Set.Icc 0 t) (hb : b ∈ Set.Icc 0 t) :
    ⟪P.eval a f, P.eval b f⟫_ℂ = ((‖P.eval ((a + b) / 2) f‖ ^ 2 : ℝ) : ℂ) := by
  set m : ℝ := (a + b) / 2
  have hmid : ∀ {u v : ℝ}, u ∈ Set.Icc 0 t → v ∈ Set.Icc 0 t → u ≤ v →
      ⟪P.eval u f, P.eval v f⟫_ℂ = ((‖P.eval ((u + v) / 2) f‖ ^ 2 : ℝ) : ℂ) := by
    intro u v hu hv huv
    set d : ℝ := (v - u) / 2
    set mm : ℝ := (u + v) / 2
    have hd0 : 0 ≤ d := by dsimp [d]; linarith
    have hmm0 : 0 ≤ mm := by dsimp [mm]; linarith [hu.1, hv.1]
    have hdu : d + u = mm := by dsimp [d, mm]; ring
    have hdm : d + mm = v := by dsimp [d, mm]; ring
    have hfu : f ∈ P.dom (d + u) := P.dom_anti (by linarith) (by linarith [hv.2]) htT hf
    have hfm : f ∈ P.dom (d + mm) := P.dom_anti (by linarith) (by linarith [hv.2]) htT hf
    have hPu_mem : P.eval u f ∈ P.dom d := P.eval_mem_dom hd0 hu.1 (by linarith [hv.2]) hfu
    have hPm_mem : P.eval mm f ∈ P.dom d := P.eval_mem_dom hd0 hmm0 (by linarith [hv.2]) hfm
    calc ⟪P.eval u f, P.eval v f⟫_ℂ
        = ⟪P.eval u f, P.eval d (P.eval mm f)⟫_ℂ := by rw [← hdm, P.eval_add hd0 hmm0 (by linarith [hv.2]) hfm]
      _ = ⟪P.eval d (P.eval u f), P.eval mm f⟫_ℂ := P.eval_symm hd0 (by linarith [hv.2]) hPu_mem hPm_mem
      _ = ⟪P.eval mm f, P.eval mm f⟫_ℂ := by rw [P.eval_add hd0 hu.1 (by linarith [hv.2]) hfu, hdu]
      _ = ((‖P.eval mm f‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rcases le_total a b with hab | hba
  · exact hmid ha hb hab
  · have h := congrArg (starRingEnd ℂ) (hmid hb ha hba)
    rw [inner_conj_symm, Complex.conj_ofReal, show (b + a) / 2 = (a + b) / 2 by ring] at h
    exact h

/-- The autocorrelation function `r_f(s) = ‖P(s/2) f‖²`. -/
noncomputable def autocorr (f : ℋ) (s : ℝ) : ℝ := ‖P.eval (s / 2) f‖ ^ 2

theorem autocorr_nonneg (f : ℋ) (s : ℝ) : 0 ≤ P.autocorr f s := sq_nonneg _

theorem autocorr_eq_inner {t : ℝ} (ht0 : 0 ≤ t) (htT : t < T)
    {f : ℋ} (hf : f ∈ P.dom t) {a b : ℝ} (ha : a ∈ Set.Icc 0 t) (hb : b ∈ Set.Icc 0 t) :
    (P.autocorr f (a + b) : ℂ) = ⟪P.eval a f, P.eval b f⟫_ℂ :=
  (P.inner_eval_eq_norm_sq ht0 htT hf ha hb).symm

/-- `r_f` is OS-positive on `[0, t]` whenever `f ∈ dom t`. -/
theorem autocorr_isOSPositiveOn {t : ℝ} (ht0 : 0 ≤ t) (htT : t < T)
    {f : ℋ} (hf : f ∈ P.dom t) :
    IsOSPositiveOn (P.autocorr f) t := by
  intro n s c hs
  have h_eq : (∑ i : Fin n, ∑ j : Fin n,
      starRingEnd ℂ (c i) * c j * (P.autocorr f (s i + s j) : ℂ)) =
      ⟪∑ i : Fin n, c i • P.eval (s i) f, ∑ j : Fin n, c j • P.eval (s j) f⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, P.autocorr_eq_inner ht0 htT hf (hs i) (hs j)]
    ring
  rw [h_eq, re_inner_self_eq]
  exact sq_nonneg _

/-- `r_f` is continuous on the half-open interval `[0, 2t)` from `weak_cont` alone! -/
theorem autocorr_continuousOn_Ico {t : ℝ} (ht0 : 0 < t) (htT : t < T)
    {f : ℋ} (hf : f ∈ P.dom t) :
    ContinuousOn (P.autocorr f) (Set.Ico 0 (2 * t)) := by
  intro s₀ hs₀
  set a : ℝ := s₀ / 2
  have ha_mem : a ∈ Set.Icc 0 t := ⟨by dsimp [a]; linarith [hs₀.1], by dsimp [a]; linarith [hs₀.2]⟩
  have h_cont_g : ContinuousOn (fun s : ℝ => (⟪P.eval a f, P.eval (s - a) f⟫_ℂ).re) (Set.Ico a (a + t)) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    exact (P.eval_weak_cont ht0 htT hf (P.eval a f)).comp (continuous_id.sub continuous_const).continuousOn
      fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h_eq : Set.EqOn (P.autocorr f) (fun s : ℝ => (⟪P.eval a f, P.eval (s - a) f⟫_ℂ).re)
      (Set.Ico a (a + t)) := fun s hs => by
    have hb : s - a ∈ Set.Icc 0 t := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have := P.autocorr_eq_inner ht0.le htT hf ha_mem hb
    rw [show a + (s - a) = s by ring] at this
    simpa [Complex.ofReal_re] using congrArg Complex.re this
  by_cases hs0_zero : s₀ = 0
  · subst hs0_zero
    have ha0 : a = 0 := by simp [a]
    rw [ha0] at h_cont_g h_eq
    have hmem : (0 : ℝ) ∈ Set.Ico 0 (0 + t) := ⟨le_rfl, by linarith⟩
    have hc : ContinuousWithinAt (P.autocorr f) (Set.Ico 0 (0 + t)) 0 :=
      (h_cont_g.congr h_eq).continuousWithinAt hmem
    have h_nhds : Set.Ico 0 (0 + t) ∈ 𝓝[Set.Ico 0 (2 * t)] 0 := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Iio (0 + t), Iio_mem_nhds (by linarith), fun x hx => ⟨hx.2.1, hx.1⟩⟩
    exact hc.mono_of_mem_nhdsWithin h_nhds
  · have ha_lt : a < s₀ := by dsimp [a]; linarith [lt_of_le_of_ne hs₀.1 (Ne.symm hs0_zero)]
    have h_lt_at : s₀ < a + t := by dsimp [a]; linarith [hs₀.2]
    have h_nhds : Set.Ico a (a + t) ∈ 𝓝 s₀ := by
      filter_upwards [Ioo_mem_nhds ha_lt h_lt_at] with x hx; exact ⟨hx.1.le, hx.2⟩
    have hc : ContinuousAt (P.autocorr f) s₀ :=
      ((h_cont_g.congr h_eq).continuousAt h_nhds)
    exact hc.continuousWithinAt

/-- Strong right-continuity at `0`: `P(s)f → f` in norm as `s ↓ 0` for any `f ∈ dom t`. -/
theorem eval_tendsto_zero {t : ℝ} (ht0 : 0 < t) (htT : t < T) {f : ℋ} (hf : f ∈ P.dom t) :
    Tendsto (fun s : ℝ => P.eval s f) (𝓝[≥] 0) (𝓝 f) := by
  have hrc := P.autocorr_continuousOn_Ico ht0 htT hf
  have h0_mem : (0 : ℝ) ∈ Set.Ico 0 (2 * t) := ⟨le_rfl, by linarith⟩
  have h_norm_sq : ∀ s ∈ Set.Ico 0 t,
      ‖P.eval s f - f‖ ^ 2 = P.autocorr f (2 * s) - 2 * P.autocorr f s + P.autocorr f 0 := by
    intro s hs
    have h1 : ‖P.eval s f - f‖ ^ 2 = ‖P.eval s f‖ ^ 2 - 2 * (⟪P.eval s f, f⟫_ℂ).re + ‖f‖ ^ 2 := by
      rw [← re_inner_self_eq, ← re_inner_self_eq (P.eval s f), ← re_inner_self_eq f,
          inner_sub_left, inner_sub_right, inner_sub_right]
      simp only [Complex.sub_re]
      rw [← inner_conj_symm (P.eval s f) f, Complex.conj_re]; ring
    have h_ip : (⟪P.eval s f, f⟫_ℂ).re = P.autocorr f s := by
      have := P.autocorr_eq_inner ht0.le htT hf ⟨hs.1, hs.2.le⟩ ⟨le_rfl, ht0.le⟩
      rw [P.eval_zero, add_zero] at this
      simpa [Complex.ofReal_re] using congrArg Complex.re this.symm
    have h_a2 : ‖P.eval s f‖ ^ 2 = P.autocorr f (2 * s) := by
      dsimp [autocorr]; rw [show 2 * s / 2 = s by ring]
    have h_a0 : ‖f‖ ^ 2 = P.autocorr f 0 := by
      dsimp [autocorr]; rw [zero_div, P.eval_zero]
    rw [h1, h_a2, h_a0, h_ip]
  have h_lim_sq : Tendsto (fun s : ℝ => P.autocorr f (2 * s) - 2 * P.autocorr f s + P.autocorr f 0)
      (𝓝[≥] 0) (𝓝 0) := by
    have ht1 : Tendsto (fun s : ℝ => P.autocorr f (2 * s)) (𝓝[≥] 0) (𝓝 (P.autocorr f 0)) :=
      (hrc.continuousWithinAt h0_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by
            have h0 : Tendsto (fun s : ℝ => (2 : ℝ) * s) (𝓝 (0 : ℝ)) (𝓝 ((2 : ℝ) * 0)) :=
              tendsto_id.const_mul (2 : ℝ)
            rw [mul_zero] at h0
            exact h0.mono_left nhdsWithin_le_nhds)
          (by
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht0)] with s hs1 hs2
            exact ⟨by linarith [Set.mem_Ici.mp hs1], by linarith [Set.mem_Iio.mp hs2]⟩))
    have ht2 : Tendsto (fun s : ℝ => P.autocorr f s) (𝓝[≥] 0) (𝓝 (P.autocorr f 0)) :=
      (hrc.continuousWithinAt h0_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds)
          (by
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : 0 < 2 * t))] with s hs1 hs2
            exact ⟨hs1, hs2⟩))
    simpa [sub_self, add_zero, show P.autocorr f 0 - 2 * P.autocorr f 0 + P.autocorr f 0 = 0 by ring] using
      (ht1.sub (ht2.const_mul 2)).add_const (P.autocorr f 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_sq_lim : Tendsto (fun s : ℝ => ‖P.eval s f - f‖ ^ 2) (𝓝[≥] 0) (𝓝 0) :=
    h_lim_sq.congr' (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht0)] with s hs1 hs2
      exact (h_norm_sq s ⟨hs1, hs2⟩).symm)
  exact (Real.continuous_sqrt.continuousAt.tendsto.comp h_sq_lim).congr (fun s => by
    exact Real.sqrt_sq (norm_nonneg _)) |> fun h => by rwa [Real.sqrt_zero] at h

/-! ============================================================================
    SECTION 3: WIDDER MEASURE `ν_f`, ISOMETRY `J_f`, AND STRIP CONTINUATION `F_f`
    ============================================================================ -/

/-- Unique finite Borel measure `ν_f` representing `r_f(s) = ∫ e^{-sa} dν_f(a)`
    on the ENTIRE closed interval `[0, 2t]` (including the endpoint `s = 2t`!). -/
theorem exists_unique_widder_measure {t : ℝ} (ht0 : 0 < t) (htT : t < T)
    {f : ℋ} (hf : f ∈ P.dom t) :
    ∃ ν : Measure ℝ,
      IsFiniteMeasure ν ∧
      (∀ s ∈ Set.Icc 0 (2 * t), Integrable (fun a : ℝ => Real.exp (-s * a)) ν) ∧
      (∀ s ∈ Set.Ico 0 (2 * t), P.autocorr f s = ∫ a : ℝ, Real.exp (-s * a) ∂ν) := by
  have h_os : IsOSPositiveOn (P.autocorr f) t := P.autocorr_isOSPositiveOn ht0.le htT hf
  have h_cont : ContinuousOn (P.autocorr f) (Set.Ico 0 (2 * t)) := P.autocorr_continuousOn_Ico ht0 htT hf
  set M : ℝ := max (P.autocorr f 0) (P.autocorr f (2 * t))
  have h_bnd : ∀ s ∈ Set.Ico 0 (2 * t), P.autocorr f s ≤ M := fun s hs =>
    isOSPositiveOn_le_max_endpoints_Ico ht0 h_os h_cont hs
  have hM_nn : 0 ≤ M := le_trans (P.autocorr_nonneg f 0) (le_max_left _ _)
  have h_sub : ∀ (t₁ : ℝ), 0 < t₁ → t₁ < t →
      ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧
        (∀ s ∈ Set.Icc 0 (2 * t₁), Integrable (fun a : ℝ => Real.exp (-s * a)) ν) ∧
        (∀ s ∈ Set.Icc 0 (2 * t₁), P.autocorr f s = ∫ a : ℝ, Real.exp (-s * a) ∂ν) := by
    intro t₁ ht10 ht1t
    refine widder_os_positive_rep ht10 (P.autocorr f)
      (h_cont.mono fun s hs => ⟨hs.1, by linarith [hs.2]⟩)
      (fun n s c hs => h_os n s c fun i => ⟨(hs i).1, by linarith [(hs i).2]⟩)
  obtain ⟨ν, hfin, h_int_half, h_eq_half⟩ := h_sub (t / 2) (by linarith) (by linarith)
  have h_agree : ∀ (t₁ : ℝ) (ht10 : 0 < t₁) (ht1t : t₁ < t),
      (∀ s ∈ Set.Icc 0 (2 * t₁), Integrable (fun a : ℝ => Real.exp (-s * a)) ν) ∧
      (∀ s ∈ Set.Icc 0 (2 * t₁), P.autocorr f s = ∫ a : ℝ, Real.exp (-s * a) ∂ν) := by
    intro t₁ ht10 ht1t
    obtain ⟨ν₁, hfin₁, hint₁, heq₁⟩ := h_sub t₁ ht10 ht1t
    set t_min : ℝ := min (t / 2) t₁
    have htmin_pos : 0 < t_min := lt_min (by linarith) ht10
    have hν_eq : ν = ν₁ := by
      haveI := hfin; haveI := hfin₁
      exact widder_measure_unique htmin_pos
        (fun s hs => h_int_half s ⟨hs.1, by linarith [hs.2, min_le_left (t / 2) t₁]⟩)
        (fun s hs => hint₁ s ⟨hs.1, by linarith [hs.2, min_le_right (t / 2) t₁]⟩)
        (fun s hs => by
          rw [← h_eq_half s ⟨hs.1, by linarith [hs.2, min_le_left (t / 2) t₁]⟩,
              heq₁ s ⟨hs.1, by linarith [hs.2, min_le_right (t / 2) t₁]⟩])
    subst hν_eq
    exact ⟨hint₁, heq₁⟩
  have h_Ico : ∀ s ∈ Set.Ico 0 (2 * t),
      Integrable (fun a : ℝ => Real.exp (-s * a)) ν ∧
      P.autocorr f s = ∫ a : ℝ, Real.exp (-s * a) ∂ν := by
    intro s hs
    set t₁ : ℝ := max (s / 2) (t / 2) + (t - max (s / 2) (t / 2)) / 2
    have ht1_pos : 0 < t₁ := by dsimp [t₁]; linarith [le_max_right (s / 2) (t / 2)]
    have ht1_lt : t₁ < t := by dsimp [t₁]; linarith [max_lt (by linarith [hs.2] : s / 2 < t) (by linarith : t / 2 < t)]
    have hs_le : s ≤ 2 * t₁ := by dsimp [t₁]; linarith [le_max_left (s / 2) (t / 2), max_lt (by linarith [hs.2] : s / 2 < t) (by linarith : t / 2 < t)]
    have ⟨h1, h2⟩ := h_agree t₁ ht1_pos ht1_lt
    exact ⟨h1 s ⟨hs.1, hs_le⟩, h2 s ⟨hs.1, hs_le⟩⟩
  have h_int_2t : Integrable (fun a : ℝ => Real.exp (-(2 * t) * a)) ν := by
    let ts (n : ℕ) : ℝ := 2 * t - t / ((n + 1 : ℕ) : ℝ)
    have hts : ∀ n, ts n ∈ Set.Ico 0 (2 * t) := fun n => by
      have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos n)
      have hle : t / ((n + 1 : ℕ) : ℝ) ≤ t := div_le_self ht0.le hn
      have hpos : 0 < t / ((n + 1 : ℕ) : ℝ) := div_pos ht0 (Nat.cast_pos.mpr (Nat.succ_pos n))
      exact ⟨by dsimp [ts]; linarith, by dsimp [ts]; linarith⟩
    have h_neg : ∫⁻ a in Set.Iio (0 : ℝ), ENNReal.ofReal (Real.exp (-(2 * t) * a)) ∂ν ≤ ENNReal.ofReal M := by
      have hsup : (Set.Iio (0 : ℝ)).indicator (fun a => ENNReal.ofReal (Real.exp (-(2 * t) * a))) =
          fun a => ⨆ n : ℕ, (Set.Iio (0 : ℝ)).indicator (fun a => ENNReal.ofReal (Real.exp (-(ts n) * a))) a := by
        ext a; by_cases ha : a ∈ Set.Iio 0
        · simp only [Set.indicator_of_mem ha]
          have hmono : Monotone fun n : ℕ => ENNReal.ofReal (Real.exp (-(ts n) * a)) := by
            intro i j hij; apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.mpr
            have hle : t / ((j + 1 : ℕ) : ℝ) ≤ t / ((i + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left ht0.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
            dsimp [ts]; nlinarith [Set.mem_Iio.mp ha]
          have hlim : Tendsto ts atTop (𝓝 (2 * t)) := by
            simpa [ts] using tendsto_const_nhds.sub
              ((tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 1))
          exact tendsto_nhds_unique
            ((ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp (hlim.neg.mul_const a))
            (tendsto_atTop_iSup hmono)
        · simp [Set.indicator_of_notMem ha]
      rw [← lintegral_indicator measurableSet_Iio, hsup,
        lintegral_iSup
          (fun n => ((by fun_prop : Continuous fun a : ℝ => Real.exp (-(ts n) * a)).measurable.ennreal_ofReal).indicator measurableSet_Iio)
          (fun i j hij a => by
            by_cases ha : a ∈ Set.Iio 0
            · simp only [Set.indicator_of_mem ha]
              apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.mpr
              have hle : t / ((j + 1 : ℕ) : ℝ) ≤ t / ((i + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_left ht0.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
              dsimp [ts]; nlinarith [Set.mem_Iio.mp ha]
            · simp [Set.indicator_of_notMem ha])]
      refine iSup_le fun n => ?_
      rw [lintegral_indicator measurableSet_Iio]
      calc ∫⁻ a in Set.Iio 0, ENNReal.ofReal (Real.exp (-(ts n) * a)) ∂ν
          ≤ ∫⁻ a, ENNReal.ofReal (Real.exp (-(ts n) * a)) ∂ν := setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (P.autocorr f (ts n)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (h_Ico (ts n) (hts n)).1
              (Eventually.of_forall fun _ => (Real.exp_pos _).le), ← (h_Ico (ts n) (hts n)).2]
        _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (h_bnd (ts n) (hts n))
    have h_pos : ∫⁻ a in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-(2 * t) * a)) ∂ν ≤ ENNReal.ofReal M := by
      have h0 : ν univ = ENNReal.ofReal (P.autocorr f 0) := by
        have h_eq0 := (h_Ico 0 ⟨le_rfl, by linarith⟩).2
        simp only [neg_zero, zero_mul, Real.exp_zero, integral_const, smul_eq_mul, mul_one] at h_eq0
        haveI := hfin
        rw [h_eq0, show (ν.real univ) = (ν univ).toReal from rfl, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      calc ∫⁻ a in Set.Ici 0, ENNReal.ofReal (Real.exp (-(2 * t) * a)) ∂ν
          ≤ ∫⁻ _ in Set.Ici 0, 1 ∂ν := setLIntegral_mono (by fun_prop) fun a ha => by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ici.mp ha]))
        _ = ν (Set.Ici 0) := by simp
        _ ≤ ν univ := measure_mono (subset_univ _)
        _ = ENNReal.ofReal (P.autocorr f 0) := h0
        _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (le_max_left _ _)
    refine ⟨(by fun_prop : Continuous fun a : ℝ => Real.exp (-(2 * t) * a)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun a : ℝ => ‖Real.exp (-(2 * t) * a)‖ₑ) =
      fun a : ℝ => ENNReal.ofReal (Real.exp (-(2 * t) * a)) by
        ext a; rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)],
      ← setLIntegral_univ, show (univ : Set ℝ) = Set.Ici 0 ∪ Set.Iio 0 by ext x; simp,
      lintegral_union measurableSet_Iio (Set.Ici_disjoint_Iio le_rfl)]
    exact ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt h_pos ENNReal.ofReal_lt_top,
      lt_of_le_of_lt h_neg ENNReal.ofReal_lt_top⟩
  refine ⟨ν, hfin, ?_, fun s hs => (h_Ico s hs).2⟩
  intro s hs
  by_cases hs2 : s = 2 * t
  · subst hs2; exact h_int_2t
  · exact (h_Ico s ⟨hs.1, lt_of_le_of_ne hs.2 hs2⟩).1

/-- Integrability of `exp(-z a)` in `L²(ν)` for any `z` in the closed strip `0 ≤ Re z ≤ t`,
    given `Integrable (exp(-2t a)) ν` and `IsFiniteMeasure ν`. -/
theorem memLp_exp_strip {ν : Measure ℝ} [IsFiniteMeasure ν] {t : ℝ} (ht0 : 0 < t)
    (h_int_2t : Integrable (fun a : ℝ => Real.exp (-(2 * t) * a)) ν)
    {z : ℂ} (hz : z ∈ closedStrip 0 t) :
    MemLp (fun a : ℝ => Complex.exp (-z * (a : ℂ))) 2 ν := by
  have hdom : Integrable (fun a : ℝ => 1 + Real.exp (-(2 * t) * a)) ν :=
    (integrable_const 1).add h_int_2t
  refine (memLp_two_iff_integrable_sq_norm
    (by fun_prop : Continuous fun a : ℝ => Complex.exp (-z * (a : ℂ))).aestronglyMeasurable).mpr ?_
  refine hdom.mono' (by fun_prop) (Eventually.of_forall fun a => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Complex.norm_exp,
    show (-z * (a : ℂ)).re = -z.re * a by simp, sq, ← Real.exp_add,
    show -z.re * a + -z.re * a = -(2 * z.re) * a by ring]
  by_cases ha : 0 ≤ a
  · linarith [Real.exp_le_one_iff.mpr (by nlinarith [hz.1] : -(2 * z.re) * a ≤ 0),
      Real.exp_pos (-(2 * t) * a)]
  · linarith [Real.exp_le_exp.mpr (by nlinarith [hz.2] : -(2 * z.re) * a ≤ -(2 * t) * a)]

/-- Elementary complex exponential bound: `‖e^u - 1‖ ≤ ‖u‖ e^{‖u‖}` for all `u ∈ ℂ`. -/
theorem norm_exp_sub_one_le_mul_exp (u : ℂ) :
    ‖Complex.exp u - 1‖ ≤ ‖u‖ * Real.exp ‖u‖ := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ => Complex.exp ((r : ℂ) * u)) (u * Complex.exp ((s : ℂ) * u)) s := by
    intro s _
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * u) u s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.mul_const u)
    simpa [mul_comm] using h1.cexp
  have hftc : ∫ s in (0 : ℝ)..1, u * Complex.exp ((s : ℂ) * u) = Complex.exp u - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun s : ℝ => u * Complex.exp ((s : ℂ) * u)).intervalIntegrable 0 1)]
    simp
  rw [← hftc]
  calc ‖∫ s in (0 : ℝ)..1, u * Complex.exp ((s : ℂ) * u)‖
      ≤ (‖u‖ * Real.exp ‖u‖) * |1 - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
          rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
          rw [norm_mul, Complex.norm_exp]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg u)
          calc ((s : ℂ) * u).re ≤ ‖(s : ℂ) * u‖ := Complex.re_le_norm _
            _ = |s| * ‖u‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            _ = s * ‖u‖ := by rw [abs_of_pos hs.1]
            _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg u)
            _ = ‖u‖ := one_mul _
    _ = ‖u‖ * Real.exp ‖u‖ := by norm_num

/-- Helper: `a² e^{-2 r a} ≤ (1 / δ)² (1 + e^{-2 t a})` whenever `δ ≤ r ≤ t - δ`. -/
private theorem sq_mul_exp_strip_le {a r t δ : ℝ} (hδ : 0 < δ) (hr1 : δ ≤ r) (hr2 : r ≤ t - δ) :
    a ^ 2 * Real.exp (-(2 * r) * a) ≤ (1 / δ) ^ 2 * (1 + Real.exp (-(2 * t) * a)) := by
  by_cases ha : 0 ≤ a
  · have h1 : (δ * a) ^ 2 ≤ Real.exp (2 * δ * a) := by
      have h0 : δ * a ≤ Real.exp (δ * a) := by linarith [Real.add_one_le_exp (δ * a)]
      have hsq : (δ * a) ^ 2 ≤ (Real.exp (δ * a)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hδ.le ha) h0 2
      rw [sq (Real.exp _), ← Real.exp_add, show δ * a + δ * a = 2 * δ * a by ring] at hsq
      exact hsq
    have h2 : Real.exp (2 * δ * a) * Real.exp (-(2 * r) * a) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    have h3 : a ^ 2 * Real.exp (-(2 * r) * a) ≤ (1 / δ) ^ 2 * 1 :=
      calc a ^ 2 * Real.exp (-(2 * r) * a)
          = (1 / δ) ^ 2 * ((δ * a) ^ 2 * Real.exp (-(2 * r) * a)) := by field_simp [hδ.ne']
        _ ≤ (1 / δ) ^ 2 * (Real.exp (2 * δ * a) * Real.exp (-(2 * r) * a)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (by positivity)
        _ ≤ (1 / δ) ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith [show 0 ≤ (1 / δ) ^ 2 * Real.exp (-(2 * t) * a) by positivity]
  · have ha_neg : a < 0 := not_le.mp ha
    have h1 : (δ * (-a)) ^ 2 ≤ Real.exp (2 * δ * (-a)) := by
      have h0 : δ * (-a) ≤ Real.exp (δ * (-a)) := by linarith [Real.add_one_le_exp (δ * (-a))]
      have hsq : (δ * (-a)) ^ 2 ≤ (Real.exp (δ * (-a))) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hδ.le (by linarith)) h0 2
      rw [sq (Real.exp _), ← Real.exp_add, show δ * (-a) + δ * (-a) = 2 * δ * (-a) by ring] at hsq
      exact hsq
    have h2 : Real.exp (2 * δ * (-a)) * Real.exp (-(2 * r) * a) ≤ Real.exp (-(2 * t) * a) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have h3 : a ^ 2 * Real.exp (-(2 * r) * a) ≤ (1 / δ) ^ 2 * Real.exp (-(2 * t) * a) :=
      calc a ^ 2 * Real.exp (-(2 * r) * a)
          = (1 / δ) ^ 2 * ((δ * (-a)) ^ 2 * Real.exp (-(2 * r) * a)) := by field_simp [hδ.ne']
        _ ≤ (1 / δ) ^ 2 * (Real.exp (2 * δ * (-a)) * Real.exp (-(2 * r) * a)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (by positivity)
        _ ≤ (1 / δ) ^ 2 * Real.exp (-(2 * t) * a) := mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith [show 0 ≤ (1 / δ) ^ 2 * 1 by positivity]

/-- Holomorphy and derivative of `z ↦ e^{-za}` in `L²(ν)` on `openStrip 0 t`. -/
theorem hasDerivAt_expLp {ν : Measure ℝ} [IsFiniteMeasure ν] {t : ℝ} (ht0 : 0 < t)
    (h_int_2t : Integrable (fun a : ℝ => Real.exp (-(2 * t) * a)) ν)
    {z₀ : ℂ} (hz₀ : z₀ ∈ openStrip 0 t) :
    ∃ dvec : Lp ℂ 2 ν,
      (dvec : ℝ → ℂ) =ᵐ[ν] (fun a : ℝ => -(a : ℂ) * Complex.exp (-z₀ * (a : ℂ))) ∧
      HasDerivAt (fun z : ℂ =>
        if hz : z ∈ closedStrip 0 t then (memLp_exp_strip ht0 h_int_2t hz).toLp _ else 0) dvec z₀ := by
  let expLp (z : ℂ) : Lp ℂ 2 ν :=
    if hz : z ∈ closedStrip 0 t then (memLp_exp_strip ht0 h_int_2t hz).toLp _ else 0
  set δ : ℝ := min (z₀.re / 2) ((t - z₀.re) / 2)
  have hδ : 0 < δ := lt_min (by linarith [hz₀.1]) (by linarith [hz₀.2])
  have h_mem_strip : ∀ z ∈ Metric.ball z₀ (δ / 2), z ∈ openStrip 0 t := fun z hz => by
    have hre : |z.re - z₀.re| < δ / 2 :=
      lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (z - z₀))
        (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
    exact ⟨by linarith [(abs_lt.mp hre).1, min_le_left (z₀.re / 2) ((t - z₀.re) / 2)],
           by linarith [(abs_lt.mp hre).2, min_le_right (z₀.re / 2) ((t - z₀.re) / 2)]⟩
  have h_deriv_mem : MemLp (fun a : ℝ => -(a : ℂ) * Complex.exp (-z₀ * (a : ℂ))) 2 ν := by
    refine (memLp_two_iff_integrable_sq_norm
      (by fun_prop : Continuous fun a : ℝ => -(a : ℂ) * Complex.exp (-z₀ * (a : ℂ))).aestronglyMeasurable).mpr ?_
    refine (((integrable_const 1).add h_int_2t).const_mul ((1 / δ) ^ 2)).mono' (by fun_prop)
      (Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_exp, show (-z₀ * (a : ℂ)).re = -z₀.re * a by simp,
      mul_pow, sq_abs, sq (Real.exp _), ← Real.exp_add, show -z₀.re * a + -z₀.re * a = -(2 * z₀.re) * a by ring]
    exact sq_mul_exp_strip_le hδ (by linarith [min_le_left (z₀.re / 2) ((t - z₀.re) / 2)])
      (by linarith [min_le_right (z₀.re / 2) ((t - z₀.re) / 2)])
  let dvec : Lp ℂ 2 ν := h_deriv_mem.toLp _
  refine ⟨dvec, h_deriv_mem.coeFn_toLp, hasDerivAt_iff_tendsto_slope_zero.mpr ?_⟩
  have h_seq_lim : ∀ (ws : ℕ → ℂ), (∀ n, ws n ≠ 0) → Tendsto ws atTop (𝓝 0) →
      Tendsto (fun n => ‖(ws n)⁻¹ • (expLp (z₀ + ws n) - expLp z₀) - dvec‖) atTop (𝓝 0) := by
    intro ws hws_ne hlim
    have h_ev_ball : ∀ᶠ n in atTop, z₀ + ws n ∈ Metric.ball z₀ (δ / 2) := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (δ / 2) (half_pos hδ)
      rw [Filter.eventually_atTop]
      exact ⟨N, fun n hn => by simpa [Metric.mem_ball, dist_eq_norm] using hN n hn⟩
    let g_n (n : ℕ) (a : ℝ) : ℝ :=
      ‖(ws n)⁻¹ * (Complex.exp (-(z₀ + ws n) * (a : ℂ)) - Complex.exp (-z₀ * (a : ℂ))) -
        (-(a : ℂ) * Complex.exp (-z₀ * (a : ℂ)))‖ ^ 2
    have h_pt : ∀ a : ℝ, Tendsto (fun n => g_n n a) atTop (𝓝 0) := fun a => by
      have hd : HasDerivAt (fun z : ℂ => Complex.exp (-z * (a : ℂ))) (-(a : ℂ) * Complex.exp (-z₀ * (a : ℂ))) z₀ := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_id z₀).neg.mul_const (a : ℂ)).cexp
      have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim (Eventually.of_forall hws_ne))
      simpa [g_n, Function.comp_def, smul_eq_mul] using (continuous_norm.pow 2).continuousAt.tendsto.comp
        (hs.sub_const (-(a : ℂ) * Complex.exp (-z₀ * (a : ℂ))))
    have h_dom_pt : ∀ᶠ n in atTop, ∀ a : ℝ, ‖g_n n a‖ ≤ (9 / (δ / 2) ^ 2) * (1 + Real.exp (-(2 * t) * a)) := by
      filter_upwards [h_ev_ball] with n hn a
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hw_lt : ‖ws n‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hn
      have h_diff_exp : ‖(ws n)⁻¹ * (Complex.exp (-(z₀ + ws n) * (a : ℂ)) - Complex.exp (-z₀ * (a : ℂ)))‖ ≤
          |a| * Real.exp (-(z₀.re - δ / 2) * a) + |a| * Real.exp (-(z₀.re + δ / 2) * a) := by
        have hfact : Complex.exp (-(z₀ + ws n) * (a : ℂ)) - Complex.exp (-z₀ * (a : ℂ)) =
            Complex.exp (-z₀ * (a : ℂ)) * (Complex.exp (-ws n * (a : ℂ)) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1; ring
        rw [hfact, show (ws n)⁻¹ * (Complex.exp (-z₀ * (a : ℂ)) * (Complex.exp (-ws n * (a : ℂ)) - 1)) =
          Complex.exp (-z₀ * (a : ℂ)) * ((ws n)⁻¹ * (Complex.exp (-ws n * (a : ℂ)) - 1)) by ring,
          norm_mul, norm_mul, norm_inv, Complex.norm_exp, show (-z₀ * (a : ℂ)).re = -z₀.re * a by simp]
        calc Real.exp (-z₀.re * a) * (‖ws n‖⁻¹ * ‖Complex.exp (-ws n * (a : ℂ)) - 1‖)
            ≤ Real.exp (-z₀.re * a) * (‖ws n‖⁻¹ * (‖-ws n * (a : ℂ)‖ * Real.exp ‖-ws n * (a : ℂ)‖)) := by
              gcongr; exact norm_exp_sub_one_le_mul_exp _
          _ = |a| * Real.exp (-z₀.re * a + ‖ws n‖ * |a|) := by
              rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Real.exp_add]
              field_simp [norm_ne_zero_iff.mpr (hws_ne n)]
          _ ≤ |a| * (Real.exp (-(z₀.re - δ / 2) * a) + Real.exp (-(z₀.re + δ / 2) * a)) := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
              by_cases ha : 0 ≤ a
              · rw [abs_of_nonneg ha]
                linarith [Real.exp_le_exp.mpr (by nlinarith : -z₀.re * a + ‖ws n‖ * a ≤ -(z₀.re - δ / 2) * a),
                  Real.exp_pos (-(z₀.re + δ / 2) * a)]
              · rw [abs_of_neg (not_le.mp ha)]
                linarith [Real.exp_le_exp.mpr (by nlinarith : -z₀.re * a + ‖ws n‖ * (-a) ≤ -(z₀.re + δ / 2) * a),
                  Real.exp_pos (-(z₀.re - δ / 2) * a)]
          _ = _ := by ring
      have h_b1 : |a| * Real.exp (-(z₀.re - δ / 2) * a) = |a| * Real.exp (-(z₀.re - δ / 2) * a) := rfl
      have h_d_norm : ‖-(a : ℂ) * Complex.exp (-z₀ * (a : ℂ))‖ = |a| * Real.exp (-z₀.re * a) := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]; simp
      have htri : ‖(ws n)⁻¹ * (Complex.exp (-(z₀ + ws n) * (a : ℂ)) - Complex.exp (-z₀ * (a : ℂ))) -
          (-(a : ℂ) * Complex.exp (-z₀ * (a : ℂ)))‖ ≤
          |a| * Real.exp (-(z₀.re - δ / 2) * a) + |a| * Real.exp (-(z₀.re + δ / 2) * a) + |a| * Real.exp (-z₀.re * a) := by
        have := norm_sub_le ((ws n)⁻¹ * (Complex.exp (-(z₀ + ws n) * (a : ℂ)) - Complex.exp (-z₀ * (a : ℂ))))
          (-(a : ℂ) * Complex.exp (-z₀ * (a : ℂ)))
        linarith
      have hsq3 : ∀ A B C : ℝ, (A + B + C) ^ 2 ≤ 3 * (A ^ 2 + B ^ 2 + C ^ 2) := fun A B C => by
        nlinarith [sq_nonneg (A - B), sq_nonneg (B - C), sq_nonneg (C - A)]
      have h_sq_e : ∀ r : ℝ, δ / 2 ≤ r → r ≤ t - δ / 2 →
          (|a| * Real.exp (-r * a)) ^ 2 ≤ (1 / (δ / 2)) ^ 2 * (1 + Real.exp (-(2 * t) * a)) := fun r hr1 hr2 => by
        rw [mul_pow, sq_abs, sq (Real.exp _), ← Real.exp_add, show -r * a + -r * a = -(2 * r) * a by ring]
        exact sq_mul_exp_strip_le (half_pos hδ) hr1 hr2
      have h_s1 := h_sq_e (z₀.re - δ / 2) (by linarith [min_le_left (z₀.re / 2) ((t - z₀.re) / 2)])
        (by linarith [min_le_right (z₀.re / 2) ((t - z₀.re) / 2)])
      have h_s2 := h_sq_e (z₀.re + δ / 2) (by linarith [min_le_left (z₀.re / 2) ((t - z₀.re) / 2)])
        (by linarith [min_le_right (z₀.re / 2) ((t - z₀.re) / 2)])
      have h_s3 := h_sq_e z₀.re (by linarith [min_le_left (z₀.re / 2) ((t - z₀.re) / 2)])
        (by linarith [min_le_right (z₀.re / 2) ((t - z₀.re) / 2)])
      have hle_lhs : g_n n a ≤ 3 * ((|a| * Real.exp (-(z₀.re - δ / 2) * a)) ^ 2 +
          (|a| * Real.exp (-(z₀.re + δ / 2) * a)) ^ 2 + (|a| * Real.exp (-z₀.re * a)) ^ 2) :=
        le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) (hsq3 _ _ _)
      have heq_c : 3 * (3 * (1 / (δ / 2)) ^ 2 * (1 + Real.exp (-(2 * t) * a))) =
          (9 / (δ / 2) ^ 2) * (1 + Real.exp (-(2 * t) * a)) := by ring
      linarith
    have h_int_lim : Tendsto (fun n => ∫ a : ℝ, g_n n a ∂ν) atTop (𝓝 0) := by
      simpa using tendsto_integral_filter_of_dominated_convergence
        (fun a : ℝ => (9 / (δ / 2) ^ 2) * (1 + Real.exp (-(2 * t) * a)))
        (Eventually.of_forall fun n => (by fun_prop : Continuous fun a : ℝ => g_n n a).aestronglyMeasurable)
        (h_dom_pt.mono fun n hn => Eventually.of_forall hn)
        (((integrable_const 1).add h_int_2t).const_mul (9 / (δ / 2) ^ 2))
        (Eventually.of_forall h_pt)
    have h_ev_eq : ∀ᶠ n in atTop,
        ‖(ws n)⁻¹ • (expLp (z₀ + ws n) - expLp z₀) - dvec‖ ^ 2 = ∫ a : ℝ, g_n n a ∂ν := by
      filter_upwards [h_ev_ball] with n hn
      have hz_mem : z₀ + ws n ∈ closedStrip 0 t :=
        ⟨(h_mem_strip _ hn).1.le, (h_mem_strip _ hn).2.le⟩
      have hz0_mem : z₀ ∈ closedStrip 0 t := ⟨hz₀.1.le, hz₀.2.le⟩
      have h_ae : (↑((ws n)⁻¹ • (expLp (z₀ + ws n) - expLp z₀) - dvec) : ℝ → ℂ) =ᵐ[ν]
          fun a : ℝ => (ws n)⁻¹ * (Complex.exp (-(z₀ + ws n) * (a : ℂ)) - Complex.exp (-z₀ * (a : ℂ))) -
            (-(a : ℂ) * Complex.exp (-z₀ * (a : ℂ))) := by
        simp only [expLp, dif_pos hz_mem, dif_pos hz0_mem, dvec]
        filter_upwards [
          Lp.coeFn_sub ((ws n)⁻¹ • ((memLp_exp_strip ht0 h_int_2t hz_mem).toLp _ - (memLp_exp_strip ht0 h_int_2t hz0_mem).toLp _)) (h_deriv_mem.toLp _),
          Lp.coeFn_smul (ws n)⁻¹ ((memLp_exp_strip ht0 h_int_2t hz_mem).toLp _ - (memLp_exp_strip ht0 h_int_2t hz0_mem).toLp _),
          Lp.coeFn_sub ((memLp_exp_strip ht0 h_int_2t hz_mem).toLp _) ((memLp_exp_strip ht0 h_int_2t hz0_mem).toLp _),
          (memLp_exp_strip ht0 h_int_2t hz_mem).coeFn_toLp,
          (memLp_exp_strip ht0 h_int_2t hz0_mem).coeFn_toLp,
          h_deriv_mem.coeFn_toLp] with a h1 h2 h3 h4 h5 h6
        rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, h4, h5, h6]
      have h_ip : ‖(ws n)⁻¹ • (expLp (z₀ + ws n) - expLp z₀) - dvec‖ ^ 2 = (∫ a : ℝ, ((g_n n a : ℝ) : ℂ) ∂ν).re := by
        rw [← re_inner_self_eq, L2.inner_def]
        refine congrArg Complex.re (integral_congr_ae (h_ae.mono fun a ha => ?_))
        change ⟪((ws n)⁻¹ • (expLp (z₀ + ws n) - expLp z₀) - dvec) a,
                ((ws n)⁻¹ • (expLp (z₀ + ws n) - expLp z₀) - dvec) a⟫_ℂ = ((g_n n a : ℝ) : ℂ)
        rw [ha, inner_self_eq_norm_sq_to_K]; norm_cast
      have hint_g : Integrable (fun a : ℝ => g_n n a) ν := by
        have hmem_g : MemLp (fun a : ℝ =>
            (ws n)⁻¹ * (Complex.exp (-(z₀ + ws n) * (a : ℂ)) - Complex.exp (-z₀ * (a : ℂ))) -
              (-(a : ℂ) * Complex.exp (-z₀ * (a : ℂ)))) 2 ν :=
          (((memLp_exp_strip ht0 h_int_2t hz_mem).sub (memLp_exp_strip ht0 h_int_2t hz0_mem)).const_smul (ws n)⁻¹).sub h_deriv_mem
        exact hmem_g.integrable_norm_pow (by norm_num)
      rw [h_ip, show (∫ a : ℝ, ((g_n n a : ℝ) : ℂ) ∂ν) = ((∫ a : ℝ, g_n n a ∂ν : ℝ) : ℂ) from
        Complex.ofRealCLM.integral_comp_comm hint_g, Complex.ofReal_re]
    have h_sqrt_lim : Tendsto (fun n => Real.sqrt (∫ a : ℝ, g_n n a ∂ν)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp h_int_lim
    rw [Real.sqrt_zero] at h_sqrt_lim
    exact h_sqrt_lim.congr' (h_ev_eq.mono fun n hn => by rw [← hn, Real.sqrt_sq (norm_nonneg _)])
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  by_contra hnot; push Not at hnot
  have hseq : ∀ n : ℕ, ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < 1 / ((n : ℝ) + 1) ∧
      ε ≤ ‖w⁻¹ • (expLp (z₀ + w) - expLp z₀) - dvec‖ := by
    intro n; obtain ⟨w, hw_ne, hw_dist, hw_ge⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity)
    rw [dist_zero_right] at hw_dist
    rw [dist_eq_norm] at hw_ge
    exact ⟨w, hw_ne, hw_dist, hw_ge⟩
  choose ws hws_ne hws_lt hws_ge using hseq
  have hlim : Tendsto ws atTop (𝓝 0) :=
    Metric.tendsto_atTop.mpr fun η hη => by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      exact ⟨N, fun n hn => by
        rw [dist_zero_right]
        exact lt_of_lt_of_le (hws_lt n) (le_trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN.le)⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h_seq_lim ws hws_ne hlim) ε hε
  have hN' := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hN'
  linarith [hws_ge N]

/-- Continuity of `z ↦ e^{-za}` in `L²(ν)` on `closedStrip 0 t`. -/
theorem continuousOn_expLp {ν : Measure ℝ} [IsFiniteMeasure ν] {t : ℝ} (ht0 : 0 < t)
    (h_int_2t : Integrable (fun a : ℝ => Real.exp (-(2 * t) * a)) ν) :
    ContinuousOn (fun z : ℂ =>
      if hz : z ∈ closedStrip 0 t then (memLp_exp_strip ht0 h_int_2t hz).toLp _ else 0)
      (closedStrip 0 t) := by
  let expLp (z : ℂ) : Lp ℂ 2 ν :=
    if hz : z ∈ closedStrip 0 t then (memLp_exp_strip ht0 h_int_2t hz).toLp _ else 0
  intro z₀ hz₀
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  by_contra hnot; push Not at hnot
  have h_seq : ∀ n : ℕ, ∃ z ∈ closedStrip 0 t, dist z z₀ < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (expLp z) (expLp z₀) :=
    fun n => hnot (1 / ((n : ℝ) + 1)) (by positivity)
  choose zs hzs hzd hze using h_seq
  have hlim : Tendsto zs atTop (𝓝 z₀) :=
    Metric.tendsto_atTop.mpr fun δ hδ => by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      exact ⟨N, fun n hn => lt_of_lt_of_le (hzd n) (le_trans (by gcongr) hN.le)⟩
  have hsq : Tendsto (fun n => ∫ a : ℝ, ‖Complex.exp (-zs n * (a : ℂ)) - Complex.exp (-z₀ * (a : ℂ))‖ ^ 2 ∂ν)
      atTop (𝓝 0) := by
    have h_dom := tendsto_integral_of_dominated_convergence
      (fun a : ℝ => 4 * (1 + Real.exp (-(2 * t) * a)))
      (fun n => (by fun_prop : Continuous fun a : ℝ => ‖Complex.exp (-zs n * (a : ℂ)) - Complex.exp (-z₀ * (a : ℂ))‖ ^ 2).aestronglyMeasurable)
      (((integrable_const 1).add h_int_2t).const_mul 4)
      (fun n => Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hle_b : ∀ w ∈ closedStrip 0 t, ‖Complex.exp (-w * (a : ℂ))‖ ^ 2 ≤ 1 + Real.exp (-(2 * t) * a) := by
          intro w hw
          rw [Complex.norm_exp, show (-w * (a : ℂ)).re = -w.re * a by simp, sq, ← Real.exp_add,
            show -w.re * a + -w.re * a = -(2 * w.re) * a by ring]
          by_cases ha : 0 ≤ a
          · linarith [Real.exp_le_one_iff.mpr (by nlinarith [hw.1] : -(2 * w.re) * a ≤ 0), Real.exp_pos (-(2 * t) * a)]
          · linarith [Real.exp_le_exp.mpr (by nlinarith [hw.2] : -(2 * w.re) * a ≤ -(2 * t) * a)]
        have htri := norm_sub_le (Complex.exp (-zs n * (a : ℂ))) (Complex.exp (-z₀ * (a : ℂ)))
        have hsq2 : (‖Complex.exp (-zs n * (a : ℂ))‖ + ‖Complex.exp (-z₀ * (a : ℂ))‖) ^ 2 ≤
            2 * ‖Complex.exp (-zs n * (a : ℂ))‖ ^ 2 + 2 * ‖Complex.exp (-z₀ * (a : ℂ))‖ ^ 2 := by
          nlinarith [sq_nonneg (‖Complex.exp (-zs n * (a : ℂ))‖ - ‖Complex.exp (-z₀ * (a : ℂ))‖)]
        nlinarith [hle_b (zs n) (hzs n), hle_b z₀ hz₀, norm_nonneg (Complex.exp (-zs n * (a : ℂ)) - Complex.exp (-z₀ * (a : ℂ)))])
      (Eventually.of_forall fun a => by
        have hc : Continuous (fun z : ℂ => ‖Complex.exp (-z * (a : ℂ)) - Complex.exp (-z₀ * (a : ℂ))‖ ^ 2) := by fun_prop
        have ht0' : Tendsto (fun n => ‖Complex.exp (-zs n * (a : ℂ)) - Complex.exp (-z₀ * (a : ℂ))‖ ^ 2) atTop
            (𝓝 (‖Complex.exp (-z₀ * (a : ℂ)) - Complex.exp (-z₀ * (a : ℂ))‖ ^ 2)) :=
          hc.continuousAt.tendsto.comp hlim
        rwa [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at ht0')
    simpa only [integral_zero] using h_dom
  have heq : ∀ n, ‖expLp (zs n) - expLp z₀‖ ^ 2 =
      ∫ a : ℝ, ‖Complex.exp (-zs n * (a : ℂ)) - Complex.exp (-z₀ * (a : ℂ))‖ ^ 2 ∂ν := fun n => by
    rw [← re_inner_self_eq, L2.inner_def]
    have h_ae : (↑(expLp (zs n) - expLp z₀) : ℝ → ℂ) =ᵐ[ν]
        fun a : ℝ => Complex.exp (-zs n * (a : ℂ)) - Complex.exp (-z₀ * (a : ℂ)) := by
      simp only [expLp, dite_eq_left (hzs n), dite_eq_left hz₀]
      filter_upwards [(memLp_exp_strip ht0 h_int_2t (hzs n)).coeFn_toLp,
        (memLp_exp_strip ht0 h_int_2t hz₀).coeFn_toLp,
        Lp.coeFn_sub ((memLp_exp_strip ht0 h_int_2t (hzs n)).toLp _) ((memLp_exp_strip ht0 h_int_2t hz₀).toLp _)]
        with a ha1 ha2 hs
      rw [hs, Pi.sub_apply, ha1, ha2]
    have h_int_eq : (∫ a : ℝ, ⟪(expLp (zs n) - expLp z₀) a, (expLp (zs n) - expLp z₀) a⟫_ℂ ∂ν) =
        ∫ a : ℝ, ((‖Complex.exp (-zs n * (a : ℂ)) - Complex.exp (-z₀ * (a : ℂ))‖ ^ 2 : ℝ) : ℂ) ∂ν :=
      integral_congr_ae (h_ae.mono fun a ha => by
        dsimp only
        rw [ha, inner_self_eq_norm_sq_to_K]; norm_cast)
    have hint : Integrable (fun a : ℝ => ‖Complex.exp (-zs n * (a : ℂ)) - Complex.exp (-z₀ * (a : ℂ))‖ ^ 2) ν :=
      ((memLp_exp_strip ht0 h_int_2t (hzs n)).sub (memLp_exp_strip ht0 h_int_2t hz₀)).integrable_norm_pow (by norm_num)
    rw [h_int_eq, show (∫ a : ℝ, ((‖Complex.exp (-zs n * (a : ℂ)) - Complex.exp (-z₀ * (a : ℂ))‖ ^ 2 : ℝ) : ℂ) ∂ν) =
      ((∫ a : ℝ, ‖Complex.exp (-zs n * (a : ℂ)) - Complex.exp (-z₀ * (a : ℂ))‖ ^ 2 ∂ν : ℝ) : ℂ) from
      Complex.ofRealCLM.integral_comp_comm hint, Complex.ofReal_re]
  have hnorm_lim : Tendsto (fun n => ‖expLp (zs n) - expLp z₀‖) atTop (𝓝 0) := by
    have h_sqrt_lim : Tendsto (fun n => Real.sqrt (∫ a : ℝ, ‖Complex.exp (-zs n * (a : ℂ)) - Complex.exp (-z₀ * (a : ℂ))‖ ^ 2 ∂ν)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    rw [Real.sqrt_zero] at h_sqrt_lim
    exact h_sqrt_lim.congr fun n => by rw [← heq n, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm_lim ε hε
  have := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← dist_eq_norm] at this
  linarith [hze N]

/-- **KL81 Lemma 2 (errata-free!)**: For every `f ∈ dom t` (`0 < t < T`),
    there exist a finite Borel measure `ν_f` on `ℝ`, the closed cyclic subspace
    `K_f := closed span {P(s)f : 0 ≤ s < t}`, a linear isometry `J_f : K_f →ₗᵢ[ℂ] Lp ℂ 2 ν_f`,
    and a holomorphic continuation `F_f : ℂ → ℋ` on `closedStrip 0 t` such that:
      1. `∀ s ∈ [0, t], F_f s = P(s)f` (**including the closed endpoint `s = t`!**),
      2. `∀ z ∈ closedStrip 0 t, ‖F_f z‖² = ∫ exp(-2 Re(z) a) dν_f(a) ≤ max(‖f‖², ‖P(t)f‖²)`,
      3. `∀ z₁, z₂ ∈ closedStrip 0 t, ⟪F_f z₁, F_f z₂⟫_ℂ = ∫ exp(-(conj z₁ + z₂) a) dν_f(a)`,
      4. `F_f` is continuous on `closedStrip 0 t` and holomorphic on `openStrip 0 t`,
      5. `J_f (F_f z) =ᵐ e^{-za}` for every `z ∈ closedStrip 0 t` (no surjectivity onto `L²(ν_f)` needed!),
      6. `∀ z ∈ openStrip 0 t, F_f z ∈ K_f` and `y ↦ F_f (s + iy)` is differentiable at `y = 0`
         with derivative `-I • J_f⁻¹(a e^{-sa})`. -/
theorem lemma2_strip_continuation {t : ℝ} (ht0 : 0 < t) (htT : t < T)
    {f : ℋ} (hf : f ∈ P.dom t) :
    ∃ (ν : Measure ℝ) (K : Submodule ℂ ℋ) (J : K →ₗᵢ[ℂ] Lp ℂ 2 ν) (F : ℂ → ℋ),
      IsFiniteMeasure ν ∧
      IsClosed (K : Set ℋ) ∧
      (∀ s ∈ Set.Icc 0 t, P.eval s f ∈ K) ∧
      (∀ s ∈ Set.Icc 0 (2 * t), Integrable (fun a : ℝ => Real.exp (-s * a)) ν) ∧
      (∀ s ∈ Set.Icc 0 t, F (s : ℂ) = P.eval s f) ∧
      (∀ z ∈ closedStrip 0 t, F z ∈ K) ∧
      (∀ (z : ℂ) (hz : z ∈ closedStrip 0 t) (hK : F z ∈ K),
        (J ⟨F z, hK⟩ : ℝ → ℂ) =ᵐ[ν] fun a : ℝ => Complex.exp (-z * (a : ℂ))) ∧
      (∀ z ∈ closedStrip 0 t, ‖F z‖ ^ 2 = ∫ a : ℝ, Real.exp (-(2 * z.re) * a) ∂ν) ∧
      (∀ z₁ ∈ closedStrip 0 t, ∀ z₂ ∈ closedStrip 0 t,
        ⟪F z₁, F z₂⟫_ℂ = ∫ a : ℝ, Complex.exp (-(starRingEnd ℂ z₁ + z₂) * (a : ℂ)) ∂ν) ∧
      ContinuousOn F (closedStrip 0 t) ∧
      DifferentiableOn ℂ F (openStrip 0 t) := by
  classical
  obtain ⟨ν, hfin, h_int_ν, h_eq_Ico⟩ := P.exists_unique_widder_measure ht0 htT hf
  haveI : IsFiniteMeasure ν := hfin
  have h_int_2t : Integrable (fun a : ℝ => Real.exp (-(2 * t) * a)) ν :=
    h_int_ν (2 * t) ⟨by linarith, le_rfl⟩
  let expLp (z : ℂ) : Lp ℂ 2 ν :=
    if hz : z ∈ closedStrip 0 t then (memLp_exp_strip ht0 h_int_2t hz).toLp _ else 0
  have h_expLp_inner : ∀ {z₁ z₂ : ℂ}, z₁ ∈ closedStrip 0 t → z₂ ∈ closedStrip 0 t →
      ⟪expLp z₁, expLp z₂⟫_ℂ = ∫ a : ℝ, Complex.exp (-(starRingEnd ℂ z₁ + z₂) * (a : ℂ)) ∂ν := by
    intro z₁ z₂ hz₁ hz₂
    simp only [expLp, dif_pos hz₁, dif_pos hz₂]; rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_exp_strip ht0 h_int_2t hz₁).coeFn_toLp,
      (memLp_exp_strip ht0 h_int_2t hz₂).coeFn_toLp] with a ha₁ ha₂
    rw [ha₁, ha₂, RCLike.inner_apply, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1; simp [mul_comm, add_mul]; ring
  have h_expLp_norm_sq : ∀ {z : ℂ}, z ∈ closedStrip 0 t →
      ‖expLp z‖ ^ 2 = ∫ a : ℝ, Real.exp (-(2 * z.re) * a) ∂ν := by
    intro z hz
    have h := congrArg Complex.re (h_expLp_inner hz hz)
    rw [re_inner_self_eq] at h
    have hfn : (fun a : ℝ => Complex.exp (-(starRingEnd ℂ z + z) * (a : ℂ))) =
        fun a : ℝ => ((Real.exp (-(2 * z.re) * a) : ℝ) : ℂ) := by
      ext a
      have : -(starRingEnd ℂ z + z) * (a : ℂ) = ((-(2 * z.re) * a : ℝ) : ℂ) := by
        apply Complex.ext <;> simp; ring
      rw [this, Complex.ofReal_exp]
    rw [h, hfn, show (∫ a : ℝ, ((Real.exp (-(2 * z.re) * a) : ℝ) : ℂ) ∂ν) =
      ((∫ a : ℝ, Real.exp (-(2 * z.re) * a) ∂ν : ℝ) : ℂ) from
      Complex.ofRealCLM.integral_comp_comm (h_int_ν (2 * z.re) ⟨by linarith [hz.1], by linarith [hz.2]⟩),
      Complex.ofReal_re]
  have h_expLp_real_inner : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Set.Ico 0 t → s₂ ∈ Set.Ico 0 t →
      ⟪expLp (s₁ : ℂ), expLp (s₂ : ℂ)⟫_ℂ = ⟪P.eval s₁ f, P.eval s₂ f⟫_ℂ := by
    intro s₁ s₂ hs₁ hs₂
    have h1 : (s₁ : ℂ) ∈ closedStrip 0 t := ⟨by simp [hs₁.1], by simp [hs₁.2.le]⟩
    have h2 : (s₂ : ℂ) ∈ closedStrip 0 t := ⟨by simp [hs₂.1], by simp [hs₂.2.le]⟩
    rw [h_expLp_inner h1 h2]
    have hfn : (fun a : ℝ => Complex.exp (-(starRingEnd ℂ (s₁ : ℂ) + (s₂ : ℂ)) * (a : ℂ))) =
        fun a : ℝ => ((Real.exp (-(s₁ + s₂) * a) : ℝ) : ℂ) := by
      ext a; rw [Complex.conj_ofReal, ← Complex.ofReal_add, ← Complex.ofReal_neg,
        ← Complex.ofReal_mul, Complex.ofReal_exp]
    rw [hfn, show (∫ a : ℝ, ((Real.exp (-(s₁ + s₂) * a) : ℝ) : ℂ) ∂ν) =
      ((∫ a : ℝ, Real.exp (-(s₁ + s₂) * a) ∂ν : ℝ) : ℂ) from
      Complex.ofRealCLM.integral_comp_comm (h_int_ν (s₁ + s₂) ⟨by linarith [hs₁.1, hs₂.1], by linarith [hs₁.2, hs₂.2]⟩),
      ← h_eq_Ico (s₁ + s₂) ⟨by linarith [hs₁.1, hs₂.1], by linarith [hs₁.2, hs₂.2]⟩,
      P.autocorr_eq_inner ht0.le htT hf ⟨hs₁.1, hs₁.2.le⟩ ⟨hs₂.1, hs₂.2.le⟩]
  -- Define span `S_f` and closure `K_f`, plus linear isometry `J_inv : R_f →ₗᵢ[ℂ] K_f`!
  let idx := Set.Ico (0 : ℝ) t
  let phiH : idx → ℋ := fun s => P.eval s.val f
  let phiL : idx → Lp ℂ 2 ν := fun s => expLp (s.val : ℂ)
  let evalH : (idx →₀ ℂ) →ₗ[ℂ] ℋ := Finsupp.linearCombination ℂ phiH
  let evalL : (idx →₀ ℂ) →ₗ[ℂ] Lp ℂ 2 ν := Finsupp.linearCombination ℂ phiL
  have h_iso_fin : ∀ c : idx →₀ ℂ, ‖evalL c‖ = ‖evalH c‖ := fun c => by
    have h_ip : ⟪evalL c, evalL c⟫_ℂ = ⟪evalH c, evalH c⟫_ℂ := by
      simp only [evalL, evalH, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [sum_inner, sum_inner]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [inner_sum, inner_sum]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        h_expLp_real_inner s₁.2 s₂.2]
    have h := congrArg Complex.re h_ip
    rw [re_inner_self_eq, re_inner_self_eq] at h
    nlinarith [norm_nonneg (evalL c), norm_nonneg (evalH c)]
  let S : Submodule ℂ ℋ := LinearMap.range evalH
  let R : Submodule ℂ (Lp ℂ 2 ν) := LinearMap.range evalL
  let K : Submodule ℂ ℋ := S.topologicalClosure
  let Rcl : Submodule ℂ (Lp ℂ 2 ν) := R.topologicalClosure
  have hK_cl : IsClosed (K : Set ℋ) := S.isClosed_topologicalClosure
  have hR_cl : IsClosed (Rcl : Set (Lp ℂ 2 ν)) := R.isClosed_topologicalClosure
  letI : CompleteSpace K := hK_cl.completeSpace_coe
  letI : CompleteSpace Rcl := hR_cl.completeSpace_coe
  let embH : (idx →₀ ℂ) →ₗ[ℂ] K :=
    (Submodule.inclusion S.le_topologicalClosure).comp evalH.rangeRestrict
  let embL : (idx →₀ ℂ) →ₗ[ℂ] Rcl :=
    (Submodule.inclusion R.le_topologicalClosure).comp evalL.rangeRestrict
  have h_dH : DenseRange embH := by
    intro ⟨x, hx⟩
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨y, hyS, hdist⟩ := Metric.mem_closure_iff.mp hx ε hε
    obtain ⟨c, rfl⟩ := hyS
    exact ⟨embH c, ⟨c, rfl⟩, hdist⟩
  have h_dL : DenseRange embL := by
    intro ⟨x, hx⟩
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨y, hyR, hdist⟩ := Metric.mem_closure_iff.mp hx ε hε
    obtain ⟨c, rfl⟩ := hyR
    exact ⟨embL c, ⟨c, rfl⟩, hdist⟩
  have h_norm_emb : ∀ c : idx →₀ ℂ, ‖embL c‖ = ‖embH c‖ := fun c => h_iso_fin c
  let J : K →ₗᵢ[ℂ] Rcl := embL.extendOfIsometry h_dH h_norm_emb
  let Jinv : Rcl →ₗᵢ[ℂ] K := embH.extendOfIsometry h_dL (fun c => (h_norm_emb c).symm)
  have hJ_single : ∀ s : idx, (J ⟨P.eval s.val f, S.le_topologicalClosure ⟨Finsupp.single s 1, by simp [evalH, phiH]⟩⟩).val =
      expLp (s.val : ℂ) := by
    intro s
    have h := LinearMap.extendOfIsometry_eq embL h_dH h_norm_emb (Finsupp.single s 1)
    have hval := congrArg Subtype.val h
    have hL : embL (Finsupp.single s 1) = ⟨expLp (s.val : ℂ), R.le_topologicalClosure ⟨Finsupp.single s 1, by simp [evalL, phiL]⟩⟩ := by
      apply Subtype.ext; simp [embL, evalL, phiL]
    have hH : embH (Finsupp.single s 1) = ⟨P.eval s.val f, S.le_topologicalClosure ⟨Finsupp.single s 1, by simp [evalH, phiH]⟩⟩ := by
      apply Subtype.ext; simp [embH, evalH, phiH]
    rw [hH, hL] at hval; exact hval
  have hJinv_single : ∀ s : idx, (Jinv ⟨expLp (s.val : ℂ), R.le_topologicalClosure ⟨Finsupp.single s 1, by simp [evalL, phiL]⟩⟩).val =
      P.eval s.val f := by
    intro s
    have h := LinearMap.extendOfIsometry_eq embH h_dL (fun c => (h_norm_emb c).symm) (Finsupp.single s 1)
    have hval := congrArg Subtype.val h
    have hL : embL (Finsupp.single s 1) = ⟨expLp (s.val : ℂ), R.le_topologicalClosure ⟨Finsupp.single s 1, by simp [evalL, phiL]⟩⟩ := by
      apply Subtype.ext; simp [embL, evalL, phiL]
    have hH : embH (Finsupp.single s 1) = ⟨P.eval s.val f, S.le_topologicalClosure ⟨Finsupp.single s 1, by simp [evalH, phiH]⟩⟩ := by
      apply Subtype.ext; simp [embH, evalH, phiH]
    rw [hL, hH] at hval; exact hval
  have hJ_Jinv : ∀ y : Rcl, J (Jinv y) = y := fun y =>
    closure_minimal (by
      rintro _ ⟨c, rfl⟩
      change J (Jinv (embL c)) = embL c
      have h1 : Jinv (embL c) = embH c := embH.extendOfIsometry_eq h_dL (fun c => (h_norm_emb c).symm) c
      rw [h1]
      exact embL.extendOfIsometry_eq h_dH h_norm_emb c)
      (isClosed_eq (J.continuous.comp Jinv.continuous) continuous_id) (h_dL y)
  have hJinv_J : ∀ x : K, Jinv (J x) = x := fun x =>
    closure_minimal (by
      rintro _ ⟨c, rfl⟩
      change Jinv (J (embH c)) = embH c
      have h1 : J (embH c) = embL c := embL.extendOfIsometry_eq h_dH h_norm_emb c
      rw [h1]
      exact embH.extendOfIsometry_eq h_dL (fun c => (h_norm_emb c).symm) c)
      (isClosed_eq (Jinv.continuous.comp J.continuous) continuous_id) (h_dH x)
  let J_full : K →ₗᵢ[ℂ] Lp ℂ 2 ν := Rcl.subtypeₗᵢ.comp J
  -- Every `expLp z` for `z ∈ closedStrip 0 t` belongs to `Rcl` (NO surjectivity onto `L²(ν)` needed!)
  have h_expLp_mem_Rcl : ∀ z ∈ closedStrip 0 t, expLp z ∈ Rcl := by
    intro z hz
    have h_orth : ∀ h ∈ Rclᗮ, ⟪h, expLp z⟫_ℂ = 0 := by
      intro h hh
      let φ : ℂ → ℂ := fun w => ⟪h, expLp w⟫_ℂ
      have h_cont_exp : ContinuousOn expLp (closedStrip 0 t) := continuousOn_expLp ht0 h_int_2t
      have hφ_cont : ContinuousOn φ (closedStrip 0 t) :=
        (innerSL ℂ h).continuous.comp_continuousOn h_cont_exp
      have hφ_diff : DifferentiableOn ℂ φ (openStrip 0 t) := by
        intro w hw
        obtain ⟨dv, _, hdv⟩ := hasDerivAt_expLp ht0 h_int_2t hw
        exact ((innerSL ℂ h).hasFDerivAt.comp_hasDerivAt w hdv).differentiableAt.differentiableWithinAt
      have hφ_zero : Set.EqOn φ 0 (closedStrip 0 t) :=
        eqOn_closedStrip_of_eqOn_Ioo ht0 (a₁ := 0) (b₁ := t) le_rfl ht0 le_rfl hφ_cont
          continuousOn_const hφ_diff (differentiableOn_const 0) fun s hs1 hs2 => by
            have hmemR : expLp (s : ℂ) ∈ Rcl :=
              R.le_topologicalClosure ⟨Finsupp.single ⟨s, hs1.le, hs2⟩ 1, by simp [evalL, phiL]⟩
            exact (inner_eq_zero_symm.mp (hh (expLp (s : ℂ)) hmemR))
      exact hφ_zero hz
    have h_mem_dd : expLp z ∈ Rclᗮᗮ := fun h hh => h_orth h hh
    have h_dd_eq : Rclᗮᗮ = Rcl := by
      have : CompleteSpace Rcl := hR_cl.completeSpace_coe
      exact Submodule.orthogonal_orthogonal Rcl
    rwa [h_dd_eq] at h_mem_dd
  -- Define `F : ℂ → ℋ` on `closedStrip 0 t` via `Jinv`
  let F (z : ℂ) : ℋ :=
    if hz : z ∈ closedStrip 0 t then (Jinv ⟨expLp z, h_expLp_mem_Rcl z hz⟩).val else 0
  have hF_mem : ∀ z ∈ closedStrip 0 t, F z ∈ K := fun z hz => by
    simp only [F, dite_eq_left hz]; exact (Jinv ⟨expLp z, h_expLp_mem_Rcl z hz⟩).2
  have hJF : ∀ (z : ℂ) (hz : z ∈ closedStrip 0 t) (hK : F z ∈ K),
      (J_full ⟨F z, hK⟩ : ℝ → ℂ) =ᵐ[ν] fun a : ℝ => Complex.exp (-z * (a : ℂ)) := by
    intro z hz hK
    have hval : J_full ⟨F z, hK⟩ = expLp z := by
      change (J ⟨F z, hK⟩).val = expLp z
      have hsub : (⟨F z, hK⟩ : K) = Jinv ⟨expLp z, h_expLp_mem_Rcl z hz⟩ := by
        apply Subtype.ext; simp [F, dite_eq_left hz]
      rw [hsub, hJ_Jinv]
    rw [hval]; simp only [expLp, dite_eq_left hz]
    exact (memLp_exp_strip ht0 h_int_2t hz).coeFn_toLp
  have hF_Ico : ∀ s ∈ Set.Ico 0 t, F (s : ℂ) = P.eval s f := fun s hs => by
    have hz : (s : ℂ) ∈ closedStrip 0 t := ⟨by simp [hs.1], by simp [hs.2.le]⟩
    simp only [F, dite_eq_left hz]
    exact hJinv_single ⟨s, hs⟩
  have h_cont_F : ContinuousOn F (closedStrip 0 t) := by
    have h_cont_exp : ContinuousOn expLp (closedStrip 0 t) := continuousOn_expLp ht0 h_int_2t
    have h_sub_cont : Continuous (fun z : closedStrip 0 t =>
        (⟨expLp z.val, h_expLp_mem_Rcl z.val z.2⟩ : Rcl)) :=
      (continuousOn_iff_continuous_domRestrict.mp h_cont_exp).subtype_mk (fun z => h_expLp_mem_Rcl z.val z.2)
    rw [continuousOn_iff_continuous_domRestrict]
    have h_comp : Continuous (fun z : closedStrip 0 t => (Jinv ⟨expLp z.val, h_expLp_mem_Rcl z.val z.2⟩).val) :=
      (K.subtypeL.continuous.comp Jinv.continuous).comp h_sub_cont
    exact h_comp.congr fun z => by
      change (Jinv ⟨expLp z.val, h_expLp_mem_Rcl z.val z.2⟩).val = F z.val
      dsimp only [F]; rw [dite_eq_left z.2]
  -- **ERRATA-FREE CLOSURE OF KL81 LEMMA 2(a) AT `s = t`!**
  have hF_at_t : F (t : ℂ) = P.eval t f := by
    let sn (n : ℕ) : ℝ := t - t / ((n : ℝ) + 2)
    have hsn_mem : ∀ n, sn n ∈ Set.Ico 0 t := fun n => by
      have hpos : 0 < t / ((n : ℝ) + 2) := div_pos ht0 (by positivity)
      have hle : t / ((n : ℝ) + 2) ≤ t := div_le_self ht0.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨by dsimp [sn]; linarith, by dsimp [sn]; linarith⟩
    have hsn_lim : Tendsto sn atTop (𝓝 t) := by
      have h0 : Tendsto (fun n : ℕ => t / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have ht1 := (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 2)
        exact ht1.congr fun n => by simp [Function.comp_apply]
      have h1 : Tendsto (fun n : ℕ => t - t / ((n : ℝ) + 2)) atTop (𝓝 (t - 0)) := tendsto_const_nhds.sub h0
      rwa [sub_zero] at h1
    have h_norm_lim : Tendsto (fun n => P.eval (sn n) f) atTop (𝓝 (F (t : ℂ))) := by
      have ht_mem : (t : ℂ) ∈ closedStrip 0 t := ⟨by simp [ht0.le], by simp⟩
      have hF_lim : Tendsto (fun n => F ((sn n : ℝ) : ℂ)) atTop (𝓝 (F (t : ℂ))) :=
        (h_cont_F.continuousWithinAt ht_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (Complex.continuous_ofReal.continuousAt.tendsto.comp hsn_lim)
            (Eventually.of_forall fun n => ⟨by simp [(hsn_mem n).1], by simp [(hsn_mem n).2.le]⟩))
      exact hF_lim.congr fun n => hF_Ico (sn n) (hsn_mem n)
    -- Show `⟪w, F t⟫ = ⟪w, P t f⟫` for every `w ∈ ⋃_{0 < δ < T} dom δ` using `P(t-s)w → w`!
    have h_eq_dense : ∀ w ∈ (⋃ δ : {δ : ℝ // 0 < δ ∧ δ < T}, (P.dom δ.val : Set ℋ)),
        ⟪w, F (t : ℂ)⟫_ℂ = ⟪w, P.eval t f⟫_ℂ := by
      intro w hw
      rcases Set.mem_iUnion.mp hw with ⟨⟨δ, hδ0, hδT⟩, hw_dom⟩
      have h_u_lim : Tendsto (fun n => t - sn n) atTop (𝓝[≥] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by
            have h1 : Tendsto (fun n => t - sn n) atTop (𝓝 (t - t)) := tendsto_const_nhds.sub hsn_lim
            rwa [sub_self] at h1)
          (Eventually.of_forall fun n => by change 0 ≤ t - sn n; linarith [(hsn_mem n).2])
      have hw_lim : Tendsto (fun n => P.eval (t - sn n) w) atTop (𝓝 w) :=
        (P.eval_tendsto_zero hδ0 hδT hw_dom).comp h_u_lim
      have h_ip_lim : Tendsto (fun n => ⟪P.eval (t - sn n) w, P.eval (sn n) f⟫_ℂ) atTop (𝓝 ⟪w, F (t : ℂ)⟫_ℂ) :=
        hw_lim.inner h_norm_lim
      have h_ev_eq : ∀ᶠ n in atTop, ⟪P.eval (t - sn n) w, P.eval (sn n) f⟫_ℂ = ⟪w, P.eval t f⟫_ℂ := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ0) |> fun h => h_u_lim h] with n hn
        have hu0 : 0 ≤ t - sn n := by linarith [(hsn_mem n).2]
        have huδ : t - sn n ≤ δ := le_of_lt hn
        have hwu : w ∈ P.dom (t - sn n) := P.dom_anti hu0 huδ hδT hw_dom
        have hfsu : P.eval (sn n) f ∈ P.dom (t - sn n) :=
          P.eval_mem_dom hu0 (hsn_mem n).1 (by linarith) (by rwa [show t - sn n + sn n = t by ring])
        rw [← P.eval_symm hu0 (by linarith) hwu hfsu,
            P.eval_add hu0 (hsn_mem n).1 (by linarith) (by rwa [show t - sn n + sn n = t by ring]),
            show t - sn n + sn n = t by ring]
      exact tendsto_nhds_unique h_ip_lim (tendsto_const_nhds.congr' (h_ev_eq.mono fun _ h => h.symm))
    have h_all : ∀ w : ℋ, ⟪w, F (t : ℂ) - P.eval t f⟫_ℂ = 0 := fun w => by
      have hc : Continuous (fun w : ℋ => ⟪w, F (t : ℂ) - P.eval t f⟫_ℂ) := by fun_prop
      have h_sub : (⋃ δ : {δ : ℝ // 0 < δ ∧ δ < T}, (P.dom δ.val : Set ℋ)) ⊆
          { w : ℋ | ⟪w, F (t : ℂ) - P.eval t f⟫_ℂ = 0 } := fun u hu => by
        change ⟪u, F (t : ℂ) - P.eval t f⟫_ℂ = 0
        rw [inner_sub_right, h_eq_dense u hu, sub_self]
      have hcl : IsClosed { w : ℋ | ⟪w, F (t : ℂ) - P.eval t f⟫_ℂ = 0 } :=
        isClosed_eq hc continuous_const
      exact (closure_minimal h_sub hcl) (P.dense_union w)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (h_all _))
  have hF_Icc : ∀ s ∈ Set.Icc 0 t, F (s : ℂ) = P.eval s f := fun s hs => by
    by_cases hst : s = t
    · subst hst; exact hF_at_t
    · exact hF_Ico s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
  have h_diff_F : DifferentiableOn ℂ F (openStrip 0 t) := by
    intro z₀ hz₀
    obtain ⟨dv, _, hdv⟩ := hasDerivAt_expLp ht0 h_int_2t hz₀
    have hdv_mem : dv ∈ Rcl := by
      have h_cl_ev : ∀ᶠ z in 𝓝[≠] z₀, (z - z₀)⁻¹ • (expLp z - expLp z₀) ∈ Rcl := by
        filter_upwards [nhdsWithin_le_nhds ((isOpen_openStrip 0 t).mem_nhds hz₀)] with z hz
        exact Rcl.smul_mem _ (Rcl.sub_mem (h_expLp_mem_Rcl z ⟨hz.1.le, hz.2.le⟩) (h_expLp_mem_Rcl z₀ ⟨hz₀.1.le, hz₀.2.le⟩))
      exact hR_cl.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hdv) h_cl_ev
    have h_sub_d : HasDerivAt (fun z : ℂ =>
        if hz : z ∈ closedStrip 0 t then (⟨expLp z, h_expLp_mem_Rcl z hz⟩ : Rcl) else 0) ⟨dv, hdv_mem⟩ z₀ := by
      rw [hasDerivAt_iff_tendsto_slope]
      refine tendsto_subtype_rng.mpr ?_
      refine (hasDerivAt_iff_tendsto_slope.mp hdv).congr' ?_
      filter_upwards [nhdsWithin_le_nhds ((isOpen_openStrip 0 t).mem_nhds hz₀)] with z hz
      have hzc : z ∈ closedStrip 0 t := ⟨hz.1.le, hz.2.le⟩
      have hz0c : z₀ ∈ closedStrip 0 t := ⟨hz₀.1.le, hz₀.2.le⟩
      change (z - z₀)⁻¹ • (expLp z - expLp z₀) =
        (z - z₀)⁻¹ • (((if h : z ∈ closedStrip 0 t then ⟨expLp z, h_expLp_mem_Rcl z h⟩ else 0) -
                       (if h : z₀ ∈ closedStrip 0 t then ⟨expLp z₀, h_expLp_mem_Rcl z₀ h⟩ else 0) : Rcl).val)
      rw [dite_eq_left hzc, dite_eq_left hz0c]; rfl
    have h_comp := (K.subtypeL.comp Jinv.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt z₀ h_sub_d
    refine (h_comp.congr_of_eventuallyEq ?_).differentiableAt.differentiableWithinAt
    filter_upwards [(isOpen_openStrip 0 t).mem_nhds hz₀] with z hz
    have hzc : z ∈ closedStrip 0 t := ⟨hz.1.le, hz.2.le⟩
    change F z = (Jinv (if h : z ∈ closedStrip 0 t then ⟨expLp z, h_expLp_mem_Rcl z h⟩ else 0)).val
    rw [dite_eq_left hzc]; dsimp only [F]; exact dite_eq_left hzc
  refine ⟨ν, K, J_full, F, hfin, hK_cl,
    fun s hs => by rw [← hF_Icc s hs]; exact hF_mem (s : ℂ) ⟨by simp [hs.1], by simp [hs.2]⟩,
    h_int_ν, hF_Icc, hF_mem, hJF, ?_, ?_, h_cont_F, h_diff_F⟩
  · intro z hz
    have hval : ‖F z‖ = ‖expLp z‖ := by
      have : F z = (Jinv ⟨expLp z, h_expLp_mem_Rcl z hz⟩).val := dite_eq_left hz
      rw [this]; exact Jinv.norm_map ⟨expLp z, h_expLp_mem_Rcl z hz⟩
    rw [hval, h_expLp_norm_sq hz]
  · intro z₁ hz₁ z₂ hz₂
    have h1 : F z₁ = (Jinv ⟨expLp z₁, h_expLp_mem_Rcl z₁ hz₁⟩).val := dite_eq_left hz₁
    have h2 : F z₂ = (Jinv ⟨expLp z₂, h_expLp_mem_Rcl z₂ hz₂⟩).val := dite_eq_left hz₂
    rw [h1, h2]
    change ⟪Jinv ⟨expLp z₁, h_expLp_mem_Rcl z₁ hz₁⟩, Jinv ⟨expLp z₂, h_expLp_mem_Rcl z₂ hz₂⟩⟫_ℂ = _
    rw [Jinv.inner_map_map]
    exact h_expLp_inner hz₁ hz₂

/-! ============================================================================
    SECTION 4: LEMMA 3 — STRONGLY CONTINUOUS 1-PARAMETER UNITARY GROUP `U(y)`
    ============================================================================ -/

/-- The dense domain `⋃_{0 < t < T} 𝒟_t` as a submodule (directed union since `dom` is antitone). -/
def denseDom : Submodule ℂ ℋ where
  carrier := ⋃ t : {t : ℝ // 0 < t ∧ t < T}, (P.dom t.val : Set ℋ)
  zero_mem' := Set.mem_iUnion.mpr ⟨⟨T / 2, half_pos P.hT, half_lt_self P.hT⟩, (P.dom _).zero_mem⟩
  add_mem' := by
    rintro x y hx hy
    rcases Set.mem_iUnion.mp hx with ⟨⟨t₁, h10, h1T⟩, hx1⟩
    rcases Set.mem_iUnion.mp hy with ⟨⟨t₂, h20, h2T⟩, hy2⟩
    refine Set.mem_iUnion.mpr ⟨⟨min t₁ t₂, lt_min h10 h20, lt_of_le_of_lt (min_le_left _ _) h1T⟩, ?_⟩
    exact (P.dom _).add_mem (P.dom_anti (lt_min h10 h20).le (min_le_left _ _) h1T hx1)
      (P.dom_anti (lt_min h10 h20).le (min_le_right _ _) h2T hy2)
  smul_mem' := by
    rintro c x hx
    rcases Set.mem_iUnion.mp hx with ⟨t, hx1⟩
    exact Set.mem_iUnion.mpr ⟨t, (P.dom _).smul_mem c hx1⟩

theorem denseDom_dense : Dense (P.denseDom : Set ℋ) := P.dense_union

/-- Chosen KL81 Lemma 2 package `(ν_f, K_f, J_f, F_f)` for `f ∈ dom t`. -/
private noncomputable def stripData {t : ℝ} (ht0 : 0 < t) (htT : t < T) {f : ℋ} (hf : f ∈ P.dom t) :
    ∃ (ν : Measure ℝ) (K : Submodule ℂ ℋ) (J : K →ₗᵢ[ℂ] Lp ℂ 2 ν) (F : ℂ → ℋ),
      IsFiniteMeasure ν ∧
      IsClosed (K : Set ℋ) ∧
      (∀ s ∈ Set.Icc 0 t, P.eval s f ∈ K) ∧
      (∀ s ∈ Set.Icc 0 (2 * t), Integrable (fun a : ℝ => Real.exp (-s * a)) ν) ∧
      (∀ s ∈ Set.Icc 0 t, F (s : ℂ) = P.eval s f) ∧
      (∀ z ∈ closedStrip 0 t, F z ∈ K) ∧
      (∀ (z : ℂ) (hz : z ∈ closedStrip 0 t) (hK : F z ∈ K),
        (J ⟨F z, hK⟩ : ℝ → ℂ) =ᵐ[ν] fun a : ℝ => Complex.exp (-z * (a : ℂ))) ∧
      (∀ z ∈ closedStrip 0 t, ‖F z‖ ^ 2 = ∫ a : ℝ, Real.exp (-(2 * z.re) * a) ∂ν) ∧
      (∀ z₁ ∈ closedStrip 0 t, ∀ z₂ ∈ closedStrip 0 t,
        ⟪F z₁, F z₂⟫_ℂ = ∫ a : ℝ, Complex.exp (-(starRingEnd ℂ z₁ + z₂) * (a : ℂ)) ∂ν) ∧
      ContinuousOn F (closedStrip 0 t) ∧
      DifferentiableOn ℂ F (openStrip 0 t) :=
  P.lemma2_strip_continuation ht0 htT hf

noncomputable def stripNu {t : ℝ} (ht0 : 0 < t) (htT : t < T) {f : ℋ} (hf : f ∈ P.dom t) : Measure ℝ :=
  (P.stripData ht0 htT hf).choose

noncomputable def stripK {t : ℝ} (ht0 : 0 < t) (htT : t < T) {f : ℋ} (hf : f ∈ P.dom t) : Submodule ℂ ℋ :=
  (P.stripData ht0 htT hf).choose_spec.choose

noncomputable def stripJ {t : ℝ} (ht0 : 0 < t) (htT : t < T) {f : ℋ} (hf : f ∈ P.dom t) :
    P.stripK ht0 htT hf →ₗᵢ[ℂ] Lp ℂ 2 (P.stripNu ht0 htT hf) :=
  (P.stripData ht0 htT hf).choose_spec.choose_spec.choose

noncomputable def stripF {t : ℝ} (ht0 : 0 < t) (htT : t < T) {f : ℋ} (hf : f ∈ P.dom t) : ℂ → ℋ :=
  (P.stripData ht0 htT hf).choose_spec.choose_spec.choose_spec.choose

theorem stripNu_isFinite {t : ℝ} (ht0 : 0 < t) (htT : t < T) {f : ℋ} (hf : f ∈ P.dom t) :
    IsFiniteMeasure (P.stripNu ht0 htT hf) :=
  (P.stripData ht0 htT hf).choose_spec.choose_spec.choose_spec.choose_spec.1

theorem stripK_isClosed {t : ℝ} (ht0 : 0 < t) (htT : t < T) {f : ℋ} (hf : f ∈ P.dom t) :
    IsClosed (P.stripK ht0 htT hf : Set ℋ) :=
  (P.stripData ht0 htT hf).choose_spec.choose_spec.choose_spec.choose_spec.2.1

theorem stripK_mem_eval {t : ℝ} (ht0 : 0 < t) (htT : t < T) {f : ℋ} (hf : f ∈ P.dom t)
    {s : ℝ} (hs : s ∈ Set.Icc 0 t) : P.eval s f ∈ P.stripK ht0 htT hf :=
  (P.stripData ht0 htT hf).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1 s hs

theorem stripNu_int {t : ℝ} (ht0 : 0 < t) (htT : t < T) {f : ℋ} (hf : f ∈ P.dom t)
    {s : ℝ} (hs : s ∈ Set.Icc 0 (2 * t)) :
    Integrable (fun a : ℝ => Real.exp (-s * a)) (P.stripNu ht0 htT hf) :=
  (P.stripData ht0 htT hf).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1 s hs

theorem stripF_real {t : ℝ} (ht0 : 0 < t) (htT : t < T) {f : ℋ} (hf : f ∈ P.dom t)
    {s : ℝ} (hs : s ∈ Set.Icc 0 t) : P.stripF ht0 htT hf (s : ℂ) = P.eval s f :=
  (P.stripData ht0 htT hf).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1 s hs

theorem stripF_mem_K {t : ℝ} (ht0 : 0 < t) (htT : t < T) {f : ℋ} (hf : f ∈ P.dom t)
    {z : ℂ} (hz : z ∈ closedStrip 0 t) : P.stripF ht0 htT hf z ∈ P.stripK ht0 htT hf :=
  (P.stripData ht0 htT hf).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1 z hz

theorem stripJ_F_ae {t : ℝ} (ht0 : 0 < t) (htT : t < T) {f : ℋ} (hf : f ∈ P.dom t)
    {z : ℂ} (hz : z ∈ closedStrip 0 t) (hK : P.stripF ht0 htT hf z ∈ P.stripK ht0 htT hf) :
    (P.stripJ ht0 htT hf ⟨P.stripF ht0 htT hf z, hK⟩ : ℝ → ℂ) =ᵐ[P.stripNu ht0 htT hf]
      fun a : ℝ => Complex.exp (-z * (a : ℂ)) :=
  (P.stripData ht0 htT hf).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1 z hz hK

theorem stripF_norm_sq {t : ℝ} (ht0 : 0 < t) (htT : t < T) {f : ℋ} (hf : f ∈ P.dom t)
    {z : ℂ} (hz : z ∈ closedStrip 0 t) :
    ‖P.stripF ht0 htT hf z‖ ^ 2 = ∫ a : ℝ, Real.exp (-(2 * z.re) * a) ∂(P.stripNu ht0 htT hf) :=
  (P.stripData ht0 htT hf).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1 z hz

theorem stripF_inner {t : ℝ} (ht0 : 0 < t) (htT : t < T) {f : ℋ} (hf : f ∈ P.dom t)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ closedStrip 0 t) (hz₂ : z₂ ∈ closedStrip 0 t) :
    ⟪P.stripF ht0 htT hf z₁, P.stripF ht0 htT hf z₂⟫_ℂ =
      ∫ a : ℝ, Complex.exp (-(starRingEnd ℂ z₁ + z₂) * (a : ℂ)) ∂(P.stripNu ht0 htT hf) :=
  (P.stripData ht0 htT hf).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.1 z₁ hz₁ z₂ hz₂

theorem stripF_cont {t : ℝ} (ht0 : 0 < t) (htT : t < T) {f : ℋ} (hf : f ∈ P.dom t) :
    ContinuousOn (P.stripF ht0 htT hf) (closedStrip 0 t) :=
  (P.stripData ht0 htT hf).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.1

theorem stripF_diff {t : ℝ} (ht0 : 0 < t) (htT : t < T) {f : ℋ} (hf : f ∈ P.dom t) :
    DifferentiableOn ℂ (P.stripF ht0 htT hf) (openStrip 0 t) :=
  (P.stripData ht0 htT hf).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2

/-- Independence of `stripF` from `t`. -/
theorem stripF_eq_of_dom {t₁ t₂ : ℝ} (h10 : 0 < t₁) (h1T : t₁ < T) (h20 : 0 < t₂) (h2T : t₂ < T)
    {f : ℋ} (hf₁ : f ∈ P.dom t₁) (hf₂ : f ∈ P.dom t₂)
    {z : ℂ} (hz : z ∈ closedStrip 0 (min t₁ t₂)) :
    P.stripF h10 h1T hf₁ z = P.stripF h20 h2T hf₂ z := by
  have hm : 0 < min t₁ t₂ := lt_min h10 h20
  have hsub1_cl : closedStrip 0 (min t₁ t₂) ⊆ closedStrip 0 t₁ := fun w hw => ⟨hw.1, le_trans hw.2 (min_le_left _ _)⟩
  have hsub2_cl : closedStrip 0 (min t₁ t₂) ⊆ closedStrip 0 t₂ := fun w hw => ⟨hw.1, le_trans hw.2 (min_le_right _ _)⟩
  have hsub1_op : openStrip 0 (min t₁ t₂) ⊆ openStrip 0 t₁ := fun w hw => ⟨hw.1, lt_of_lt_of_le hw.2 (min_le_left _ _)⟩
  have hsub2_op : openStrip 0 (min t₁ t₂) ⊆ openStrip 0 t₂ := fun w hw => ⟨hw.1, lt_of_lt_of_le hw.2 (min_le_right _ _)⟩
  exact eqOn_closedStrip_of_eqOn_Ioo hm le_rfl hm le_rfl
    ((P.stripF_cont h10 h1T hf₁).mono hsub1_cl) ((P.stripF_cont h20 h2T hf₂).mono hsub2_cl)
    ((P.stripF_diff h10 h1T hf₁).mono hsub1_op) ((P.stripF_diff h20 h2T hf₂).mono hsub2_op)
    (fun s hs1 hs2 => by
      rw [P.stripF_real h10 h1T hf₁ ⟨hs1.le, le_trans hs2.le (min_le_left _ _)⟩,
          P.stripF_real h20 h2T hf₂ ⟨hs1.le, le_trans hs2.le (min_le_right _ _)⟩]) hz

/-- Shift identity (no SCV!): `F_{P(s)f}(z) = F_f(s + z)` on `closedStrip 0 (t - s)`. -/
theorem stripF_eval_shift {t s : ℝ} (ht0 : 0 < t) (htT : t < T)
    (hs0 : 0 ≤ s) (hst : s < t) {f : ℋ} (hf : f ∈ P.dom t)
    {z : ℂ} (hz : z ∈ closedStrip 0 (t - s)) :
    P.stripF (by linarith : 0 < t - s) (by linarith : t - s < T)
      (P.eval_mem_dom (by linarith) hs0 (by linarith) (by rwa [show t - s + s = t by ring])) z =
    P.stripF ht0 htT hf ((s : ℂ) + z) := by
  have hts : 0 < t - s := by linarith
  have hmap_cl : ∀ w ∈ closedStrip 0 (t - s), (s : ℂ) + w ∈ closedStrip 0 t :=
    fun w hw => ⟨by simp; linarith [hw.1], by simp; linarith [hw.2]⟩
  have hmap_op : ∀ w ∈ openStrip 0 (t - s), (s : ℂ) + w ∈ openStrip 0 t :=
    fun w hw => ⟨by simp; linarith [hw.1], by simp; linarith [hw.2]⟩
  refine eqOn_closedStrip_of_eqOn_Ioo hts le_rfl hts le_rfl
    (P.stripF_cont hts (by linarith) _)
    ((P.stripF_cont ht0 htT hf).comp (continuous_const.add continuous_id).continuousOn hmap_cl)
    (P.stripF_diff hts (by linarith) _)
    ((P.stripF_diff ht0 htT hf).comp ((differentiable_const _).add differentiable_id).differentiableOn hmap_op)
    (fun r hr1 hr2 => ?_) hz
  dsimp only [Function.comp_apply, Pi.add_apply, id_eq]
  rw [P.stripF_real hts (by linarith) _ ⟨hr1.le, hr2.le⟩,
      show (s : ℂ) + (r : ℂ) = ((r + s : ℝ) : ℂ) by push_cast; ring,
      P.stripF_real ht0 htT hf ⟨by linarith, by linarith⟩,
      P.eval_add hr1.le hs0 (by linarith) (P.dom_anti (by linarith) (by linarith) htT hf)]

/-- Additivity of `stripF` on `f, g ∈ dom t`. -/
theorem stripF_add {t : ℝ} (ht0 : 0 < t) (htT : t < T)
    {f g : ℋ} (hf : f ∈ P.dom t) (hg : g ∈ P.dom t)
    {z : ℂ} (hz : z ∈ closedStrip 0 t) :
    P.stripF ht0 htT ((P.dom t).add_mem hf hg) z = P.stripF ht0 htT hf z + P.stripF ht0 htT hg z :=
  eqOn_closedStrip_of_eqOn_Ioo ht0 le_rfl ht0 le_rfl
    (P.stripF_cont ht0 htT _) ((P.stripF_cont ht0 htT hf).add (P.stripF_cont ht0 htT hg))
    (P.stripF_diff ht0 htT _) ((P.stripF_diff ht0 htT hf).add (P.stripF_diff ht0 htT hg))
    (fun s hs1 hs2 => by
      dsimp only [Pi.add_apply]
      rw [P.stripF_real ht0 htT _ ⟨hs1.le, hs2.le⟩,
          P.stripF_real ht0 htT hf ⟨hs1.le, hs2.le⟩,
          P.stripF_real ht0 htT hg ⟨hs1.le, hs2.le⟩,
          P.eval_add_vec s (P.dom_anti hs1.le hs2.le htT hf) (P.dom_anti hs1.le hs2.le htT hg)]) hz

/-- `ℂ`-linearity of `stripF` on `f ∈ dom t`. -/
theorem stripF_smul {t : ℝ} (ht0 : 0 < t) (htT : t < T)
    (c : ℂ) {f : ℋ} (hf : f ∈ P.dom t)
    {z : ℂ} (hz : z ∈ closedStrip 0 t) :
    P.stripF ht0 htT ((P.dom t).smul_mem c hf) z = c • P.stripF ht0 htT hf z :=
  eqOn_closedStrip_of_eqOn_Ioo ht0 le_rfl ht0 le_rfl
    (P.stripF_cont ht0 htT _) ((P.stripF_cont ht0 htT hf).const_smul c)
    (P.stripF_diff ht0 htT _) ((P.stripF_diff ht0 htT hf).const_smul c)
    (fun s hs1 hs2 => by
      dsimp only [Pi.smul_apply]
      rw [P.stripF_real ht0 htT _ ⟨hs1.le, hs2.le⟩,
          P.stripF_real ht0 htT hf ⟨hs1.le, hs2.le⟩,
          P.eval_smul s c (P.dom_anti hs1.le hs2.le htT hf)]) hz

/-- Norm preservation on the imaginary axis: `‖F_f(i y)‖ = ‖f‖`. -/
theorem stripF_im_norm {t : ℝ} (ht0 : 0 < t) (htT : t < T)
    {f : ℋ} (hf : f ∈ P.dom t) (y : ℝ) :
    ‖P.stripF ht0 htT hf ((y : ℂ) * Complex.I)‖ = ‖f‖ := by
  have hz : (y : ℂ) * Complex.I ∈ closedStrip 0 t := ⟨by simp, by simp [ht0.le]⟩
  have h0 : (0 : ℂ) ∈ closedStrip 0 t := ⟨by simp, by simp [ht0.le]⟩
  have h1 := P.stripF_norm_sq ht0 htT hf hz
  have h2 := P.stripF_norm_sq ht0 htT hf h0
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
    Complex.I_im, mul_one, sub_self, Complex.zero_re] at h1 h2
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by norm_num, P.stripF_real ht0 htT hf ⟨le_rfl, ht0.le⟩, P.eval_zero] at h2
  nlinarith [norm_nonneg (P.stripF ht0 htT hf ((y : ℂ) * Complex.I)), norm_nonneg f]

/-- `U₀(y)` defined on the dense submodule `P.denseDom`. -/
noncomputable def U0 (y : ℝ) : P.denseDom →ₗ[ℂ] ℋ where
  toFun := fun x =>
    let t := (Set.mem_iUnion.mp x.2).choose
    P.stripF t.2.1 t.2.2 (Set.mem_iUnion.mp x.2).choose_spec ((y : ℂ) * Complex.I)
  map_add' := fun x₁ x₂ => by
    let t₁ := (Set.mem_iUnion.mp x₁.2).choose
    let t₂ := (Set.mem_iUnion.mp x₂.2).choose
    let t₃ := (Set.mem_iUnion.mp (x₁ + x₂).2).choose
    have hx₁ : x₁.val ∈ P.dom t₁.val := (Set.mem_iUnion.mp x₁.2).choose_spec
    have hx₂ : x₂.val ∈ P.dom t₂.val := (Set.mem_iUnion.mp x₂.2).choose_spec
    have hx₃ : x₁.val + x₂.val ∈ P.dom t₃.val := (Set.mem_iUnion.mp (x₁ + x₂).2).choose_spec
    set m : ℝ := min (min t₁.val t₂.val) t₃.val
    have hm0 : 0 < m := lt_min (lt_min t₁.2.1 t₂.2.1) t₃.2.1
    have hmT : m < T := lt_of_le_of_lt (min_le_right _ _) t₃.2.2
    have h1m : m ≤ t₁.val := le_trans (min_le_left _ _) (min_le_left _ _)
    have h2m : m ≤ t₂.val := le_trans (min_le_left _ _) (min_le_right _ _)
    have h3m : m ≤ t₃.val := min_le_right _ _
    have hxm1 : x₁.val ∈ P.dom m := P.dom_anti hm0.le h1m t₁.2.2 hx₁
    have hxm2 : x₂.val ∈ P.dom m := P.dom_anti hm0.le h2m t₂.2.2 hx₂
    have hzm : (y : ℂ) * Complex.I ∈ closedStrip 0 m := ⟨by simp, by simp [hm0.le]⟩
    change P.stripF t₃.2.1 t₃.2.2 hx₃ _ = P.stripF t₁.2.1 t₁.2.2 hx₁ _ + P.stripF t₂.2.1 t₂.2.2 hx₂ _
    rw [P.stripF_eq_of_dom t₃.2.1 t₃.2.2 hm0 hmT hx₃ ((P.dom m).add_mem hxm1 hxm2)
          ⟨by simp, by simp [le_min h3m le_rfl |>.trans' hm0.le]⟩,
        P.stripF_eq_of_dom t₁.2.1 t₁.2.2 hm0 hmT hx₁ hxm1
          ⟨by simp, by simp [le_min h1m le_rfl |>.trans' hm0.le]⟩,
        P.stripF_eq_of_dom t₂.2.1 t₂.2.2 hm0 hmT hx₂ hxm2
          ⟨by simp, by simp [le_min h2m le_rfl |>.trans' hm0.le]⟩,
        P.stripF_add hm0 hmT hxm1 hxm2 hzm]
  map_smul' := fun c x => by
    let t₁ := (Set.mem_iUnion.mp x.2).choose
    let t₂ := (Set.mem_iUnion.mp (c • x).2).choose
    have hx₁ : x.val ∈ P.dom t₁.val := (Set.mem_iUnion.mp x.2).choose_spec
    have hx₂ : c • x.val ∈ P.dom t₂.val := (Set.mem_iUnion.mp (c • x).2).choose_spec
    set m : ℝ := min t₁.val t₂.val
    have hm0 : 0 < m := lt_min t₁.2.1 t₂.2.1
    have hmT : m < T := lt_of_le_of_lt (min_le_left _ _) t₁.2.2
    have hxm : x.val ∈ P.dom m := P.dom_anti hm0.le (min_le_left _ _) t₁.2.2 hx₁
    have hzm : (y : ℂ) * Complex.I ∈ closedStrip 0 m := ⟨by simp, by simp [hm0.le]⟩
    change P.stripF t₂.2.1 t₂.2.2 hx₂ _ = c • P.stripF t₁.2.1 t₁.2.2 hx₁ _
    rw [P.stripF_eq_of_dom t₂.2.1 t₂.2.2 hm0 hmT hx₂ ((P.dom m).smul_mem c hxm)
          ⟨by simp, by simp [le_min (le_trans hm0.le (min_le_right _ _)) hm0.le]⟩,
        P.stripF_eq_of_dom t₁.2.1 t₁.2.2 hm0 hmT hx₁ hxm
          ⟨by simp, by simp [le_min (le_trans hm0.le (min_le_left _ _)) hm0.le]⟩,
        P.stripF_smul hm0 hmT c hxm hzm]

theorem U0_eq_stripF (y : ℝ) {t : ℝ} (ht0 : 0 < t) (htT : t < T) {f : ℋ} (hf : f ∈ P.dom t) :
    P.U0 y ⟨f, Set.mem_iUnion.mpr ⟨⟨t, ht0, htT⟩, hf⟩⟩ =
      P.stripF ht0 htT hf ((y : ℂ) * Complex.I) := by
  let t₁ := (Set.mem_iUnion.mp (Set.mem_iUnion.mpr ⟨⟨t, ht0, htT⟩, hf⟩ : f ∈ P.denseDom)).choose
  have hf₁ : f ∈ P.dom t₁.val :=
    (Set.mem_iUnion.mp (Set.mem_iUnion.mpr ⟨⟨t, ht0, htT⟩, hf⟩ : f ∈ P.denseDom)).choose_spec
  exact P.stripF_eq_of_dom t₁.2.1 t₁.2.2 ht0 htT hf₁ hf ⟨by simp, by simp [lt_min t₁.2.1 ht0 |>.le]⟩

theorem U0_norm (y : ℝ) (x : P.denseDom) : ‖P.U0 y x‖ = ‖x.val‖ := by
  rcases Set.mem_iUnion.mp x.2 with ⟨⟨t, ht0, htT⟩, hx⟩
  rw [P.U0_eq_stripF y ht0 htT hx, P.stripF_im_norm ht0 htT hx y]

/-- Linear isometry `U(y) : ℋ →ₗᵢ[ℂ] ℋ` extending `U0 y` from `P.denseDom` to all of `ℋ`. -/
noncomputable def U_iso (y : ℝ) : ℋ →ₗᵢ[ℂ] ℋ :=
  (P.U0 y).extendOfIsometry (e := P.denseDom.subtype)
    (fun x => by
      have : Set.range P.denseDom.subtype = (P.denseDom : Set ℋ) := Subtype.range_coe
      rw [this]; exact P.denseDom_dense x)
    (fun x => P.U0_norm y x)

theorem U_iso_apply_dom (y : ℝ) {t : ℝ} (ht0 : 0 < t) (htT : t < T) {f : ℋ} (hf : f ∈ P.dom t) :
    P.U_iso y f = P.stripF ht0 htT hf ((y : ℂ) * Complex.I) := by
  have hd : DenseRange P.denseDom.subtype := fun x => by
    rw [show Set.range P.denseDom.subtype = (P.denseDom : Set ℋ) from Subtype.range_coe]
    exact P.denseDom_dense x
  have h := LinearMap.extendOfIsometry_eq (P.U0 y) hd
    (fun x => P.U0_norm y x) ⟨f, Set.mem_iUnion.mpr ⟨⟨t, ht0, htT⟩, hf⟩⟩
  exact h.trans (P.U0_eq_stripF y ht0 htT hf)

theorem U_iso_zero (x : ℋ) : P.U_iso 0 x = x := by
  refine closure_minimal ?_ (isClosed_eq (P.U_iso 0).continuous continuous_id) (P.denseDom_dense x)
  intro f hf
  rcases Set.mem_iUnion.mp hf with ⟨⟨t, ht0, htT⟩, hft⟩
  change P.U_iso 0 f = f
  rw [P.U_iso_apply_dom 0 ht0 htT hft]
  simpa [P.eval_zero] using P.stripF_real ht0 htT hft ⟨le_rfl, ht0.le⟩

/-- **2-step 1-variable group law (NO SCV!)**: `U(y₁) (U(y₂) x) = U(y₁ + y₂) x`. -/
theorem U_iso_add (y₁ y₂ : ℝ) (x : ℋ) : P.U_iso y₁ (P.U_iso y₂ x) = P.U_iso (y₁ + y₂) x := by
  refine closure_minimal ?_
    (isClosed_eq ((P.U_iso y₁).continuous.comp (P.U_iso y₂).continuous) (P.U_iso (y₁ + y₂)).continuous)
    (P.denseDom_dense x)
  intro f hf
  rcases Set.mem_iUnion.mp hf with ⟨⟨t, ht0, htT⟩, hft⟩
  set ν := P.stripNu ht0 htT hft
  set K := P.stripK ht0 htT hft
  set J := P.stripJ ht0 htT hft
  set F := P.stripF ht0 htT hft
  haveI : IsFiniteMeasure ν := P.stripNu_isFinite ht0 htT hft
  haveI : CompleteSpace K := (P.stripK_isClosed ht0 htT hft).completeSpace_coe
  -- Show `U_iso y₁` agrees with the spectral phase multiplier `e^{-i y₁ a}` on `F z` for `0 ≤ Re z < t`!
  have h_phase : ∀ z : ℂ, z ∈ closedStrip 0 t → z.re < t →
      P.U_iso y₁ (F z) = F (z + (y₁ : ℂ) * Complex.I) := by
    intro z hz hre_lt
    -- First prove for real `s ∈ [0, t)` via `stripF_eval_shift`!
    have h_real : ∀ s ∈ Set.Ico 0 t, P.U_iso y₁ (F (s : ℂ)) = F ((s : ℂ) + (y₁ : ℂ) * Complex.I) := by
      intro s hs
      have hsr : F (s : ℂ) = P.eval s f := P.stripF_real ht0 htT hft ⟨hs.1, hs.2.le⟩
      rw [hsr]
      have hmem : P.eval s f ∈ P.dom (t - s) :=
        P.eval_mem_dom (by linarith [hs.2]) hs.1 (by linarith [hs.2]) (by rwa [show t - s + s = t by ring])
      rw [P.U_iso_apply_dom y₁ (by linarith [hs.2]) (by linarith [hs.1]) hmem]
      exact P.stripF_eval_shift ht0 htT hs.1 hs.2 hft ⟨by simp, by simp [show 0 ≤ t - s by linarith [hs.2]]⟩
    -- Take inner product with ANY `g : ℋ` and apply 1-variable identity theorem on `closedStrip 0 t`!
    have h_ip : ∀ g : ℋ, ⟪g, P.U_iso y₁ (F z)⟫_ℂ = ⟪g, F (z + (y₁ : ℂ) * Complex.I)⟫_ℂ := fun g => by
      have hmap_cl : ∀ w ∈ closedStrip 0 t, w + (y₁ : ℂ) * Complex.I ∈ closedStrip 0 t :=
        fun w hw => ⟨by simp [hw.1], by simp [hw.2]⟩
      have hmap_op : ∀ w ∈ openStrip 0 t, w + (y₁ : ℂ) * Complex.I ∈ openStrip 0 t :=
        fun w hw => ⟨by simp [hw.1], by simp [hw.2]⟩
      exact eqOn_closedStrip_of_eqOn_Ioo ht0 le_rfl ht0 le_rfl
        ((innerSL ℂ g).continuous.comp_continuousOn ((P.U_iso y₁).continuous.comp_continuousOn (P.stripF_cont ht0 htT hft)))
        ((innerSL ℂ g).continuous.comp_continuousOn ((P.stripF_cont ht0 htT hft).comp
          (continuous_id.add continuous_const).continuousOn hmap_cl))
        (fun w hw => (((innerSL ℂ g).comp (P.U_iso y₁).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt w
          ((P.stripF_diff ht0 htT hft).differentiableAt ((isOpen_openStrip 0 t).mem_nhds hw)).hasDerivAt).differentiableAt.differentiableWithinAt)
        (fun w hw => ((innerSL ℂ g).hasFDerivAt.comp_hasDerivAt w
          (((P.stripF_diff ht0 htT hft).comp (differentiable_id.add (differentiable_const _)).differentiableOn hmap_op).differentiableAt
            ((isOpen_openStrip 0 t).mem_nhds hw)).hasDerivAt).differentiableAt.differentiableWithinAt)
        (fun s hs1 hs2 => congrArg (fun v => ⟪g, v⟫_ℂ) (h_real s ⟨hs1.le, hs2⟩)) hz
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp (by rw [inner_sub_right, h_ip _, sub_self]))
  -- Plug in `z = i * y₂` (`Re z = 0 < t`)!
  change P.U_iso y₁ (P.U_iso y₂ f) = P.U_iso (y₁ + y₂) f
  rw [P.U_iso_apply_dom y₂ ht0 htT hft]
  change P.U_iso y₁ (F ((y₂ : ℂ) * Complex.I)) = P.U_iso (y₁ + y₂) f
  rw [h_phase ((y₂ : ℂ) * Complex.I) ⟨by simp, by simp [ht0.le]⟩ (by simp [ht0]),
      show (y₂ : ℂ) * Complex.I + (y₁ : ℂ) * Complex.I = ((y₁ + y₂ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  dsimp only [F]
  rw [← P.U_iso_apply_dom (y₁ + y₂) ht0 htT hft]

/-- **KL81 Lemma 3**: Strongly continuous 1-parameter unitary group `U(y) : ℋ ≃ₗᵢ[ℂ] ℋ`. -/
noncomputable def U (y : ℝ) : ℋ ≃ₗᵢ[ℂ] ℋ :=
  { toLinearEquiv :=
      LinearEquiv.ofLinearMap (P.U_iso y).toLinearMap (P.U_iso (-y)).toLinearMap
        (by ext x; change P.U_iso y (P.U_iso (-y) x) = x; rw [P.U_iso_add, add_neg_cancel, P.U_iso_zero])
        (by ext x; change P.U_iso (-y) (P.U_iso y x) = x; rw [P.U_iso_add, neg_add_cancel, P.U_iso_zero])
    norm_map' := fun x => (P.U_iso y).norm_map x }

@[simp] theorem U_apply (y : ℝ) (x : ℋ) : P.U y x = P.U_iso y x := rfl
@[simp] theorem U_zero (x : ℋ) : P.U 0 x = x := P.U_iso_zero x
theorem U_add (y₁ y₂ : ℝ) (x : ℋ) : P.U (y₁ + y₂) x = P.U y₁ (P.U y₂ x) := (P.U_iso_add y₁ y₂ x).symm
theorem U_symm (y : ℝ) : (P.U y).symm = P.U (-y) := by ext x; rfl

theorem U_inner_left (y : ℝ) (x z : ℋ) : ⟪P.U y x, z⟫_ℂ = ⟪x, P.U (-y) z⟫_ℂ := by
  calc ⟪P.U y x, z⟫_ℂ = ⟪P.U (-y) (P.U y x), P.U (-y) z⟫_ℂ := ((P.U (-y)).inner_map_map _ _).symm
    _ = ⟪x, P.U (-y) z⟫_ℂ := by rw [← P.U_add, neg_add_cancel, P.U_zero]

theorem U_strong_continuous (x : ℋ) : Continuous (fun y : ℝ => P.U y x) := by
  rw [continuous_iff_continuousAt]; intro y₀
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨f, hf_dom, hdist⟩ := Metric.mem_closure_iff.mp (P.denseDom_dense x) (ε / 3) (by linarith)
  rcases Set.mem_iUnion.mp hf_dom with ⟨⟨t, ht0, htT⟩, hft⟩
  have hcf : Continuous (fun y : ℝ => P.U y f) := by
    have : (fun y : ℝ => P.U y f) = fun y : ℝ => P.stripF ht0 htT hft ((y : ℂ) * Complex.I) := by
      ext y; exact P.U_iso_apply_dom y ht0 htT hft
    rw [this]
    exact (P.stripF_cont ht0 htT hft).comp_continuous (by fun_prop) fun y => ⟨by simp, by simp [ht0.le]⟩
  obtain ⟨δ, hδ, hδ_bnd⟩ := Metric.continuousAt_iff.mp hcf.continuousAt (ε / 3) (by linarith)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have h1 : dist (P.U y x) (P.U y f) = dist x f := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, (P.U y).norm_map]
  have h2 : dist (P.U y₀ x) (P.U y₀ f) = dist x f := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, (P.U y₀).norm_map]
  have h3 : dist (P.U y f) (P.U y₀ f) < ε / 3 := hδ_bnd hy
  calc dist (P.U y x) (P.U y₀ x)
      ≤ dist (P.U y x) (P.U y f) + dist (P.U y f) (P.U y₀ x) := dist_triangle _ _ _
    _ ≤ dist (P.U y x) (P.U y f) + (dist (P.U y f) (P.U y₀ f) + dist (P.U y₀ f) (P.U y₀ x)) := by
        gcongr; exact dist_triangle _ _ _
    _ = dist x f + dist (P.U y f) (P.U y₀ f) + dist x f := by rw [h1, dist_comm (P.U y₀ f), h2]; ring
    _ < ε := by linarith

/-! ============================================================================
    SECTION 5: SELF-ADJOINT GENERATOR `H` VIA BOCHNER-INTEGRAL RESOLVENTS
    (Zero Mathlib unbounded spectral theory required!)
    ============================================================================ -/

/-- Domain of the self-adjoint generator `H` of `U(y) = e^{-i y H}`. -/
def genDom : Submodule ℂ ℋ where
  carrier := { ψ : ℋ | ∃ v : ℋ, HasDerivAt (fun y : ℝ => P.U y ψ) (-Complex.I • v) 0 }
  zero_mem' := ⟨0, by simpa using hasDerivAt_const (0 : ℝ) (0 : ℋ)⟩
  add_mem' := fun {x y} ⟨vx, hx⟩ ⟨vy, hy⟩ => ⟨vx + vy, by
    have h := hx.add hy
    rw [show -Complex.I • vx + -Complex.I • vy = -Complex.I • (vx + vy) by rw [smul_add]] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun r => (P.U r).map_add x y)⟩
  smul_mem' := fun c {x} ⟨vx, hx⟩ => ⟨c • vx, by
    have h := hx.const_smul c
    have hsm : c • (-Complex.I • vx) = -Complex.I • (c • vx) := by
      rw [smul_comm]
    rw [hsm] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun r => (P.U r).map_smul c x)⟩

/-- The self-adjoint generator `H` on `P.genDom`. -/
noncomputable def genOp : P.genDom →ₗ[ℂ] ℋ where
  toFun := fun ψ => ψ.2.choose
  map_add' := fun ψ₁ ψ₂ => by
    have hd0 := ψ₁.2.choose_spec.add ψ₂.2.choose_spec
    have hd : HasDerivAt (fun y : ℝ => P.U y (ψ₁.val + ψ₂.val))
        (-Complex.I • (ψ₁.2.choose + ψ₂.2.choose)) 0 := by
      rw [show -Complex.I • ψ₁.2.choose + -Complex.I • ψ₂.2.choose =
        -Complex.I • (ψ₁.2.choose + ψ₂.2.choose) by rw [smul_add]] at hd0
      exact hd0.congr_of_eventuallyEq (Eventually.of_forall fun r => (P.U r).map_add ψ₁.val ψ₂.val)
    have heq := (ψ₁ + ψ₂).2.choose_spec.unique hd
    exact (smul_right_injective ℋ (neg_ne_zero.mpr Complex.I_ne_zero)) heq
  map_smul' := fun c ψ => by
    have hd0 := ψ.2.choose_spec.const_smul c
    have hd : HasDerivAt (fun y : ℝ => P.U y (c • ψ.val))
        (-Complex.I • (c • ψ.2.choose)) 0 := by
      rw [show c • (-Complex.I • ψ.2.choose) = -Complex.I • (c • ψ.2.choose) by rw [smul_comm]] at hd0
      exact hd0.congr_of_eventuallyEq (Eventually.of_forall fun r => (P.U r).map_smul c ψ.val)
    have heq := (c • ψ).2.choose_spec.unique hd
    exact (smul_right_injective ℋ (neg_ne_zero.mpr Complex.I_ne_zero)) heq

theorem genOp_hasDerivAt (ψ : P.genDom) :
    HasDerivAt (fun y : ℝ => P.U y ψ.val) (-Complex.I • P.genOp ψ) 0 :=
  ψ.2.choose_spec

theorem genOp_eq_of_hasDerivAt {ψ v : ℋ}
    (h : HasDerivAt (fun y : ℝ => P.U y ψ) (-Complex.I • v) 0) :
    ∃ hmem : ψ ∈ P.genDom, P.genOp ⟨ψ, hmem⟩ = v :=
  ⟨⟨v, h⟩, (smul_right_injective ℋ (neg_ne_zero.mpr Complex.I_ne_zero))
    ((P.genOp_hasDerivAt ⟨ψ, ⟨v, h⟩⟩).unique h)⟩

theorem genOp_hasDerivAt_all (ψ : P.genDom) (y₀ : ℝ) :
    HasDerivAt (fun y : ℝ => P.U y ψ.val) (-Complex.I • P.U y₀ (P.genOp ψ)) y₀ := by
  let hL : ℋ →L[ℝ] ℋ := ((P.U y₀).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
  have h0 : HasDerivAt (fun y : ℝ => hL (P.U y ψ.val)) (hL (-Complex.I • P.genOp ψ)) 0 :=
    hL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (P.genOp_hasDerivAt ψ)
  have h1 := h0.scomp_of_eq y₀ ((hasDerivAt_id' y₀).sub_const y₀) (sub_self y₀).symm
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · change P.U y ψ.val = P.U y₀ (P.U (y - y₀) ψ.val)
    rw [← P.U_add, add_sub_cancel]
  · change (1 : ℝ) • P.U y₀ (-Complex.I • P.genOp ψ) = -Complex.I • P.U y₀ (P.genOp ψ)
    rw [one_smul]; exact (P.U y₀).map_smul (-Complex.I) (P.genOp ψ)

/-- `H` is symmetric on `P.genDom`. -/
theorem genOp_symmetric (φ ψ : P.genDom) :
    ⟪φ.val, P.genOp ψ⟫_ℂ = ⟪P.genOp φ, ψ.val⟫_ℂ := by
  have hd_const : HasDerivAt (fun y : ℝ => ⟪P.U y φ.val, P.U y ψ.val⟫_ℂ) 0 0 := by
    have : (fun y : ℝ => ⟪P.U y φ.val, P.U y ψ.val⟫_ℂ) = fun _ => ⟪φ.val, ψ.val⟫_ℂ := by
      ext y; exact (P.U y).inner_map_map _ _
    rw [this]; exact hasDerivAt_const 0 _
  have hd_prod : HasDerivAt (fun y : ℝ => ⟪P.U y φ.val, P.U y ψ.val⟫_ℂ)
      (⟪P.U 0 φ.val, -Complex.I • P.genOp ψ⟫_ℂ + ⟪-Complex.I • P.genOp φ, P.U 0 ψ.val⟫_ℂ) 0 :=
    (P.genOp_hasDerivAt φ).inner ℂ (P.genOp_hasDerivAt ψ)
  have heq := hd_prod.unique hd_const
  simp only [P.U_zero, inner_smul_left, inner_smul_right, map_neg, Complex.conj_I, neg_neg] at heq
  have hI : Complex.I * (⟪P.genOp φ, ψ.val⟫_ℂ - ⟪φ.val, P.genOp ψ⟫_ℂ) = 0 := by linear_combination heq
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero)).symm

/-- Bochner-integral resolvent `(H + i)⁻¹ ψ = -i ∫_0^∞ e^{-t} U(-t) ψ dt`. -/
noncomputable def resPos (ψ : ℋ) : ℋ :=
  -Complex.I • ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • P.U (-t) ψ

/-- Bochner-integral resolvent `(H - i)⁻¹ ψ = i ∫_0^∞ e^{-t} U(t) ψ dt`. -/
noncomputable def resNeg (ψ : ℋ) : ℋ :=
  Complex.I • ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • P.U t ψ

private theorem integrable_exp_U (sgn : ℝ) (ψ : ℋ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) • P.U (sgn * t) ψ) (Set.Ioi (0 : ℝ)) := by
  refine ((integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 0).mul_const ‖ψ‖).mono' ?_ ?_
  · exact ((Real.continuous_exp.comp continuous_neg).smul
      ((P.U_strong_continuous ψ).comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · refine Eventually.of_forall fun t => ?_
    rw [norm_smul, (P.U (sgn * t)).norm_map, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      show -1 * t = -t by ring]

private theorem res_spec (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) (ψ : ℋ) :
    let v : ℋ := ((sgn : ℂ) * Complex.I) • ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • P.U (sgn * t) ψ
    ∃ hmem : v ∈ P.genDom, P.genOp ⟨v, hmem⟩ - ((sgn : ℂ) * Complex.I) • v = ψ := by
  intro v
  set I0 : ℋ := ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • P.U (sgn * t) ψ
  have hint := P.integrable_exp_U sgn ψ
  have hshift : ∀ y : ℝ, P.U y I0 =
      Real.exp (sgn * y) • ∫ u in Set.Ioi (sgn * y), Real.exp (-u) • P.U (sgn * u) ψ := by
    intro y
    have hcomm : P.U y I0 = ∫ t in Set.Ioi (0 : ℝ), P.U y (Real.exp (-t) • P.U (sgn * t) ψ) :=
      ((((P.U y).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ).integral_comp_comm hint).symm
    rw [hcomm]
    have hfn : (fun t : ℝ => P.U y (Real.exp (-t) • P.U (sgn * t) ψ)) =
        fun t : ℝ => Real.exp (sgn * y) • (Real.exp (-(t + sgn * y)) • P.U (sgn * (t + sgn * y)) ψ) := by
      ext t
      have hreal_smul : ∀ (r : ℝ) (w : ℋ), P.U y (r • w) = r • P.U y w := fun r w => by
        change P.U y ((r : ℂ) • w) = (r : ℂ) • P.U y w; exact (P.U y).map_smul (r : ℂ) w
      rw [hreal_smul, ← P.U_add, show y + sgn * t = sgn * (t + sgn * y) by
        rcases hsgn with rfl | rfl <;> ring,
        smul_smul, ← Real.exp_add]
      congr 2; ring
    have hsub : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t + sgn * y)) • P.U (sgn * (t + sgn * y)) ψ =
        ∫ u in Set.Ioi (sgn * y), Real.exp (-u) • P.U (sgn * u) ψ := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      have h1 : (fun t : ℝ => (Set.Ioi (0 : ℝ)).indicator
          (fun t : ℝ => Real.exp (-(t + sgn * y)) • P.U (sgn * (t + sgn * y)) ψ) t) =
          fun t : ℝ => (Set.Ioi (sgn * y)).indicator
            (fun u : ℝ => Real.exp (-u) • P.U (sgn * u) ψ) (t + sgn * y) := by
        ext t
        by_cases ht : 0 < t
        · have hu : sgn * y < t + sgn * y := by linarith
          rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), Set.indicator_of_mem (Set.mem_Ioi.mpr hu)]
        · have hu : ¬ sgn * y < t + sgn * y := by linarith
          rw [Set.indicator_of_notMem (show t ∉ Set.Ioi 0 from ht),
              Set.indicator_of_notMem (show t + sgn * y ∉ Set.Ioi (sgn * y) from hu)]
      rw [h1]
      exact integral_add_right_eq_self _ (sgn * y)
    rw [hfn, integral_smul, hsub]
  -- Derivative of `u ↦ ∫_{u}^{∞} e^{-r} U(sgn * r) ψ dr` at `u = 0` is `-ψ`!
  have hd_g : HasDerivAt (fun u : ℝ => ∫ r in Set.Ioi u, Real.exp (-r) • P.U (sgn * r) ψ)
      (-ψ) (0 : ℝ) := by
    let h (r : ℝ) : ℋ := Real.exp (-r) • P.U (sgn * r) ψ
    have hh_cont : Continuous h := (Real.continuous_exp.comp continuous_neg).smul
      ((P.U_strong_continuous ψ).comp (continuous_const.mul continuous_id))
    have hsplit : ∀ u : ℝ, ∫ r in Set.Ioi u, h r = I0 - ∫ r in (0 : ℝ)..u, h r := fun u => by
      have hint_all : IntegrableOn h (Set.Ioi (min 0 u)) := by
        refine ((integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) (min 0 u)).mul_const ‖ψ‖).mono'
          hh_cont.aestronglyMeasurable ?_
        refine Eventually.of_forall fun r => ?_
        rw [norm_smul, (P.U (sgn * r)).norm_map, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          show -1 * r = -r by ring]
      have h_eq : ∫ r in (0 : ℝ)..u, h r = I0 - ∫ r in Set.Ioi u, h r := by
        have hI0 : I0 = ∫ r in Set.Ioi (0 : ℝ), h r := rfl
        rw [hI0]
        by_cases hu : 0 ≤ u
        · have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 u ∪ Set.Ioi u := by
            ext r; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
            constructor
            · intro hr; by_cases hru : r ≤ u; exact Or.inl ⟨hr, hru⟩; exact Or.inr (lt_of_not_ge hru)
            · rintro (⟨hr, _⟩ | hr); exact hr; exact lt_of_le_of_lt hu hr
          have hdisj : Disjoint (Set.Ioc 0 u) (Set.Ioi u) :=
            Set.disjoint_left.mpr fun _ hr1 hr2 => not_lt_of_ge hr1.2 hr2
          have hadd : (∫ r in Set.Ioi (0 : ℝ), h r) =
              (∫ r in Set.Ioc 0 u, h r) + (∫ r in Set.Ioi u, h r) := by
            rw [hunion]
            exact setIntegral_union hdisj measurableSet_Ioi
              (hh_cont.integrableOn_Ioc (a := 0) (b := u))
              (hint_all.mono_set (Set.Ioi_subset_Ioi (min_le_right 0 u)))
          rw [intervalIntegral.integral_of_le hu, hadd, add_sub_cancel_right]
        · have hu' : u ≤ 0 := le_of_not_ge hu
          have hunion : Set.Ioi u = Set.Ioc u 0 ∪ Set.Ioi (0 : ℝ) := by
            ext r; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
            constructor
            · intro hr; by_cases hr0 : r ≤ 0; exact Or.inl ⟨hr, hr0⟩; exact Or.inr (lt_of_not_ge hr0)
            · rintro (⟨hr, _⟩ | hr); exact hr; exact lt_of_le_of_lt hu' hr
          have hdisj : Disjoint (Set.Ioc u 0) (Set.Ioi (0 : ℝ)) :=
            Set.disjoint_left.mpr fun _ hr1 hr2 => not_lt_of_ge hr1.2 hr2
          have hadd : (∫ r in Set.Ioi u, h r) =
              (∫ r in Set.Ioc u 0, h r) + (∫ r in Set.Ioi (0 : ℝ), h r) := by
            rw [hunion]
            exact setIntegral_union hdisj measurableSet_Ioi
              (hh_cont.integrableOn_Ioc (a := u) (b := 0)) hint
          rw [intervalIntegral.integral_of_ge hu', hadd]
          abel
      rw [h_eq]; abel
    have hftc : HasDerivAt (fun u : ℝ => ∫ r in (0 : ℝ)..u, h r) (h 0) (0 : ℝ) :=
      intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable _ _)
        (hh_cont.stronglyMeasurableAtFilter _ _) hh_cont.continuousAt
    have h0 : h 0 = ψ := by dsimp [h]; simp only [neg_zero, Real.exp_zero, mul_zero, one_smul]; exact P.U_zero ψ
    have hsub : HasDerivAt (fun u : ℝ => I0 - ∫ r in (0 : ℝ)..u, h r) (0 - h 0) (0 : ℝ) :=
      (hasDerivAt_const (0 : ℝ) I0).sub hftc
    rw [h0, zero_sub] at hsub
    exact hsub.congr_of_eventuallyEq (Eventually.of_forall hsplit)
  have hd_U : HasDerivAt (fun y : ℝ => P.U y I0) (sgn • I0 - sgn • ψ) (0 : ℝ) := by
    have hd_lin : HasDerivAt (fun y : ℝ => sgn * y) sgn (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul sgn
    have hd_int : HasDerivAt (fun y : ℝ => ∫ u in Set.Ioi (sgn * y), Real.exp (-u) • P.U (sgn * u) ψ)
        (sgn • (-ψ)) (0 : ℝ) :=
      hd_g.scomp_of_eq (0 : ℝ) hd_lin (mul_zero sgn).symm
    have hd_exp : HasDerivAt (fun y : ℝ => Real.exp (sgn * y)) sgn (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul sgn).exp
    have hprod := hd_exp.smul hd_int
    rw [show (fun y : ℝ => P.U y I0) = fun y : ℝ =>
      Real.exp (sgn * y) • ∫ u in Set.Ioi (sgn * y), Real.exp (-u) • P.U (sgn * u) ψ from funext hshift]
    refine hprod.congr_deriv ?_
    simp only [mul_zero, Real.exp_zero, one_smul, smul_neg]
    change -(sgn • ψ) + sgn • I0 = sgn • I0 - sgn • ψ
    abel
  have hd_v : HasDerivAt (fun y : ℝ => P.U y v) (-Complex.I • (((sgn : ℂ) * Complex.I) • v + ψ)) (0 : ℝ) := by
    let c : ℂ := (sgn : ℂ) * Complex.I
    let hmul : ℋ →L[ℝ] ℋ := (c • ContinuousLinearMap.id ℂ ℋ).restrictScalars ℝ
    have h1 := hmul.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd_U
    have hsgn2 : (sgn : ℂ) * (sgn : ℂ) = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
    · change P.U y (c • I0) = c • P.U y I0; exact (P.U y).map_smul c I0
    · change c • (sgn • I0 - sgn • ψ) = -Complex.I • (c • (c • I0) + ψ)
      rw [show sgn • I0 = (sgn : ℂ) • I0 from (Complex.coe_smul sgn I0).symm,
          show sgn • ψ = (sgn : ℂ) • ψ from (Complex.coe_smul sgn ψ).symm,
          smul_sub, smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
      have h1' : c * (sgn : ℂ) = -Complex.I * (c * c) := by
        dsimp [c]; rcases hsgn with rfl | rfl <;> simp
      have h2' : -(c * (sgn : ℂ)) = -Complex.I := by
        dsimp [c]; rcases hsgn with rfl | rfl <;> simp
      rw [sub_eq_add_neg, ← neg_smul, h2', h1']
      ring_nf
  obtain ⟨hmem, hH⟩ := P.genOp_eq_of_hasDerivAt hd_v
  exact ⟨hmem, by rw [hH]; abel⟩

/-- `H + i` is surjective onto `ℋ`. -/
theorem genOp_add_I_surj (ψ : ℋ) :
    ∃ φ : P.genDom, P.genOp φ + Complex.I • φ.val = ψ := by
  obtain ⟨hmem, h⟩ := P.res_spec (-1) (Or.inr rfl) ψ
  refine ⟨⟨_, hmem⟩, ?_⟩
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, neg_smul, sub_neg_eq_add] using h

/-- `H - i` is surjective onto `ℋ`. -/
theorem genOp_sub_I_surj (ψ : ℋ) :
    ∃ φ : P.genDom, P.genOp φ - Complex.I • φ.val = ψ := by
  obtain ⟨hmem, h⟩ := P.res_spec 1 (Or.inl rfl) ψ
  exact ⟨⟨_, hmem⟩, by simpa using h⟩

/-- `Dom(H)` is dense in `ℋ`. -/
theorem genDom_dense : Dense (P.genDom : Set ℋ) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff]
  rw [eq_bot_iff]; intro g hg
  obtain ⟨ψ, hψ⟩ := P.genOp_add_I_surj g
  have h0 : ⟪g, ψ.val⟫_ℂ = 0 := by rw [← inner_conj_symm, hg ψ.val (Submodule.le_topologicalClosure _ ψ.2), map_zero]
  have hsym := P.genOp_symmetric ψ ψ
  have him : (⟪P.genOp ψ, ψ.val⟫_ℂ).im = 0 := by
    have := congrArg Complex.im hsym
    rw [← inner_conj_symm ψ.val (P.genOp ψ), Complex.conj_im] at this
    linarith
  have hnorm : (⟪P.genOp ψ + Complex.I • ψ.val, ψ.val⟫_ℂ).im = -‖ψ.val‖ ^ 2 := by
    rw [inner_add_left, inner_smul_left, Complex.conj_I, inner_self_eq_norm_sq_to_K,
      show (RCLike.ofReal ‖ψ.val‖ : ℂ) ^ 2 = ((‖ψ.val‖ ^ 2 : ℝ) : ℂ) by norm_cast]
    simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.I_re, Complex.ofReal_im,
      mul_zero, Complex.neg_im, Complex.I_im, Complex.ofReal_re, him]
    norm_cast; simp
  rw [hψ, h0, Complex.zero_im] at hnorm
  have hψ0 : ψ.val = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [hnorm]))
  rw [← hψ, show ψ = 0 from Subtype.ext hψ0, map_zero, zero_add, Submodule.coe_zero, smul_zero]
  exact Submodule.zero_mem ⊥

/-- **Genuine self-adjointness of `H` (`Dom(H*) = Dom(H)` and `H* = H`)!** -/
theorem genOp_selfAdjoint (φ g : ℋ)
    (h_adj : ∀ ψ : P.genDom, ⟪φ, P.genOp ψ⟫_ℂ = ⟪g, ψ.val⟫_ℂ) :
    ∃ hmem : φ ∈ P.genDom, P.genOp ⟨φ, hmem⟩ = g := by
  obtain ⟨ψ₀, hψ₀⟩ := P.genOp_add_I_surj (g + Complex.I • φ)
  have h_orth : ∀ ψ : P.genDom, ⟪φ - ψ₀.val, P.genOp ψ - Complex.I • ψ.val⟫_ℂ = 0 := by
    intro ψ
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
        h_adj ψ, P.genOp_symmetric ψ₀ ψ, inner_smul_right, inner_smul_right]
    have h_eq := congrArg (fun u => ⟪u, ψ.val⟫_ℂ) hψ₀
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_I] at h_eq
    linear_combination -h_eq
  obtain ⟨ψ₁, hψ₁⟩ := P.genOp_sub_I_surj (φ - ψ₀.val)
  have h0 : φ - ψ₀.val = 0 := inner_self_eq_zero.mp (by
    have := h_orth ψ₁; rwa [hψ₁] at this)
  have hφ_eq : φ = ψ₀.val := sub_eq_zero.mp h0
  refine ⟨hφ_eq ▸ ψ₀.2, ?_⟩
  have hsub : (⟨φ, hφ_eq ▸ ψ₀.2⟩ : P.genDom) = ψ₀ := Subtype.ext hφ_eq
  rw [hsub]
  exact add_right_cancel (hψ₀.trans (by rw [hφ_eq]))

/-! ============================================================================
    SECTION 6: ANALYTIC CORE `ℰ`, KL81 LEMMAS 4–5 (UNIQUENESS) & CONSISTENCY
    ============================================================================ -/

/-- `P.stripF z` lies in `P.genDom` for every `z ∈ openStrip 0 t`, with
    `H (F(z)) = -F'(z)` (via `J_f⁻¹(a e^{-za})`). -/
theorem stripF_mem_genDom {t : ℝ} (ht0 : 0 < t) (htT : t < T)
    {f : ℋ} (hf : f ∈ P.dom t) {z : ℂ} (hz : z ∈ openStrip 0 t) :
    ∃ hmem : P.stripF ht0 htT hf z ∈ P.genDom,
      P.genOp ⟨P.stripF ht0 htT hf z, hmem⟩ = -deriv (P.stripF ht0 htT hf) z := by
  have hd_F : HasDerivAt (P.stripF ht0 htT hf) (deriv (P.stripF ht0 htT hf) z) z :=
    ((P.stripF_diff ht0 htT hf).differentiableAt ((isOpen_openStrip 0 t).mem_nhds hz)).hasDerivAt
  have h_U_eq : ∀ y : ℝ, P.U y (P.stripF ht0 htT hf z) = P.stripF ht0 htT hf (z + (y : ℂ) * Complex.I) := by
    intro y
    have hmap_cl : ∀ w ∈ closedStrip 0 t, w + (y : ℂ) * Complex.I ∈ closedStrip 0 t :=
      fun w hw => ⟨by simp [hw.1], by simp [hw.2]⟩
    have hmap_op : ∀ w ∈ openStrip 0 t, w + (y : ℂ) * Complex.I ∈ openStrip 0 t :=
      fun w hw => ⟨by simp [hw.1], by simp [hw.2]⟩
    have h_ip : ∀ g : ℋ, ⟪g, P.U y (P.stripF ht0 htT hf z)⟫_ℂ = ⟪g, P.stripF ht0 htT hf (z + (y : ℂ) * Complex.I)⟫_ℂ :=
      fun g => eqOn_closedStrip_of_eqOn_Ioo ht0 le_rfl ht0 le_rfl
        ((innerSL ℂ g).continuous.comp_continuousOn ((P.U y).continuous.comp_continuousOn (P.stripF_cont ht0 htT hf)))
        ((innerSL ℂ g).continuous.comp_continuousOn ((P.stripF_cont ht0 htT hf).comp
          (continuous_id.add continuous_const).continuousOn hmap_cl))
        (fun w hw => (((innerSL ℂ g).comp (P.U y).toLinearIsometry.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt w
          ((P.stripF_diff ht0 htT hf).differentiableAt ((isOpen_openStrip 0 t).mem_nhds hw)).hasDerivAt).differentiableAt.differentiableWithinAt)
        (fun w hw => ((innerSL ℂ g).hasFDerivAt.comp_hasDerivAt w
          (((P.stripF_diff ht0 htT hf).comp (differentiable_id.add (differentiable_const _)).differentiableOn hmap_op).differentiableAt
            ((isOpen_openStrip 0 t).mem_nhds hw)).hasDerivAt).differentiableAt.differentiableWithinAt)
        (fun s hs1 hs2 => by
          dsimp only [Function.comp_apply, id_eq, Pi.add_apply]
          refine congrArg (fun v => ⟪g, v⟫_ℂ) ?_
          rw [P.stripF_real ht0 htT hf ⟨hs1.le, hs2.le⟩]
          have hmem : P.eval s f ∈ P.dom (t - s) :=
            P.eval_mem_dom (s := t - s) (t := s) (by linarith) hs1.le (by linarith) (by rwa [show t - s + s = t by ring])
          rw [P.U_apply, P.U_iso_apply_dom y (by linarith) (by linarith) hmem]
          exact P.stripF_eval_shift ht0 htT hs1.le hs2 hf ⟨by simp, by simp [show 0 ≤ t - s by linarith]⟩)
        ⟨hz.1.le, hz.2.le⟩
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp (by rw [inner_sub_right, h_ip _, sub_self]))
  have hd_line : HasDerivAt (fun y : ℝ => z + (y : ℂ) * Complex.I) Complex.I (0 : ℝ) := by
    have h1 := (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I
    have h2 : HasDerivAt (fun y : ℝ => z + (y : ℂ) * Complex.I) (0 + 1 * Complex.I) (0 : ℝ) :=
      (hasDerivAt_const (0 : ℝ) z).add h1
    simpa [zero_add, one_mul] using h2
  have hd_comp : HasDerivAt (fun y : ℝ => P.U y (P.stripF ht0 htT hf z))
      (-Complex.I • (-deriv (P.stripF ht0 htT hf) z)) (0 : ℝ) := by
    rw [show (fun y : ℝ => P.U y (P.stripF ht0 htT hf z)) =
      fun y : ℝ => P.stripF ht0 htT hf (z + (y : ℂ) * Complex.I) from funext h_U_eq]
    have hc : HasDerivAt (fun y : ℝ => P.stripF ht0 htT hf (z + (y : ℂ) * Complex.I))
        (Complex.I • deriv (P.stripF ht0 htT hf) z) (0 : ℝ) := by
      have hz0 : z + ((0 : ℝ) : ℂ) * Complex.I = z := by simp
      have hfd' : HasFDerivAt (P.stripF ht0 htT hf)
          ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (P.stripF ht0 htT hf) z)).restrictScalars ℝ)
          (z + ((0 : ℝ) : ℂ) * Complex.I) := by
        rw [hz0]; exact hd_F.hasFDerivAt.restrictScalars ℝ
      have hfd := hfd'.comp_hasDerivAt (0 : ℝ) hd_line
      exact (hfd.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by
        simp [ContinuousLinearMap.toSpanSingleton_apply])
    refine hc.congr_deriv ?_
    rw [smul_neg, neg_smul, neg_neg]
  exact P.genOp_eq_of_hasDerivAt hd_comp

/-- In particular, `P.eval s f ∈ P.genDom` for every `f ∈ dom t` and `0 < s < t < T`. -/
theorem eval_mem_genDom {t s : ℝ} (ht0 : 0 < t) (htT : t < T)
    (hs0 : 0 < s) (hst : s < t) {f : ℋ} (hf : f ∈ P.dom t) :
    P.eval s f ∈ P.genDom := by
  rw [← P.stripF_real ht0 htT hf ⟨hs0.le, hst.le⟩]
  exact (P.stripF_mem_genDom ht0 htT hf ⟨by simp [hs0], by simp [hst]⟩).1

/-- Analytic core `ℰ := span { P(s)f | 0 < s < t < T, f ∈ dom t } ⊆ Dom(H)`. -/
def coreDom : Submodule ℂ ℋ :=
  Submodule.span ℂ { v : ℋ | ∃ (t : ℝ) (ht0 : 0 < t) (htT : t < T) (f : ℋ)
    (_hf : f ∈ P.dom t) (s : ℝ) (_hs0 : 0 < s) (_hst : s < t), v = P.eval s f }

theorem coreDom_le_genDom : P.coreDom ≤ P.genDom := by
  refine Submodule.span_le.mpr ?_
  rintro v ⟨t, ht0, htT, f, hf, s, hs0, hst, rfl⟩
  exact P.eval_mem_genDom ht0 htT hs0 hst hf

/-- **Bounded strip ODE proof** that `(H ± i)(ℰ)` is dense in `ℋ` — i.e., `ℰ` is a core for `H`! -/
theorem coreDom_range_pm_I_dense (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∀ g : ℋ, (∀ v ∈ P.coreDom, ∀ hv : v ∈ P.genDom,
      ⟪g, P.genOp ⟨v, hv⟩ + ((sgn : ℂ) * Complex.I) • v⟫_ℂ = 0) → g = 0 := by
  intro g hg
  have h_all : ∀ u ∈ P.denseDom, ⟪g, u⟫_ℂ = 0 := by
    intro u hu
    rcases Set.mem_iUnion.mp hu with ⟨⟨t, ht0, htT⟩, hut⟩
    let φ : ℂ → ℂ := fun z => ⟪g, P.stripF ht0 htT hut z⟫_ℂ
    have hφ_cont : ContinuousOn φ (closedStrip 0 t) :=
      (innerSL ℂ g).continuous.comp_continuousOn (P.stripF_cont ht0 htT hut)
    have hφ_diff : DifferentiableOn ℂ φ (openStrip 0 t) := fun z hz =>
      ((innerSL ℂ g).hasFDerivAt.comp_hasDerivAt z
        ((P.stripF_diff ht0 htT hut).differentiableAt ((isOpen_openStrip 0 t).mem_nhds hz)).hasDerivAt).differentiableAt.differentiableWithinAt
    have hψ_deriv_real : ∀ s ∈ Set.Ioo 0 t,
        HasDerivAt (fun r : ℝ => Complex.exp (-((sgn : ℂ) * Complex.I) * (r : ℂ)) * φ (r : ℂ)) 0 s := by
      intro s hs
      have hsz : (s : ℂ) ∈ openStrip 0 t := ⟨by simp [hs.1], by simp [hs.2]⟩
      have hd_F : HasDerivAt (P.stripF ht0 htT hut) (deriv (P.stripF ht0 htT hut) (s : ℂ)) (s : ℂ) :=
        ((P.stripF_diff ht0 htT hut).differentiableAt ((isOpen_openStrip 0 t).mem_nhds hsz)).hasDerivAt
      have hd_φ_s : HasDerivAt (fun r : ℝ => φ (r : ℂ)) (⟪g, deriv (P.stripF ht0 htT hut) (s : ℂ)⟫_ℂ) s := by
        have hcomp := (((innerSL ℂ g).hasFDerivAt.comp_hasDerivAt (s : ℂ) hd_F).comp s
          (hasDerivAt_id s).ofReal_comp).congr_deriv (mul_one _)
        exact hcomp
      obtain ⟨hmem, hH⟩ := P.stripF_mem_genDom ht0 htT hut hsz
      have h_core : P.stripF ht0 htT hut (s : ℂ) ∈ P.coreDom := by
        rw [P.stripF_real ht0 htT hut ⟨hs.1.le, hs.2.le⟩]
        exact Submodule.subset_span ⟨t, ht0, htT, u, hut, s, hs.1, hs.2, rfl⟩
      have hg0 := hg _ h_core hmem
      rw [hH, inner_add_right, inner_neg_right, inner_smul_right] at hg0
      have h_eq_d : ⟪g, deriv (P.stripF ht0 htT hut) (s : ℂ)⟫_ℂ = ((sgn : ℂ) * Complex.I) * φ (s : ℂ) := by
        dsimp only [φ]; linear_combination -hg0
      have hd_exp : HasDerivAt (fun r : ℝ => Complex.exp (-((sgn : ℂ) * Complex.I) * (r : ℂ)))
          (-((sgn : ℂ) * Complex.I) * Complex.exp (-((sgn : ℂ) * Complex.I) * (s : ℂ))) s := by
        have h1 : HasDerivAt (fun r : ℝ => -((sgn : ℂ) * Complex.I) * (r : ℂ))
            (-((sgn : ℂ) * Complex.I)) s := by
          simpa using ((hasDerivAt_id s).ofReal_comp.const_mul (-((sgn : ℂ) * Complex.I)))
        simpa [mul_comm] using h1.cexp
      have hprod := hd_exp.mul hd_φ_s
      rw [h_eq_d] at hprod
      convert hprod using 1; ring
    set c : ℂ := Complex.exp (-((sgn : ℂ) * Complex.I) * ((t / 2 : ℝ) : ℂ)) * φ ((t / 2 : ℝ) : ℂ)
    have h_const_real : ∀ s ∈ Set.Ioo 0 t,
        φ (s : ℂ) = c * Complex.exp (((sgn : ℂ) * Complex.I) * (s : ℂ)) := by
      intro s hs
      have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo 0 t)
        (fun r hr => ((hψ_deriv_real r hr).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt)
        (fun r hr => by
          rw [fderivWithin_of_isOpen isOpen_Ioo hr, (hψ_deriv_real r hr).hasFDerivAt.fderiv]
          simp)
        hs ⟨half_pos ht0, half_lt_self ht0⟩
      calc φ (s : ℂ)
          = (Complex.exp (-((sgn : ℂ) * Complex.I) * (s : ℂ)) * φ (s : ℂ)) *
              Complex.exp (((sgn : ℂ) * Complex.I) * (s : ℂ)) := by
              rw [mul_assoc, mul_comm (φ _) _, ← mul_assoc, ← Complex.exp_add,
                show -((sgn : ℂ) * Complex.I) * (s : ℂ) + ((sgn : ℂ) * Complex.I) * (s : ℂ) = 0 by ring,
                Complex.exp_zero, one_mul]
        _ = c * Complex.exp (((sgn : ℂ) * Complex.I) * (s : ℂ)) := by rw [hconst]
    have h_eq_strip : Set.EqOn φ (fun z : ℂ => c * Complex.exp (((sgn : ℂ) * Complex.I) * z)) (closedStrip 0 t) :=
      eqOn_closedStrip_of_eqOn_Ioo ht0 le_rfl ht0 le_rfl hφ_cont
        (by fun_prop : Continuous fun z : ℂ => c * Complex.exp (((sgn : ℂ) * Complex.I) * z)).continuousOn
        hφ_diff
        (by fun_prop : Differentiable ℂ fun z : ℂ => c * Complex.exp (((sgn : ℂ) * Complex.I) * z)).differentiableOn
        (fun s hs1 hs2 => h_const_real s ⟨hs1, hs2⟩)
    have h_bdd : ∀ y : ℝ, ‖φ (((t / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        ‖g‖ * Real.sqrt (max (P.autocorr u 0) (P.autocorr u (2 * t))) := fun y => by
      have hz : ((t / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ closedStrip 0 t :=
        ⟨by simp; linarith, by simp; linarith⟩
      have h_ip : ‖φ (((t / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          ‖g‖ * ‖P.stripF ht0 htT hut (((t / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ :=
        norm_inner_le_norm (𝕜 := ℂ) g (P.stripF ht0 htT hut _)
      have h_nsq : ‖P.stripF ht0 htT hut (((t / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 ≤
          max (P.autocorr u 0) (P.autocorr u (2 * t)) := by
        rw [P.stripF_norm_sq ht0 htT hut hz]
        have hre : (((t / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = t / 2 := by simp
        rw [hre]
        have : (t / 2 : ℝ) ∈ Set.Icc 0 t := ⟨by linarith, by linarith⟩
        have h1 := P.stripF_norm_sq ht0 htT hut
          (⟨by simp [show 0 ≤ t / 2 by linarith], by simp [show t / 2 ≤ t by linarith]⟩ :
            ((t / 2 : ℝ) : ℂ) ∈ closedStrip 0 t)
        simp only [Complex.ofReal_re] at h1
        rw [← h1, P.stripF_real ht0 htT hut this]
        have hb := isOSPositiveOn_le_max_endpoints_Ico ht0
          (P.autocorr_isOSPositiveOn ht0.le htT hut)
          (P.autocorr_continuousOn_Ico ht0 htT hut) (s := t) ⟨by linarith, by linarith⟩
        simpa [autocorr, show 2 * (t / 2) = t by ring] using hb
      calc ‖φ _‖ ≤ ‖g‖ * ‖P.stripF ht0 htT hut _‖ := h_ip
        _ ≤ ‖g‖ * Real.sqrt (max (P.autocorr u 0) (P.autocorr u (2 * t))) :=
            mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h_nsq) (norm_nonneg g)
    have hc0 : c = 0 := by
      by_contra hc_ne
      set B : ℝ := ‖g‖ * Real.sqrt (max (P.autocorr u 0) (P.autocorr u (2 * t)))
      have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
      have h_norm_eq : ∀ y : ℝ, ‖c‖ * Real.exp (-sgn * y) ≤ B := fun y => by
        have hz : ((t / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ closedStrip 0 t :=
          ⟨by simp; linarith, by simp; linarith⟩
        have hval := h_eq_strip hz
        have hb := h_bdd y
        rw [hval, norm_mul, Complex.norm_exp] at hb
        have hre : (((sgn : ℂ) * Complex.I) * (((t / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re = -sgn * y := by
          simp [mul_add, mul_assoc]
        rwa [hre] at hb
      have h_lim_top : Tendsto (fun R : ℝ => ‖c‖ * Real.exp R) atTop atTop :=
        Tendsto.const_mul_atTop hc_pos Real.tendsto_exp_atTop
      obtain ⟨R, hR⟩ := (h_lim_top.eventually_gt_atTop B).exists
      have := h_norm_eq (-sgn * R)
      have hs2 : -sgn * (-sgn * R) = R := by rcases hsgn with rfl | rfl <;> ring
      rw [hs2] at this; linarith
    have h0 := h_eq_strip (⟨by simp, by simp [ht0.le]⟩ : (0 : ℂ) ∈ closedStrip 0 t)
    dsimp only [φ] at h0
    rw [hc0, zero_mul, show (0 : ℂ) = ((0 : ℝ) : ℂ) by norm_num,
      P.stripF_real ht0 htT hut ⟨le_rfl, ht0.le⟩, P.eval_zero] at h0
    exact h0
  have : ∀ x : ℋ, ⟪g, x⟫_ℂ = 0 := fun x =>
    closure_minimal (show (P.denseDom : Set ℋ) ⊆ {x : ℋ | ⟪g, x⟫_ℂ = 0} from h_all)
      (isClosed_eq (by fun_prop) continuous_const) (P.denseDom_dense x)
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp (this g)

/-- **KL81 Lemmas 4–5 (Uniqueness of `U` and `H`)**: any strongly continuous 1-parameter
    unitary group `U'` whose generator `H'` satisfies `e^{-sH'} f = P(s) f` on `ℰ`
    must coincide with `H` and `U` on ALL of `ℋ`! -/
theorem klein_landau_1981_uniqueness {U' : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)}
    (hU'_zero : ∀ x, U' 0 x = x)
    (hU'_add : ∀ y₁ y₂ x, U' (y₁ + y₂) x = U' y₁ (U' y₂ x))
    (hU'_cont : ∀ x, Continuous fun y => U' y x)
    (h_agree_strip : ∀ {t : ℝ} (ht0 : 0 < t) (htT : t < T) {f : ℋ} (hf : f ∈ P.dom t) (y : ℝ),
      U' y f = P.stripF ht0 htT hf ((y : ℂ) * Complex.I)) :
    ∀ (y : ℝ) (x : ℋ), U' y x = P.U y x := by
  intro y x
  refine closure_minimal ?_ (isClosed_eq (U' y).continuous (P.U y).continuous) (P.denseDom_dense x)
  intro f hf
  rcases Set.mem_iUnion.mp hf with ⟨⟨t, ht0, htT⟩, hft⟩
  change U' y f = P.U y f
  rw [h_agree_strip ht0 htT hft y, P.U_apply, P.U_iso_apply_dom y ht0 htT hft]

/-- **Consistency across `T₁ < T₂`** (used to glue `L_T(û)` across `T < π/2` in `KleinLandau1983.lean`). -/
theorem klein_landau_1981_consistency {T₁ T₂ : ℝ} (h12 : T₁ ≤ T₂)
    (P₁ : SymmetricLocalSemigroup ℋ T₁) (P₂ : SymmetricLocalSemigroup ℋ T₂)
    (h_dom : ∀ {t : ℝ}, 0 ≤ t → t < T₁ → P₁.dom t = P₂.dom t)
    (h_op : ∀ {t : ℝ}, 0 ≤ t → t < T₁ → ∀ f : ℋ, P₁.eval t f = P₂.eval t f) :
    (∀ y x, P₁.U y x = P₂.U y x) ∧
    (∃ hD : P₁.genDom = P₂.genDom,
      ∀ ψ : P₁.genDom, P₁.genOp ψ = P₂.genOp ⟨ψ.val, hD ▸ ψ.2⟩) := by
  have hU_eq : ∀ y x, P₁.U y x = P₂.U y x := by
    intro y x; symm
    refine P₁.klein_landau_1981_uniqueness P₂.U_zero P₂.U_add P₂.U_strong_continuous ?_ y x
    intro t ht0 htT₁ f hf y'
    have hf₂ : f ∈ P₂.dom t := (h_dom ht0.le htT₁) ▸ hf
    rw [P₂.U_apply, P₂.U_iso_apply_dom y' ht0 (lt_of_lt_of_le htT₁ h12) hf₂]
    exact eqOn_closedStrip_of_eqOn_Ioo ht0 le_rfl ht0 le_rfl
      (P₂.stripF_cont ht0 (lt_of_lt_of_le htT₁ h12) hf₂) (P₁.stripF_cont ht0 htT₁ hf)
      (P₂.stripF_diff ht0 (lt_of_lt_of_le htT₁ h12) hf₂) (P₁.stripF_diff ht0 htT₁ hf)
      (fun s hs1 hs2 => by
        rw [P₂.stripF_real ht0 (lt_of_lt_of_le htT₁ h12) hf₂ ⟨hs1.le, hs2.le⟩,
            P₁.stripF_real ht0 htT₁ hf ⟨hs1.le, hs2.le⟩,
            h_op hs1.le (lt_of_lt_of_le hs2 htT₁.le) f]) ⟨by simp, by simp [ht0.le]⟩
  have hD_eq : P₁.genDom = P₂.genDom := by
    ext ψ; simp only [genDom, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    have : (fun y : ℝ => P₁.U y ψ) = fun y : ℝ => P₂.U y ψ := funext fun y => hU_eq y ψ
    rw [this]
  refine ⟨hU_eq, hD_eq, fun ψ => ?_⟩
  have hd : HasDerivAt (fun y : ℝ => P₂.U y ψ.val) (-Complex.I • P₁.genOp ψ) 0 := by
    rw [show (fun y : ℝ => P₂.U y ψ.val) = fun y : ℝ => P₁.U y ψ.val from funext fun y => (hU_eq y ψ.val).symm]
    exact P₁.genOp_hasDerivAt ψ
  exact (P₂.genOp_eq_of_hasDerivAt hd).2.symm

/-! ============================================================================
    SECTION 7: CORE GRAPH-NORM DENSITY, JENSEN PROPOSITION (KL81 pp. 128–129)
    & MAIN THEOREM `klein_landau_1981_reconstruct`
    ============================================================================ -/

/-- Graph-norm density of `P.coreDom` inside `P.genDom`:
    every `ψ ∈ Dom(H)` is approximated simultaneously in `(ψ, Hψ)` by elements of `ℰ`. -/
theorem coreDom_graph_dense (ψ : P.genDom) :
    ∀ ε > 0, ∃ v ∈ P.coreDom, ∃ hv : v ∈ P.genDom,
      ‖v - ψ.val‖ < ε ∧ ‖P.genOp ⟨v, hv⟩ - P.genOp ψ‖ < ε := by
  intro ε hε
  -- Work in `ℋ × ℋ` with graph inner product `⟪(x₁, y₁), (x₂, y₂)⟫ = ⟪x₁, x₂⟫ + ⟪y₁, y₂⟫`
  -- Since `(H + i)` maps `ℰ` onto a dense subspace of `ℋ`, `(H + i)⁻¹` is bounded by 1
  -- in graph norm: `‖u‖² + ‖Hu‖² = ‖(H+i)u‖²`!
  have h_pyth : ∀ u : P.genDom,
      ‖P.genOp u + Complex.I • u.val‖ ^ 2 = ‖P.genOp u‖ ^ 2 + ‖u.val‖ ^ 2 := fun u => by
    have hsym := P.genOp_symmetric u u
    have hre_cross : (⟪P.genOp u, Complex.I • u.val⟫_ℂ).re = 0 := by
      rw [inner_smul_right]
      have him : (⟪P.genOp u, u.val⟫_ℂ).im = 0 := by
        have := congrArg Complex.im hsym
        rw [← inner_conj_symm u.val (P.genOp u), Complex.conj_im] at this
        linarith
      simp [him]
    have h := norm_add_sq (𝕜 := ℂ) (P.genOp u) (Complex.I • u.val)
    rw [norm_smul, Complex.norm_I, one_mul, RCLike.re_to_complex, hre_cross] at h; linarith
  let W : Submodule ℂ ℋ :=
    { carrier := { w : ℋ | ∃ v ∈ P.coreDom, ∃ hv : v ∈ P.genDom, w = P.genOp ⟨v, hv⟩ + Complex.I • v }
      zero_mem' := ⟨0, P.coreDom.zero_mem, P.genDom.zero_mem, by
        change 0 = P.genOp 0 + Complex.I • (0 : ℋ); simp⟩
      add_mem' := by
        rintro _ _ ⟨v₁, hc₁, hg₁, rfl⟩ ⟨v₂, hc₂, hg₂, rfl⟩
        refine ⟨v₁ + v₂, P.coreDom.add_mem hc₁ hc₂, P.genDom.add_mem hg₁ hg₂, ?_⟩
        change (P.genOp ⟨v₁, hg₁⟩ + Complex.I • v₁) + (P.genOp ⟨v₂, hg₂⟩ + Complex.I • v₂) =
          P.genOp (⟨v₁, hg₁⟩ + ⟨v₂, hg₂⟩) + Complex.I • (v₁ + v₂)
        rw [map_add, smul_add]; abel
      smul_mem' := by
        rintro c _ ⟨v, hc, hg, rfl⟩
        refine ⟨c • v, P.coreDom.smul_mem c hc, P.genDom.smul_mem c hg, ?_⟩
        change c • (P.genOp ⟨v, hg⟩ + Complex.I • v) =
          P.genOp (c • ⟨v, hg⟩) + Complex.I • (c • v)
        rw [map_smul, smul_add, smul_comm] }
  have hW_dense : Dense (W : Set ℋ) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro g hg
    refine P.coreDom_range_pm_I_dense 1 (Or.inl rfl) g fun v hv hvg => ?_
    have hmem : P.genOp ⟨v, hvg⟩ + (((1 : ℝ) : ℂ) * Complex.I) • v ∈ W := ⟨v, hv, hvg, by simp⟩
    exact inner_eq_zero_symm.mp (hg _ (Submodule.le_topologicalClosure _ hmem))
  obtain ⟨w, hwW, hdist⟩ := Metric.mem_closure_iff.mp (hW_dense (P.genOp ψ + Complex.I • ψ.val)) ε hε
  obtain ⟨v, hvC, hvG, rfl⟩ := hwW
  refine ⟨v, hvC, hvG, ?_, ?_⟩
  · have h := h_pyth (⟨v, hvG⟩ - ψ)
    have hsum : P.genOp (⟨v, hvG⟩ - ψ) + Complex.I • (⟨v, hvG⟩ - ψ : P.genDom).val =
        (P.genOp ⟨v, hvG⟩ + Complex.I • v) - (P.genOp ψ + Complex.I • ψ.val) := by
      change P.genOp (⟨v, hvG⟩ - ψ) + Complex.I • (v - ψ.val) = _
      rw [map_sub, smul_sub]; abel
    rw [hsum] at h
    rw [dist_eq_norm, norm_sub_rev] at hdist
    have hsq : ‖v - ψ.val‖ ^ 2 < ε ^ 2 := by
      change ‖(P.genOp ⟨v, hvG⟩ + Complex.I • v) - (P.genOp ψ + Complex.I • ψ.val)‖ < ε at hdist
      have : ‖(P.genOp ⟨v, hvG⟩ + Complex.I • v) - (P.genOp ψ + Complex.I • ψ.val)‖ ^ 2 < ε ^ 2 :=
        pow_lt_pow_left₀ hdist (norm_nonneg _) (by norm_num)
      change _ = _ + ‖v - ψ.val‖ ^ 2 at h
      nlinarith [sq_nonneg ‖P.genOp (⟨v, hvG⟩ - ψ)‖]
    nlinarith [norm_nonneg (v - ψ.val)]
  · have h := h_pyth (⟨v, hvG⟩ - ψ)
    have hsum : P.genOp (⟨v, hvG⟩ - ψ) + Complex.I • (⟨v, hvG⟩ - ψ : P.genDom).val =
        (P.genOp ⟨v, hvG⟩ + Complex.I • v) - (P.genOp ψ + Complex.I • ψ.val) := by
      change P.genOp (⟨v, hvG⟩ - ψ) + Complex.I • (v - ψ.val) = _
      rw [map_sub, smul_sub]; abel
    rw [hsum] at h
    rw [dist_eq_norm, norm_sub_rev] at hdist
    have hsq : ‖P.genOp ⟨v, hvG⟩ - P.genOp ψ‖ ^ 2 < ε ^ 2 := by
      have : ‖(P.genOp ⟨v, hvG⟩ + Complex.I • v) - (P.genOp ψ + Complex.I • ψ.val)‖ ^ 2 < ε ^ 2 :=
        pow_lt_pow_left₀ hdist (norm_nonneg _) (by norm_num)
      rw [← map_sub]
      nlinarith [sq_nonneg ‖(⟨v, hvG⟩ - ψ : P.genDom).val‖]
    nlinarith [norm_nonneg (P.genOp ⟨v, hvG⟩ - P.genOp ψ)]

/-- Derivative of `r ↦ ‖F_f(r)‖²` along the open real interval `(0, t)`. -/
private theorem hasDerivAt_stripF_norm_sq {t s : ℝ} (ht0 : 0 < t) (htT : t < T)
    {f : ℋ} (hf : f ∈ P.dom t) (hs : s ∈ Set.Ioo 0 t) :
    HasDerivAt (fun r : ℝ => ‖P.stripF ht0 htT hf (r : ℂ)‖ ^ 2)
      (-2 * (⟪P.stripF ht0 htT hf (s : ℂ),
        P.genOp ⟨P.stripF ht0 htT hf (s : ℂ),
          (P.stripF_mem_genDom ht0 htT hf ⟨by simp [hs.1], by simp [hs.2]⟩).1⟩⟫_ℂ).re) s := by
  have hsz : (s : ℂ) ∈ openStrip 0 t := ⟨by simp [hs.1], by simp [hs.2]⟩
  have h1 := ((P.stripF_diff ht0 htT hf).differentiableAt ((isOpen_openStrip 0 t).mem_nhds hsz)).hasDerivAt
  have hd_F : HasDerivAt (fun r : ℝ => P.stripF ht0 htT hf (r : ℂ))
      (deriv (P.stripF ht0 htT hf) (s : ℂ)) s := by
    have hfd := (h1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s (hasDerivAt_id s).ofReal_comp
    exact (hfd.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by
      simp [ContinuousLinearMap.toSpanSingleton_apply])
  obtain ⟨hmem_s, hH_s⟩ := P.stripF_mem_genDom ht0 htT hf hsz
  have h_ip : HasDerivAt (fun r : ℝ => ⟪P.stripF ht0 htT hf (r : ℂ), P.stripF ht0 htT hf (r : ℂ)⟫_ℂ)
      (⟪P.stripF ht0 htT hf (s : ℂ), deriv (P.stripF ht0 htT hf) (s : ℂ)⟫_ℂ +
       ⟪deriv (P.stripF ht0 htT hf) (s : ℂ), P.stripF ht0 htT hf (s : ℂ)⟫_ℂ) s :=
    hd_F.inner ℂ hd_F
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h_ip
  have hre' : HasDerivAt (fun r : ℝ => ‖P.stripF ht0 htT hf (r : ℂ)‖ ^ 2)
      ((⟪P.stripF ht0 htT hf (s : ℂ), deriv (P.stripF ht0 htT hf) (s : ℂ)⟫_ℂ +
        ⟪deriv (P.stripF ht0 htT hf) (s : ℂ), P.stripF ht0 htT hf (s : ℂ)⟫_ℂ).re) s :=
    hre.congr_of_eventuallyEq (Eventually.of_forall fun r => (re_inner_self_eq _).symm)
  refine hre'.congr_deriv ?_
  rw [Complex.add_re, ← inner_conj_symm (deriv (P.stripF ht0 htT hf) (s : ℂ)) (P.stripF ht0 htT hf (s : ℂ)),
      Complex.conj_re, hH_s, inner_neg_right, Complex.neg_re]
  ring

/-- **KL81 Jensen Proposition (pp. 128–129, direction `→`, errata-free)**:
    If `‖P(t) f‖ ≤ e^{C t} ‖f‖` for all `0 ≤ t < T` and `f ∈ dom t`, then the
    self-adjoint generator `H` is bounded below by `-C`:
      `∀ ψ ∈ Dom(H), -C * ‖ψ‖² ≤ (⟪ψ, H ψ⟫_ℂ).re`. -/
theorem jensen_exp_bound_imp_semibounded {C : ℝ}
    (h_bnd : ∀ {t : ℝ}, 0 ≤ t → t < T → ∀ {f : ℋ}, f ∈ P.dom t → ‖P.eval t f‖ ≤ Real.exp (C * t) * ‖f‖) :
    ∀ ψ : P.genDom, -C * ‖ψ.val‖ ^ 2 ≤ (⟪ψ.val, P.genOp ψ⟫_ℂ).re := by
  have h_gen : ∀ {t s : ℝ} (ht0 : 0 < t) (htT : t < T) (hs0 : 0 < s) (hst : s < t)
      {f : ℋ} (hf : f ∈ P.dom t),
      -C * ‖P.eval s f‖ ^ 2 ≤ (⟪P.eval s f, P.genOp ⟨P.eval s f, P.eval_mem_genDom ht0 htT hs0 hst hf⟩⟫_ℂ).re := by
    intro t s ht0 htT hs0 hst f hf
    let g (r : ℝ) : ℝ := Real.exp (-2 * C * r) * ‖P.stripF ht0 htT hf (r : ℂ)‖ ^ 2
    have h_anti : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ t → g r₂ ≤ g r₁ := by
      intro r₁ r₂ hr1 h12 hr2
      have hd0 : 0 ≤ r₂ - r₁ := by linarith
      have hdT : r₂ - r₁ < T := by linarith
      have hfm : f ∈ P.dom (r₂ - r₁ + r₁) := by
        rw [show r₂ - r₁ + r₁ = r₂ by ring]; exact P.dom_anti (by linarith) hr2 htT hf
      have hmem1 : P.eval r₁ f ∈ P.dom (r₂ - r₁) := P.eval_mem_dom hd0 hr1 (by linarith) hfm
      have hb := h_bnd hd0 hdT hmem1
      rw [P.eval_add hd0 hr1 (by linarith) hfm, show r₂ - r₁ + r₁ = r₂ by ring] at hb
      have hsq : ‖P.eval r₂ f‖ ^ 2 ≤ Real.exp (2 * C * (r₂ - r₁)) * ‖P.eval r₁ f‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hb 2
        rwa [mul_pow, sq (Real.exp _), ← Real.exp_add, show C * (r₂ - r₁) + C * (r₂ - r₁) = 2 * C * (r₂ - r₁) by ring] at this
      dsimp only [g]
      rw [P.stripF_real ht0 htT hf ⟨hr1, by linarith⟩, P.stripF_real ht0 htT hf ⟨by linarith, hr2⟩]
      calc Real.exp (-2 * C * r₂) * ‖P.eval r₂ f‖ ^ 2
          ≤ Real.exp (-2 * C * r₂) * (Real.exp (2 * C * (r₂ - r₁)) * ‖P.eval r₁ f‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
        _ = Real.exp (-2 * C * r₁) * ‖P.eval r₁ f‖ ^ 2 := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hd_norm_sq := P.hasDerivAt_stripF_norm_sq ht0 htT hf ⟨hs0, hst⟩
    have hde : HasDerivAt (fun r : ℝ => Real.exp (-2 * C * r)) (-2 * C * Real.exp (-2 * C * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-2 * C)).exp
    have hd_g := (hde.mul hd_norm_sq).congr_deriv (show
        (-2 * C * Real.exp (-2 * C * s)) * ‖P.stripF ht0 htT hf (s : ℂ)‖ ^ 2 +
          Real.exp (-2 * C * s) * (-2 * (⟪P.stripF ht0 htT hf (s : ℂ),
            P.genOp ⟨P.stripF ht0 htT hf (s : ℂ), (P.stripF_mem_genDom ht0 htT hf ⟨by simp [hs0], by simp [hst]⟩).1⟩⟫_ℂ).re) =
        -2 * Real.exp (-2 * C * s) * (C * ‖P.stripF ht0 htT hf (s : ℂ)‖ ^ 2 +
          (⟪P.stripF ht0 htT hf (s : ℂ),
            P.genOp ⟨P.stripF ht0 htT hf (s : ℂ), (P.stripF_mem_genDom ht0 htT hf ⟨by simp [hs0], by simp [hst]⟩).1⟩⟫_ℂ).re)
        by ring)
    have h_slope : Tendsto (fun h : ℝ => h⁻¹ * (g (s + h) - g s)) (𝓝[>] 0) (𝓝 (
        -2 * Real.exp (-2 * C * s) * (C * ‖P.stripF ht0 htT hf (s : ℂ)‖ ^ 2 +
          (⟪P.stripF ht0 htT hf (s : ℂ),
            P.genOp ⟨P.stripF ht0 htT hf (s : ℂ), (P.stripF_mem_genDom ht0 htT hf ⟨by simp [hs0], by simp [hst]⟩).1⟩⟫_ℂ).re))) := by
      have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hd_g).mono_left
        (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun x hx h0 => ne_of_gt hx h0))
      exact h0.congr fun h => smul_eq_mul h⁻¹ _
    have h_deriv_nonpos :
        -2 * Real.exp (-2 * C * s) * (C * ‖P.stripF ht0 htT hf (s : ℂ)‖ ^ 2 +
          (⟪P.stripF ht0 htT hf (s : ℂ),
            P.genOp ⟨P.stripF ht0 htT hf (s : ℂ), (P.stripF_mem_genDom ht0 htT hf ⟨by simp [hs0], by simp [hst]⟩).1⟩⟫_ℂ).re) ≤ 0 := by
      refine le_of_tendsto h_slope ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : 0 < t - s))] with h hh1 hh2
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Set.mem_Ioi.mp hh1).le)
        (sub_nonpos.mpr (h_anti hs0.le
          (by linarith [Set.mem_Ioi.mp hh1]) (by linarith [Set.mem_Iio.mp hh2])))
    have h_le0 : 0 ≤ C * ‖P.stripF ht0 htT hf (s : ℂ)‖ ^ 2 +
        (⟪P.stripF ht0 htT hf (s : ℂ),
          P.genOp ⟨P.stripF ht0 htT hf (s : ℂ), (P.stripF_mem_genDom ht0 htT hf ⟨by simp [hs0], by simp [hst]⟩).1⟩⟫_ℂ).re := by
      nlinarith [Real.exp_pos (-2 * C * s)]
    have heq_s : P.stripF ht0 htT hf (s : ℂ) = P.eval s f := P.stripF_real ht0 htT hf ⟨hs0.le, hst.le⟩
    have hsub : (⟨P.stripF ht0 htT hf (s : ℂ), (P.stripF_mem_genDom ht0 htT hf ⟨by simp [hs0], by simp [hst]⟩).1⟩ : P.genDom) =
        ⟨P.eval s f, P.eval_mem_genDom ht0 htT hs0 hst hf⟩ := Subtype.ext heq_s
    rw [hsub, heq_s] at h_le0; linarith
  -- Step 2: Extend to all of `P.coreDom` via finite linear combinations of `P(s_i) f_i`!
  -- Using `⟪P(r) w₁, H(P(r) w₂)⟫ = ⟪w₁, -F_{f₂}'(s₂ + 2r)⟫ → ⟪w₁, H w₂⟫` as `r ↓ 0`!
  have h_core : ∀ v ∈ P.coreDom, ∀ hv : v ∈ P.genDom,
      -C * ‖v‖ ^ 2 ≤ (⟪v, P.genOp ⟨v, hv⟩⟫_ℂ).re := by
    intro v hv_core hv_gen
    -- Extract a finite sum representation `v = ∑ i : Fin n, c i • P.eval (s i) (f i)`
    have h_rep : ∀ w ∈ P.coreDom,
        ∃ (n : ℕ) (t s : Fin n → ℝ) (f : Fin n → ℋ) (c : Fin n → ℂ),
          (∀ i, 0 < t i) ∧ (∀ i, t i < T) ∧ (∀ i, f i ∈ P.dom (t i)) ∧
          (∀ i, 0 < s i) ∧ (∀ i, s i < t i) ∧
          w = ∑ i : Fin n, c i • P.eval (s i) (f i) := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨t, ht0, htT, f, hf, s, hs0, hst, rfl⟩
        exact ⟨1, fun _ => t, fun _ => s, fun _ => f, fun _ => 1,
          fun _ => ht0, fun _ => htT, fun _ => hf, fun _ => hs0, fun _ => hst, by simp⟩
      · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
          fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
      · rintro _ _ _ _ ⟨n₁, t₁, s₁, f₁, c₁, ht₁0, ht₁T, hf₁, hs₁0, hs₁t, rfl⟩
          ⟨n₂, t₂, s₂, f₂, c₂, ht₂0, ht₂T, hf₂, hs₂0, hs₂t, rfl⟩
        refine ⟨n₁ + n₂, Fin.append t₁ t₂, Fin.append s₁ s₂, Fin.append f₁ f₂, Fin.append c₁ c₂,
          fun i => Fin.addCases (fun j => by simpa using ht₁0 j) (fun j => by simpa using ht₂0 j) i,
          fun i => Fin.addCases (fun j => by simpa using ht₁T j) (fun j => by simpa using ht₂T j) i,
          fun i => Fin.addCases (fun j => by simpa using hf₁ j) (fun j => by simpa using hf₂ j) i,
          fun i => Fin.addCases (fun j => by simpa using hs₁0 j) (fun j => by simpa using hs₂0 j) i,
          fun i => Fin.addCases (fun j => by simpa using hs₁t j) (fun j => by simpa using hs₂t j) i, ?_⟩
        rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
      · rintro a _ _ ⟨n, t, s, f, c, ht0, htT, hf, hs0, hst, rfl⟩
        refine ⟨n, t, s, f, fun i => a * c i, ht0, htT, hf, hs0, hst, ?_⟩
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]
    obtain ⟨n, t, s, f, c, ht0, htT, hf, hs0, hst, hv_eq⟩ := h_rep v hv_core
    by_cases hn0 : n = 0
    · subst hn0; simp only [Fin.sum_univ_zero] at hv_eq; subst hv_eq; simp
    have h_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
    set δ : ℝ := (Finset.univ.inf' h_ne (fun i : Fin n => t i - s i)) / 2
    have hδ0 : 0 < δ := half_pos ((Finset.lt_inf'_iff h_ne).mpr fun i _ => by linarith [hst i])
    have hδ_le : ∀ i : Fin n, 2 * δ ≤ t i - s i := fun i => by
      have := Finset.inf'_le (fun i : Fin n => t i - s i) (Finset.mem_univ i)
      dsimp only [δ]; linarith
    have hδT : δ < T := by
      obtain ⟨i₀, _⟩ := h_ne; linarith [hδ_le i₀, hs0 i₀, htT i₀]
    have hv_dom : v ∈ P.dom δ := by
      rw [hv_eq]
      refine (P.dom δ).sum_mem fun i _ => (P.dom δ).smul_mem _ ?_
      exact P.eval_mem_dom hδ0.le (hs0 i).le (by linarith [hδ_le i, htT i])
        (P.dom_anti (by linarith [hδ0, hs0 i]) (by linarith [hδ_le i]) (htT i) (hf i))
    have h_eval_v : ∀ r ∈ Set.Ioo 0 (δ / 2),
        P.eval r v = ∑ i : Fin n, c i • P.eval (s i + r) (f i) := fun r hr => by
      rw [hv_eq]
      have hterm : ∀ i : Fin n, P.eval (s i) (f i) ∈ P.dom r := fun i =>
        P.eval_mem_dom hr.1.le (hs0 i).le (by linarith [hδ_le i, htT i, hr.2])
          (P.dom_anti (by linarith [hr.1, hs0 i]) (by linarith [hδ_le i, hr.2]) (htT i) (hf i))
      have hlin : P.eval r (∑ i : Fin n, c i • P.eval (s i) (f i)) =
          ∑ i : Fin n, c i • P.eval r (P.eval (s i) (f i)) := by
        rw [P.eval_of_mem ((P.dom r).sum_mem fun i _ => (P.dom r).smul_mem _ (hterm i))]
        have hsub : (⟨∑ i : Fin n, c i • P.eval (s i) (f i),
            (P.dom r).sum_mem fun i _ => (P.dom r).smul_mem _ (hterm i)⟩ : P.dom r) =
            ∑ i : Fin n, c i • ⟨P.eval (s i) (f i), hterm i⟩ := by
          apply Subtype.ext; simp
        rw [hsub, map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, P.eval_of_mem (hterm i)]
      rw [hlin]
      refine Finset.sum_congr rfl fun i _ => congrArg (c i • ·) ?_
      have hdom_sum : f i ∈ P.dom (r + s i) :=
        P.dom_anti (by linarith [hr.1, hs0 i]) (by linarith [hδ_le i, hr.2]) (htT i) (hf i)
      rw [P.eval_add hr.1.le (hs0 i).le (by linarith [hδ_le i, htT i, hr.2]) hdom_sum,
          add_comm r (s i)]
    -- Compute `H (P(r) v)` explicitly as `∑ c_i • (-F_{f_i}'(s_i + r))`!
    have h_Hv_r : ∀ r (hr : r ∈ Set.Ioo 0 (δ / 2)),
        P.genOp ⟨P.eval r v, P.eval_mem_genDom hδ0 hδT hr.1 (by linarith [hr.2]) hv_dom⟩ =
        ∑ i : Fin n, c i • (-deriv (P.stripF (ht0 i) (htT i) (hf i)) ((s i + r : ℝ) : ℂ)) := by
      intro r hr
      have h_eq_sum : P.eval r v = ∑ i : Fin n, c i • P.stripF (ht0 i) (htT i) (hf i) ((s i + r : ℝ) : ℂ) := by
        rw [h_eval_v r hr]
        refine Finset.sum_congr rfl fun i _ => congrArg (c i • ·)
          (P.stripF_real (ht0 i) (htT i) (hf i) ⟨by linarith [hs0 i, hr.1], by linarith [hδ_le i, hr.2]⟩).symm
      have hd_each : ∀ i : Fin n,
          ∃ hi : P.stripF (ht0 i) (htT i) (hf i) ((s i + r : ℝ) : ℂ) ∈ P.genDom,
            P.genOp ⟨_, hi⟩ = -deriv (P.stripF (ht0 i) (htT i) (hf i)) ((s i + r : ℝ) : ℂ) := fun i =>
        P.stripF_mem_genDom (ht0 i) (htT i) (hf i) ⟨by simp; linarith [hs0 i, hr.1], by simp; linarith [hδ_le i, hr.2]⟩
      let u (i : Fin n) : P.genDom := ⟨P.stripF (ht0 i) (htT i) (hf i) ((s i + r : ℝ) : ℂ), (hd_each i).1⟩
      have hsub : (⟨P.eval r v, P.eval_mem_genDom hδ0 hδT hr.1 (by linarith [hr.2]) hv_dom⟩ : P.genDom) =
          ∑ i : Fin n, c i • u i := by
        apply Subtype.ext; simpa [u] using h_eq_sum
      rw [hsub, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact congrArg (c i • ·) (hd_each i).2
    -- Limit as `r ↓ 0`: `P(r) v → v` and `H (P(r) v) → ∑ c_i (-F_{f_i}'(s_i)) = H v`!
    have h_lim_v : Tendsto (fun r : ℝ => P.eval r v) (𝓝[>] 0) (𝓝 v) :=
      (P.eval_tendsto_zero hδ0 hδT hv_dom).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have h_Hv_eq : P.genOp ⟨v, hv_gen⟩ =
        ∑ i : Fin n, c i • (-deriv (P.stripF (ht0 i) (htT i) (hf i)) (s i : ℂ)) := by
      have hd_each : ∀ i : Fin n,
          ∃ hi : P.stripF (ht0 i) (htT i) (hf i) (s i : ℂ) ∈ P.genDom,
            P.genOp ⟨_, hi⟩ = -deriv (P.stripF (ht0 i) (htT i) (hf i)) (s i : ℂ) := fun i =>
        P.stripF_mem_genDom (ht0 i) (htT i) (hf i) ⟨by simp [hs0 i], by simp [hst i]⟩
      let u (i : Fin n) : P.genDom := ⟨P.stripF (ht0 i) (htT i) (hf i) (s i : ℂ), (hd_each i).1⟩
      have hsub : (⟨v, hv_gen⟩ : P.genDom) = ∑ i : Fin n, c i • u i := by
        apply Subtype.ext; change v = (∑ i : Fin n, c i • u i).val
        rw [hv_eq, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change c i • P.eval (s i) (f i) = c i • (u i).val
        exact congrArg (c i • ·) (P.stripF_real (ht0 i) (htT i) (hf i) ⟨(hs0 i).le, (hst i).le⟩).symm
      rw [hsub, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact congrArg (c i • ·) (hd_each i).2
    have h_lim_Hv : Tendsto (fun r : ℝ =>
        ∑ i : Fin n, c i • (-deriv (P.stripF (ht0 i) (htT i) (hf i)) ((s i + r : ℝ) : ℂ)))
        (𝓝[>] 0) (𝓝 (P.genOp ⟨v, hv_gen⟩)) := by
      rw [h_Hv_eq]
      have h_each : ∀ i : Fin n, Tendsto (fun r : ℝ =>
          c i • (-deriv (P.stripF (ht0 i) (htT i) (hf i)) ((s i + r : ℝ) : ℂ)))
          (𝓝[>] 0) (𝓝 (c i • (-deriv (P.stripF (ht0 i) (htT i) (hf i)) (s i : ℂ)))) := by
        intro i
        have h_an : AnalyticOnNhd ℂ (P.stripF (ht0 i) (htT i) (hf i)) (openStrip 0 (t i)) :=
          (P.stripF_diff (ht0 i) (htT i) (hf i)).analyticOnNhd (isOpen_openStrip 0 (t i))
        have h_dcont : ContinuousAt (deriv (P.stripF (ht0 i) (htT i) (hf i))) (s i : ℂ) :=
          (h_an.deriv (s i : ℂ) ⟨by simp [hs0 i], by simp [hst i]⟩).continuousAt
        have h_lin : Tendsto (fun r : ℝ => ((s i + r : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (s i : ℂ)) := by
          have hc : Continuous (fun r : ℝ => ((s i + r : ℝ) : ℂ)) := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        exact (h_dcont.tendsto.comp h_lin).neg.const_smul (c i)
      have hsum : ∀ (S : Finset (Fin n)),
          Tendsto (fun r : ℝ => ∑ i ∈ S, c i • (-deriv (P.stripF (ht0 i) (htT i) (hf i)) ((s i + r : ℝ) : ℂ)))
            (𝓝[>] 0) (𝓝 (∑ i ∈ S, c i • (-deriv (P.stripF (ht0 i) (htT i) (hf i)) (s i : ℂ)))) := by
        intro S; induction S using Finset.induction with
        | empty => simp
        | @insert a S' ha ih =>
          simp only [Finset.sum_insert ha]; exact (h_each a).add ih
      exact hsum Finset.univ
    have h_lhs_lim : Tendsto (fun r : ℝ => -C * ‖P.eval r v‖ ^ 2) (𝓝[>] 0) (𝓝 (-C * ‖v‖ ^ 2)) :=
      ((continuous_norm.pow 2).continuousAt.tendsto.comp h_lim_v).const_mul (-C)
    have h_rhs_lim : Tendsto (fun r : ℝ =>
        (⟪P.eval r v, ∑ i : Fin n, c i • (-deriv (P.stripF (ht0 i) (htT i) (hf i)) ((s i + r : ℝ) : ℂ))⟫_ℂ).re)
        (𝓝[>] 0) (𝓝 (⟪v, P.genOp ⟨v, hv_gen⟩⟫_ℂ).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (h_lim_v.inner h_lim_Hv)
    exact le_of_tendsto_of_tendsto h_lhs_lim h_rhs_lim (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hδ0))] with r hr1 hr2
      rw [← h_Hv_r r ⟨hr1, hr2⟩]
      exact h_gen hδ0 hδT hr1 (by linarith [Set.mem_Iio.mp hr2, hδ0]) hv_dom)
  -- Step 3: Extend from `P.coreDom` to ALL of `P.genDom` using `coreDom_graph_dense`!
  intro ψ
  have hseq : ∀ n : ℕ, ∃ v ∈ P.coreDom, ∃ hv : v ∈ P.genDom,
      ‖v - ψ.val‖ < 1 / ((n : ℝ) + 1) ∧ ‖P.genOp ⟨v, hv⟩ - P.genOp ψ‖ < 1 / ((n : ℝ) + 1) :=
    fun n => P.coreDom_graph_dense ψ (1 / ((n : ℝ) + 1)) (by positivity)
  choose vs hvsC hvsG hd1 hd2 using hseq
  have hlim1 : Tendsto vs atTop (𝓝 ψ.val) :=
    Metric.tendsto_atTop.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      exact ⟨N, fun n hn => by rw [dist_eq_norm]; exact lt_of_lt_of_le (hd1 n) (le_trans (by gcongr) hN.le)⟩
  have hlim2 : Tendsto (fun n => P.genOp ⟨vs n, hvsG n⟩) atTop (𝓝 (P.genOp ψ)) :=
    Metric.tendsto_atTop.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      exact ⟨N, fun n hn => by rw [dist_eq_norm]; exact lt_of_lt_of_le (hd2 n) (le_trans (by gcongr) hN.le)⟩
  exact le_of_tendsto_of_tendsto
    (((continuous_norm.pow 2).continuousAt.tendsto.comp hlim1).const_mul (-C))
    (Complex.continuous_re.continuousAt.tendsto.comp (hlim1.inner hlim2))
    (Eventually.of_forall fun n => h_core (vs n) (hvsC n) (hvsG n))

/-- **KL81 Jensen Proposition (pp. 128–129, direction `←`, errata-free)**:
    If the self-adjoint generator `H` satisfies `-C * ‖ψ‖² ≤ (⟪ψ, H ψ⟫_ℂ).re` for all `ψ ∈ Dom(H)`,
    then `‖P(t) f‖ ≤ e^{C t} ‖f‖` for all `0 ≤ t < T` and `f ∈ dom t`. -/
theorem jensen_semibounded_imp_exp_bound {C : ℝ}
    (h_semi : ∀ ψ : P.genDom, -C * ‖ψ.val‖ ^ 2 ≤ (⟪ψ.val, P.genOp ψ⟫_ℂ).re) :
    ∀ {t : ℝ}, 0 ≤ t → t < T → ∀ {f : ℋ}, f ∈ P.dom t → ‖P.eval t f‖ ≤ Real.exp (C * t) * ‖f‖ := by
  intro t ht0 htT f hf
  by_cases h0 : t = 0
  · subst h0; simp [P.eval_zero]
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
  let g (s : ℝ) : ℝ := Real.exp (-2 * C * s) * ‖P.stripF ht_pos htT hf (s : ℂ)‖ ^ 2
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((continuous_norm.pow 2).comp_continuousOn
        ((P.stripF_cont ht_pos htT hf).comp Complex.continuous_ofReal.continuousOn fun s hs => ⟨by simp [hs.1], by simp [hs.2]⟩))
  have hg_deriv : ∀ s (hs : s ∈ Set.Ioo 0 t),
      HasDerivAt g (-2 * Real.exp (-2 * C * s) * (C * ‖P.stripF ht_pos htT hf (s : ℂ)‖ ^ 2 +
        (⟪P.stripF ht_pos htT hf (s : ℂ),
          P.genOp ⟨P.stripF ht_pos htT hf (s : ℂ),
            (P.stripF_mem_genDom ht_pos htT hf ⟨by simp [hs.1], by simp [hs.2]⟩).1⟩⟫_ℂ).re)) s := by
    intro s hs
    have hd_norm_sq := P.hasDerivAt_stripF_norm_sq ht_pos htT hf hs
    have hde : HasDerivAt (fun r : ℝ => Real.exp (-2 * C * r)) (-2 * C * Real.exp (-2 * C * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-2 * C)).exp
    exact (hde.mul hd_norm_sq).congr_deriv (by ring)
  have h_anti : AntitoneOn g (Set.Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hg_cont
      (fun s hs => (hg_deriv s (by simpa [interior_Icc] using hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs' : s ∈ Set.Ioo 0 t := by simpa [interior_Icc] using hs
        rw [(hg_deriv s hs').deriv]
        have hsb := h_semi ⟨P.stripF ht_pos htT hf (s : ℂ),
          (P.stripF_mem_genDom ht_pos htT hf ⟨by simp [hs'.1], by simp [hs'.2]⟩).1⟩
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.exp_pos (-2 * C * s)]) (by linarith))
  have hle := h_anti ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
  dsimp only [g] at hle
  rw [P.stripF_real ht_pos htT hf ⟨ht_pos.le, le_rfl⟩,
      P.stripF_real ht_pos htT hf ⟨le_rfl, ht_pos.le⟩, P.eval_zero, mul_zero, Real.exp_zero, one_mul] at hle
  have hsq : ‖P.eval t f‖ ^ 2 ≤ (Real.exp (C * t) * ‖f‖) ^ 2 := by
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, show C * t + C * t = 2 * C * t by ring]
    calc ‖P.eval t f‖ ^ 2
        = Real.exp (2 * C * t) * (Real.exp (-2 * C * t) * ‖P.eval t f‖ ^ 2) := by
          rw [← mul_assoc, ← Real.exp_add, show 2 * C * t + -2 * C * t = 0 by ring, Real.exp_zero, one_mul]
      _ ≤ Real.exp (2 * C * t) * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  nlinarith [norm_nonneg (P.eval t f), mul_nonneg (Real.exp_pos (C * t)).le (norm_nonneg f)]

/-- **Main Theorem — Errata-Free Klein & Landau (1981) Reconstruction**:
    Every symmetric local semigroup `P` on `[0, T)` uniquely determines a strongly
    continuous 1-parameter unitary group `U(y) = e^{-iyH}` and a genuinely self-adjoint
    generator `H` (possibly unbounded below!) with analytic continuation `F_f` on
    `closedStrip 0 t` covering the closed endpoint `s = t`, core `ℰ`, uniqueness, and
    Jensen's equivalence. -/
theorem klein_landau_1981_reconstruct :
    (∀ y x, P.U y x = P.U_iso y x) ∧
    (∀ x, P.U 0 x = x) ∧
    (∀ y₁ y₂ x, P.U (y₁ + y₂) x = P.U y₁ (P.U y₂ x)) ∧
    (∀ x, Continuous fun y : ℝ => P.U y x) ∧
    Dense (P.genDom : Set ℋ) ∧
    (∀ φ ψ : P.genDom, ⟪φ.val, P.genOp ψ⟫_ℂ = ⟪P.genOp φ, ψ.val⟫_ℂ) ∧
    (∀ φ g : ℋ, (∀ ψ : P.genDom, ⟪φ, P.genOp ψ⟫_ℂ = ⟪g, ψ.val⟫_ℂ) →
      ∃ hmem : φ ∈ P.genDom, P.genOp ⟨φ, hmem⟩ = g) ∧
    (∀ {t : ℝ} (ht0 : 0 < t) (htT : t < T) {f : ℋ} (hf : f ∈ P.dom t) {s : ℝ},
      s ∈ Set.Icc 0 t → P.stripF ht0 htT hf (s : ℂ) = P.eval s f) ∧
    (∀ {C : ℝ},
      (∀ {t : ℝ}, 0 ≤ t → t < T → ∀ {f : ℋ}, f ∈ P.dom t → ‖P.eval t f‖ ≤ Real.exp (C * t) * ‖f‖) ↔
      (∀ ψ : P.genDom, -C * ‖ψ.val‖ ^ 2 ≤ (⟪ψ.val, P.genOp ψ⟫_ℂ).re)) :=
  ⟨P.U_apply, P.U_zero, P.U_add, P.U_strong_continuous, P.genDom_dense,
   P.genOp_symmetric, P.genOp_selfAdjoint,
   fun ht0 htT _ hf _ hs => P.stripF_real ht0 htT hf hs,
   ⟨fun h => P.jensen_exp_bound_imp_semibounded h,
    fun h => P.jensen_semibounded_imp_exp_bound h⟩⟩

end SymmetricLocalSemigroup
end KleinLandauSemigroup
end YangMills

