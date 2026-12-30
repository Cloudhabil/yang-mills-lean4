import ConstructiveGNSReconstruction

/-!
# Track 3 Part A: Strong Continuity, Infinitesimal Generator, and Mass Gap
# on `GNSCompletedHilbert os`

For any `os : OsterwalderSchraderYangMills G Curv`, this module proves
**unconditionally** (without any `[SeparableSpace (GNSCompletedHilbert os)]`
assumption, without any extra continuity axiom on `os.schwinger`, and without
any spectral-measure axiom):

1. **Strong continuity (`gnsCompletedSemigroup_continuousOn`)**:
   The Euclidean contraction semigroup `T(t) = gnsCompletedSemigroup os t ht`
   is strongly continuous on `[0, ∞)` (both right- and left-continuous at every
   `t ≥ 0`) on all of `GNSCompletedHilbert os`. The proof uses midpoint
   log-convexity of `u ↦ Re ⟨f_{u/2}, f_{u/2}⟩` on an open interval `(-r, r)`
   containing `0` (with `r = min δ 1`), uniformly bounded above by
   `os.os0_temperedness`, yielding an explicit Lipschitz estimate at `0`.

2. **Infinitesimal generator (`gnsHamiltonian os`)**:
   Defined on its exact right-derivative domain `gnsHamiltonianDom os`, proved
   well-defined (by `uniqueDiffWithinAt_Ici 0`), linear, dense in
   `GNSCompletedHilbert os`, invariant under `T(s)`, symmetric, non-negative,
   and annihilating the vacuum `gnsCompletedVacuum os`.

3. **Unconditional clustering & spectral gap (`gnsHamiltonian_mass_gap_bound`)**:
   From `os.os4_exponential_clustering` and iterated Cauchy–Schwarz, every
   `ψ ∈ GNSCompletedHilbert os` with `⟪Ω, ψ⟫ = 0` satisfies
   `‖T(t) ψ‖ ≤ exp(-os.mass_rate * t) * ‖ψ‖` for all `t ≥ 0`, which transfers
   to `os.mass_rate * ‖ψ‖ ≤ ‖H ψ‖` for all `ψ ∈ Dom(H) ∩ Ωᗮ`.

4. **Unconditional finite-mass witness (`gnsHamiltonian_finite_mass_witness`)**:
   From `os.os_short_distance_asymptotic_freedom` on `Curv.tr_F_sq` and `os1`
   translation invariance, we construct a nonzero `w ⊥ Ω` and average along
   the strongly continuous semigroup (`ψ = ∫ t in 0..1, T(t) w dt`, plus a
   `C¹` weighted variant `∫ t in 0..1, φ(t) • T(t) w dt`) to produce
   `M > 0` and `ψ ∈ Dom(H) ∩ Ωᗮ \ {0}` with `‖H ψ‖ ≤ M * ‖ψ‖`.
-/

namespace YangMills.Track3

open YangMills YangMills.ConstructiveGNS YangMills.OsterwalderSchrader
open Filter Topology MeasureTheory

/-! ============================================================================
    HELPERS
    ============================================================================ -/

private theorem ici_diff_zero : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
  ext x
  simp [lt_iff_le_and_ne, eq_comm]

private theorem uIcc_subset_Ici_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Set.uIcc x y ⊆ Set.Ici 0 := by
  intro t ht
  rw [Set.mem_uIcc] at ht
  rcases ht with ⟨h, _⟩ | ⟨h, _⟩
  · exact le_trans hx h
  · exact le_trans hy h

private theorem norm_vec4_time_eq (a : ℝ) : ‖vec4 a 0 0 0‖ = |a| := by
  rw [EuclideanSpace.norm_eq]
  have h_eq : ∀ μ : Fin 4, (vec4 a 0 0 0) μ = (![a, 0, 0, 0] : Fin 4 → ℝ) μ := fun _ => rfl
  simp only [Fin.sum_univ_four, h_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Real.norm_eq_abs, sq_abs]
  norm_num [Real.sqrt_sq_eq_abs]

private theorem posTime_eq_of_eq
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    {f g : PositiveTimeTestData G Curv}
    (hd : f.deg = g.deg)
    (ho : HEq f.ops g.ops)
    (hx : HEq f.X g.X) : f = g := by
  cases f; cases g
  dsimp at hd ho hx
  subst hd
  simp only [heq_eq_eq] at ho hx
  subst ho hx
  rfl

/-- Single positive-time configuration embedded in `GNSCompletedHilbert os`. -/
noncomputable def gnsSingleState
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (f : PositiveTimeTestData G Curv) : GNSCompletedHilbert os :=
  gnsLinearToCompleted os (Submodule.Quotient.mk (Finsupp.single f 1))

private theorem gnsSingleState_norm_sq_eq_sesqOS
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (f : PositiveTimeTestData G Curv) :
    ‖gnsSingleState os f‖ ^ 2 = (sesqOS os f f).re := by
  unfold gnsSingleState
  rw [(gnsLinearToCompleted os).norm_map]
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (sesqOSHerm os (Finsupp.single f 1) (Finsupp.single f 1)).re = _
  rw [sesqOSHerm_self_re, sesqOSLinear_single_single]
  simp

private theorem gnsSingleState_inner_eq
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (f g : PositiveTimeTestData G Curv) :
    inner ℂ (gnsSingleState os f) (gnsSingleState os g) =
      sesqOSHerm os (Finsupp.single f 1) (Finsupp.single g 1) := by
  unfold gnsSingleState
  rw [(gnsLinearToCompleted os).inner_map_map]
  rfl

/-! ============================================================================
    PART I: MIDPOINT LOG-CONVEXITY & STRONG CONTINUITY ON `[0, ∞)`
    ============================================================================ -/

/-- A midpoint-convex function bounded above on `(-r, r)` is Lipschitz at `0`. -/
theorem midpoint_convex_lipschitz_at_zero
    {g : ℝ → ℝ} {r M : ℝ} (hr : 0 < r)
    (h_mid : ∀ u v : ℝ, |u| < r → |v| < r → g ((u + v) / 2) ≤ (g u + g v) / 2)
    (h_bdd : ∀ u : ℝ, |u| < r → g u ≤ M) :
    ∀ x : ℝ, |x| < r → |g x - g 0| ≤ (2 * (M - g 0) / r) * |x| := by
  have h0_le : g 0 ≤ M := h_bdd 0 (by simpa using hr)
  have hM_nonneg : 0 ≤ M - g 0 := sub_nonneg.mpr h0_le
  have h_dyadic : ∀ (k : ℕ) (x : ℝ), |2 ^ k * x| < r →
      g x - g 0 ≤ (1 / 2 : ℝ) ^ k * (g (2 ^ k * x) - g 0) := by
    intro k
    induction k with
    | zero =>
      intro x _
      simp
    | succ k ih =>
      intro x hx
      have h2x_lt : |2 * x| < r := by
        have h1 : (2 : ℝ) ≤ 2 ^ (k + 1) := by
          rw [pow_succ']
          have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
          linarith
        have h_le : |2 * x| ≤ |2 ^ (k + 1) * x| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + 1))]
          exact mul_le_mul_of_nonneg_right h1 (abs_nonneg x)
        exact lt_of_le_of_lt h_le hx
      have h_step := h_mid (2 * x) 0 h2x_lt (by simpa using hr)
      have h_eq : (2 * x + 0) / 2 = x := by ring
      rw [h_eq] at h_step
      have h_step' : g x - g 0 ≤ (1 / 2 : ℝ) * (g (2 * x) - g 0) := by linarith
      have h_ih_arg : |2 ^ k * (2 * x)| < r := by
        have : 2 ^ k * (2 * x) = 2 ^ (k + 1) * x := by rw [pow_succ]; ring
        rwa [this]
      have h_ih := ih (2 * x) h_ih_arg
      have h_eq2 : 2 ^ k * (2 * x) = 2 ^ (k + 1) * x := by rw [pow_succ]; ring
      rw [h_eq2] at h_ih
      calc g x - g 0
          ≤ (1 / 2 : ℝ) * (g (2 * x) - g 0) := h_step'
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * (g (2 ^ (k + 1) * x) - g 0)) :=
            mul_le_mul_of_nonneg_left h_ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * (g (2 ^ (k + 1) * x) - g 0) := by rw [pow_succ']; ring
  have h_upper : ∀ x : ℝ, |x| < r → g x - g 0 ≤ (2 * (M - g 0) / r) * |x| := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    have hax_pos : 0 < |x| := abs_pos.mpr hx0
    have h_ex : ∃ n : ℕ, r ≤ 2 ^ n * |x| := by
      obtain ⟨n, hn⟩ := exists_nat_gt (r / |x|)
      refine ⟨n, ?_⟩
      have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : r / |x| < (2 : ℝ) ^ n := lt_trans hn h1
      exact ((div_lt_iff₀ hax_pos).mp h2).le
    let n := Nat.find h_ex
    have hn_spec : r ≤ 2 ^ n * |x| := Nat.find_spec h_ex
    have hn_pos : 0 < n := by
      by_contra h0
      push Not at h0
      have : n = 0 := Nat.eq_zero_of_le_zero h0
      rw [this, pow_zero, one_mul] at hn_spec
      linarith
    let k := n - 1
    have hk_lt_n : k < n := by omega
    have hk_not : ¬ r ≤ 2 ^ k * |x| := Nat.find_min h_ex hk_lt_n
    have hk_lt : |2 ^ k * x| < r := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
      exact lt_of_not_ge hk_not
    have hk_ge : r / 2 ≤ 2 ^ k * |x| := by
      have h_eq : 2 ^ n * |x| = 2 * (2 ^ k * |x|) := by
        have hn_eq : n = k + 1 := by omega
        rw [hn_eq, pow_succ']
        ring
      linarith
    have h_pow_bound : (1 / 2 : ℝ) ^ k ≤ 2 * |x| / r := by
      have h2k_pos : (0 : ℝ) < 2 ^ k := by positivity
      have h_inv : (1 / 2 : ℝ) ^ k = (2 ^ k)⁻¹ := by rw [one_div, inv_pow]
      rw [h_inv, inv_le_comm₀ h2k_pos (div_pos (mul_pos zero_lt_two hax_pos) hr),
          inv_div, div_le_iff₀ (mul_pos zero_lt_two hax_pos)]
      calc r = 2 * (r / 2) := by ring
        _ ≤ 2 * (2 ^ k * |x|) := by linarith
        _ = 2 ^ k * (2 * |x|) := by ring
    have hd := h_dyadic k x hk_lt
    have hg_le : g (2 ^ k * x) - g 0 ≤ M - g 0 := sub_le_sub_right (h_bdd _ hk_lt) _
    calc g x - g 0
        ≤ (1 / 2 : ℝ) ^ k * (g (2 ^ k * x) - g 0) := hd
      _ ≤ (1 / 2 : ℝ) ^ k * (M - g 0) :=
          mul_le_mul_of_nonneg_left hg_le (by positivity)
      _ ≤ (2 * |x| / r) * (M - g 0) :=
          mul_le_mul_of_nonneg_right h_pow_bound hM_nonneg
      _ = (2 * (M - g 0) / r) * |x| := by ring
  intro x hx
  have h_pos := h_upper x hx
  have h_neg := h_upper (-x) (by rwa [abs_neg])
  rw [abs_neg] at h_neg
  have h_refl := h_mid x (-x) hx (by rwa [abs_neg])
  have h0_eq : (x + -x) / 2 = 0 := by ring
  rw [h0_eq] at h_refl
  exact abs_le.mpr ⟨by linarith, h_pos⟩

/-- Shift a strictly positive-time configuration by any `s : ℝ` keeping all times `> 0`. -/
def shiftAnyPositiveTimeTestData
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (s : ℝ) (f : PositiveTimeTestData G Curv)
    (hs : ∀ i : Fin f.deg, 0 < toCoords (f.X i) 0 + s) :
    PositiveTimeTestData G Curv where
  deg := f.deg
  ops := f.ops
  X := euclideanShift s 0 f.X
  h_pos := fun i => by
    have h0 : toCoords (euclideanShift s 0 f.X i) 0 = toCoords (f.X i) 0 + s := by
      simp [euclideanShift, vec4, ofCoords, toCoords]
    rw [h0]
    exact hs i
  h_order := by
    refine ⟨fun i => ?_, fun a b hab => ?_⟩
    · have h0 : toCoords (euclideanShift s 0 f.X i) 0 = toCoords (f.X i) 0 + s := by
        simp [euclideanShift, vec4, ofCoords, toCoords]
      rw [h0]
      exact hs i
    · change toCoords (euclideanShift s 0 f.X a) 0 < toCoords (euclideanShift s 0 f.X b) 0
      have ha : toCoords (euclideanShift s 0 f.X a) 0 = toCoords (f.X a) 0 + s := by
        simp [euclideanShift, vec4, ofCoords, toCoords]
      have hb : toCoords (euclideanShift s 0 f.X b) 0 = toCoords (f.X b) 0 + s := by
        simp [euclideanShift, vec4, ofCoords, toCoords]
      rw [ha, hb]
      linarith [f.h_order.2 hab]

private theorem sesqOS_shiftAny_eq
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (f : PositiveTimeTestData G Curv)
    (s₁ s₂ : ℝ)
    (h1 : ∀ i : Fin f.deg, 0 < toCoords (f.X i) 0 + s₁)
    (h2 : ∀ i : Fin f.deg, 0 < toCoords (f.X i) 0 + s₂) :
    sesqOS os (shiftAnyPositiveTimeTestData s₁ f h1) (shiftAnyPositiveTimeTestData s₂ f h2) =
      os.schwinger (f.deg + f.deg)
        (safeReflectConcatLabels f.ops f.ops)
        (safeReflectConcatMixed f.X (euclideanShift (s₁ + s₂) 0 f.X)) := by
  unfold sesqOS osSesquilinearForm shiftAnyPositiveTimeTestData
  dsimp only
  have h_inv := os.os1_euclidean_invariance (f.deg + f.deg)
    (safeReflectConcatLabels f.ops f.ops)
    (1 : Matrix (Fin 4) (Fin 4) ℝ)
    (vec4 s₁ 0 0 0)
    (safeReflectConcatMixed (euclideanShift s₁ 0 f.X) (euclideanShift s₂ 0 f.X))
    (by simp) Matrix.det_one
    (safeReflectConcatMixed_pairwise_ne
      (shiftAnyPositiveTimeTestData s₁ f h1).h_pos
      (shiftAnyPositiveTimeTestData s₂ f h2).h_pos
      (strictlyTimeOrderedPos_pairwise_ne (shiftAnyPositiveTimeTestData s₁ f h1).h_order)
      (strictlyTimeOrderedPos_pairwise_ne (shiftAnyPositiveTimeTestData s₂ f h2).h_order))
  have h_ops :
      (fun i => match safeReflectConcatLabels f.ops f.ops i with
        | .localCurv P => .localCurv (Curv.transform 1 P)
        | .wilsonChar chi => .wilsonChar chi) =
      safeReflectConcatLabels f.ops f.ops := by
    ext i
    cases safeReflectConcatLabels f.ops f.ops i with
    | localCurv P => simp only [Curv.transform_id, LinearMap.id_apply]
    | wilsonChar chi => rfl
  have h_pts :
      (fun k => euclideanTransform (1 : Matrix (Fin 4) (Fin 4) ℝ) (vec4 s₁ 0 0 0)
        (safeReflectConcatMixed (euclideanShift s₁ 0 f.X) (euclideanShift s₂ 0 f.X) k)) =
      safeReflectConcatMixed f.X (euclideanShift (s₁ + s₂) 0 f.X) := by
    ext k μ
    change toCoords (vec4 s₁ 0 0 0) μ +
      ((1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec
        (toCoords (safeReflectConcatMixed (euclideanShift s₁ 0 f.X) (euclideanShift s₂ 0 f.X) k))) μ =
      toCoords (safeReflectConcatMixed f.X (euclideanShift (s₁ + s₂) 0 f.X) k) μ
    rw [Matrix.one_mulVec]
    unfold safeReflectConcatMixed
    split_ifs with hk
    · unfold timeReflect euclideanShift
      fin_cases μ <;> simp [vec4, ofCoords, toCoords]
    · unfold euclideanShift
      fin_cases μ <;> simp [vec4, ofCoords, toCoords]
      ring
  calc os.schwinger (f.deg + f.deg) (safeReflectConcatLabels f.ops f.ops)
        (safeReflectConcatMixed (euclideanShift s₁ 0 f.X) (euclideanShift s₂ 0 f.X))
    _ = os.schwinger (f.deg + f.deg)
          (fun i => match safeReflectConcatLabels f.ops f.ops i with
            | .localCurv P => .localCurv (Curv.transform 1 P)
            | .wilsonChar chi => .wilsonChar chi)
          (fun k => euclideanTransform (1 : Matrix (Fin 4) (Fin 4) ℝ) (vec4 s₁ 0 0 0)
            (safeReflectConcatMixed (euclideanShift s₁ 0 f.X) (euclideanShift s₂ 0 f.X) k)) :=
        h_inv.symm
    _ = os.schwinger (f.deg + f.deg) (safeReflectConcatLabels f.ops f.ops)
          (safeReflectConcatMixed f.X (euclideanShift (s₁ + s₂) 0 f.X)) :=
        congrArg₂ (os.schwinger (f.deg + f.deg)) h_ops h_pts

private theorem sesqOSHerm_shiftAny_eq_mid
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (f : PositiveTimeTestData G Curv)
    (s₁ s₂ : ℝ)
    (h1 : ∀ i : Fin f.deg, 0 < toCoords (f.X i) 0 + s₁)
    (h2 : ∀ i : Fin f.deg, 0 < toCoords (f.X i) 0 + s₂) :
    let hm : ∀ i : Fin f.deg, 0 < toCoords (f.X i) 0 + (s₁ + s₂) / 2 :=
      fun i => by linarith [h1 i, h2 i]
    sesqOSHerm os
      (Finsupp.single (shiftAnyPositiveTimeTestData s₁ f h1) 1)
      (Finsupp.single (shiftAnyPositiveTimeTestData s₂ f h2) 1) =
    sesqOSHerm os
      (Finsupp.single (shiftAnyPositiveTimeTestData ((s₁ + s₂) / 2) f hm) 1)
      (Finsupp.single (shiftAnyPositiveTimeTestData ((s₁ + s₂) / 2) f hm) 1) := by
  intro hm
  unfold sesqOSHerm
  simp only [sesqOSLinear_single_single, map_one, one_mul]
  rw [sesqOS_shiftAny_eq os f s₁ s₂ h1 h2,
      sesqOS_shiftAny_eq os f s₂ s₁ h2 h1,
      sesqOS_shiftAny_eq os f ((s₁ + s₂) / 2) ((s₁ + s₂) / 2) hm hm]
  have h_c1 : s₂ + s₁ = s₁ + s₂ := by ring
  have h_c2 : (s₁ + s₂) / 2 + (s₁ + s₂) / 2 = s₁ + s₂ := by ring
  rw [h_c1, h_c2]

theorem gnsCompletedSemigroup_apply_single
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (t : ℝ) (ht : 0 ≤ t) (f : PositiveTimeTestData G Curv) :
    gnsCompletedSemigroup os t ht (gnsSingleState os f) =
      gnsSingleState os (shiftPositiveTimeTestData t ht f) := by
  unfold gnsSingleState
  rw [gnsCompletedSemigroup_apply_coe, gnsLinearSemigroup_mk, shiftFormalPosTimeState_single]

private theorem shiftAny_zero_eq
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (f : PositiveTimeTestData G Curv)
    (h0 : ∀ i : Fin f.deg, 0 < toCoords (f.X i) 0 + 0) :
    shiftAnyPositiveTimeTestData 0 f h0 = f := by
  refine posTime_eq_of_eq rfl HEq.rfl ?_
  refine heq_of_eq ?_
  ext i μ
  fin_cases μ <;> simp [shiftAnyPositiveTimeTestData, euclideanShift, vec4, ofCoords, toCoords]

private theorem shiftAny_eq_of_eq
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (f : PositiveTimeTestData G Curv) {s₁ s₂ : ℝ} (hs : s₁ = s₂)
    (h1 : ∀ i : Fin f.deg, 0 < toCoords (f.X i) 0 + s₁)
    (h2 : ∀ i : Fin f.deg, 0 < toCoords (f.X i) 0 + s₂) :
    shiftAnyPositiveTimeTestData s₁ f h1 = shiftAnyPositiveTimeTestData s₂ f h2 := by
  subst hs; rfl

/-- Right continuity of `t ↦ T(t) |f⟩` at `t = 0⁺` for any single `PositiveTimeTestData f`. -/
theorem gnsCompletedSemigroup_tendsto_zero_single
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (f : PositiveTimeTestData G Curv) :
    Tendsto (fun t : ℝ => gnsCompletedSemigroupCurve os (gnsSingleState os f) t)
      (𝓝[≥] 0) (𝓝 (gnsSingleState os f)) := by
  by_cases hn0 : f.deg = 0
  · have h_eq : ∀ t : ℝ, gnsCompletedSemigroupCurve os (gnsSingleState os f) t =
        gnsSingleState os f := by
      intro t
      unfold gnsCompletedSemigroupCurve
      split_ifs with ht
      · rw [gnsCompletedSemigroup_apply_single]
        have h_sh : shiftPositiveTimeTestData t ht f = f := by
          refine posTime_eq_of_eq rfl HEq.rfl ?_
          refine heq_of_eq ?_
          ext i; exact Fin.elim0 (hn0 ▸ i)
        rw [h_sh]
      · rfl
    simp_rw [h_eq]
    exact tendsto_const_nhds
  have hn_pos : 0 < f.deg := Nat.pos_of_ne_zero hn0
  have h_univ_ne : (Finset.univ : Finset (Fin f.deg)).Nonempty :=
    ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  let δ : ℝ := Finset.univ.inf' h_univ_ne (fun i : Fin f.deg => toCoords (f.X i) 0)
  have hδ_pos : 0 < δ := by
    change 0 < Finset.univ.inf' h_univ_ne _
    rw [Finset.lt_inf'_iff]
    intro i _
    exact f.h_pos i
  have hδ_le : ∀ i : Fin f.deg, δ ≤ toCoords (f.X i) 0 :=
    fun i => Finset.inf'_le _ (Finset.mem_univ i)
  let r : ℝ := min δ 1
  have hr_pos : 0 < r := lt_min hδ_pos zero_lt_one
  have hr_le_δ : r ≤ δ := min_le_left δ 1
  have hr_le_one : r ≤ 1 := min_le_right δ 1
  have h_pos_half : ∀ (u : ℝ), |u| < r → ∀ i : Fin f.deg, 0 < toCoords (f.X i) 0 + u / 2 := by
    intro u hu i
    linarith [hδ_le i, hr_le_δ, (abs_lt.mp hu).1]
  let ψ : ℝ → ℝ := fun u =>
    if hu : |u| < r then
      ‖gnsSingleState os (shiftAnyPositiveTimeTestData (u / 2) f (h_pos_half u hu))‖ ^ 2
    else 0
  have hψ_nonneg : ∀ u : ℝ, 0 ≤ ψ u := by
    intro u; dsimp [ψ]; split_ifs <;> positivity
  have hψ_zero_eq : ψ 0 = ‖gnsSingleState os f‖ ^ 2 := by
    dsimp [ψ]
    rw [dite_eq_left (by simpa using hr_pos)]
    have h_sh0 : shiftAnyPositiveTimeTestData ((0 : ℝ) / 2) f
        (h_pos_half 0 (by simpa using hr_pos)) = f := by
      refine (shiftAny_eq_of_eq f (by ring : (0 : ℝ) / 2 = 0) _ (fun i => by linarith [f.h_pos i])).trans ?_
      exact shiftAny_zero_eq f _
    rw [h_sh0]
  have hψ_inner_eq : ∀ (s₁ s₂ : ℝ) (hs₁ : |2 * s₁| < r) (hs₂ : |2 * s₂| < r)
      (h1 : ∀ i : Fin f.deg, 0 < toCoords (f.X i) 0 + s₁)
      (h2 : ∀ i : Fin f.deg, 0 < toCoords (f.X i) 0 + s₂),
      (inner ℂ (gnsSingleState os (shiftAnyPositiveTimeTestData s₁ f h1))
               (gnsSingleState os (shiftAnyPositiveTimeTestData s₂ f h2))).re = ψ (s₁ + s₂) := by
    intro s₁ s₂ hs₁ hs₂ h1 h2
    have hsum : |s₁ + s₂| < r :=
      abs_lt.mpr ⟨by linarith [(abs_lt.mp hs₁).1, (abs_lt.mp hs₂).1],
                  by linarith [(abs_lt.mp hs₁).2, (abs_lt.mp hs₂).2]⟩
    rw [gnsSingleState_inner_eq, sesqOSHerm_shiftAny_eq_mid os f s₁ s₂ h1 h2]
    dsimp [ψ]
    rw [dite_eq_left hsum]
    change (sesqOSHerm os _ _).re = _
    rw [sesqOSHerm_self_re, sesqOSLinear_single_single]
    simp only [map_one, one_mul]
    rw [gnsSingleState_norm_sq_eq_sesqOS]
  have hψ_mid : ∀ u v : ℝ, |u| < r → |v| < r → ψ ((u + v) / 2) ^ 2 ≤ ψ u * ψ v := by
    intro u v hu hv
    have h_uv : |(u + v) / 2| < r :=
      abs_lt.mpr ⟨by linarith [(abs_lt.mp hu).1, (abs_lt.mp hv).1],
                  by linarith [(abs_lt.mp hu).2, (abs_lt.mp hv).2]⟩
    have h_in := hψ_inner_eq (u / 2) (v / 2)
      (by simpa [mul_div_cancel₀] using hu)
      (by simpa [mul_div_cancel₀] using hv)
      (h_pos_half u hu) (h_pos_half v hv)
    have h_eq : u / 2 + v / 2 = (u + v) / 2 := by ring
    rw [h_eq] at h_in
    have h_cs :
        (inner ℂ (gnsSingleState os (shiftAnyPositiveTimeTestData (u / 2) f (h_pos_half u hu)))
                 (gnsSingleState os (shiftAnyPositiveTimeTestData (v / 2) f (h_pos_half v hv)))).re ≤
        ‖gnsSingleState os (shiftAnyPositiveTimeTestData (u / 2) f (h_pos_half u hu))‖ *
        ‖gnsSingleState os (shiftAnyPositiveTimeTestData (v / 2) f (h_pos_half v hv))‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    rw [h_in] at h_cs
    have h_sq := pow_le_pow_left₀ (hψ_nonneg ((u + v) / 2)) h_cs 2
    rw [mul_pow] at h_sq
    dsimp [ψ] at h_sq ⊢
    rw [dite_eq_left hu, dite_eq_left hv]
    simpa [dite_eq_left h_uv] using h_sq
  by_cases hf0 : ‖gnsSingleState os f‖ = 0
  · have h_zero : gnsSingleState os f = 0 := norm_eq_zero.mp hf0
    rw [h_zero]
    have h_eq : ∀ t : ℝ, gnsCompletedSemigroupCurve os 0 t = 0 := by
      intro t; unfold gnsCompletedSemigroupCurve; split_ifs <;> simp
    simp_rw [h_eq]
    exact tendsto_const_nhds
  have hψ0_pos : 0 < ψ 0 := by
    rw [hψ_zero_eq]
    exact sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf0))
  have hψ_pos_on : ∀ u : ℝ, |u| < r → 0 < ψ u := by
    intro u hu
    have h_refl := hψ_mid u (-u) hu (by rwa [abs_neg])
    have h0_eq : (u + -u) / 2 = 0 := by ring
    rw [h0_eq] at h_refl
    have h_ne : ψ u ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h_refl
      linarith [sq_pos_of_pos hψ0_pos]
    exact lt_of_le_of_ne (hψ_nonneg u) (Ne.symm h_ne)
  -- Uniform pairwise separation bound ρ > 0 on (-r, r)
  let sep_i : Fin (f.deg + f.deg) → Fin (f.deg + f.deg) → ℝ := fun i j =>
    if i = j then r else |toCoords (safeReflectConcatMixed f.X f.X i) 0 -
                          toCoords (safeReflectConcatMixed f.X f.X j) 0|
  let p_ne : (Finset.univ : Finset (Fin (f.deg + f.deg) × Fin (f.deg + f.deg))).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  let ρ0 : ℝ := Finset.univ.inf' p_ne (fun p => sep_i p.1 p.2)
  have hρ0_pos : 0 < ρ0 := by
    change 0 < Finset.univ.inf' p_ne (fun p => sep_i p.1 p.2)
    rw [Finset.lt_inf'_iff]
    intro ⟨i, j⟩ _
    dsimp [sep_i]
    split_ifs with hij
    · exact hr_pos
    · refine abs_pos.mpr (sub_ne_zero.mpr ?_)
      unfold safeReflectConcatMixed
      split_ifs with hi hj
      · intro heq
        have h1 : toCoords (timeReflect (f.X ⟨f.deg - 1 - i.val, by omega⟩)) 0 =
            -toCoords (f.X ⟨f.deg - 1 - i.val, by omega⟩) 0 := by
          simp [timeReflect, vec4, ofCoords, toCoords]
        have h2 : toCoords (timeReflect (f.X ⟨f.deg - 1 - j.val, by omega⟩)) 0 =
            -toCoords (f.X ⟨f.deg - 1 - j.val, by omega⟩) 0 := by
          simp [timeReflect, vec4, ofCoords, toCoords]
        rw [h1, h2] at heq
        have hval : f.deg - 1 - i.val = f.deg - 1 - j.val :=
          congrArg Fin.val (f.h_order.2.injective (neg_injective heq))
        exact hij (Fin.ext (by omega))
      · intro heq
        have h1 : toCoords (timeReflect (f.X ⟨f.deg - 1 - i.val, by omega⟩)) 0 =
            -toCoords (f.X ⟨f.deg - 1 - i.val, by omega⟩) 0 := by
          simp [timeReflect, vec4, ofCoords, toCoords]
        rw [h1] at heq
        linarith [f.h_pos ⟨f.deg - 1 - i.val, by omega⟩, f.h_pos ⟨j.val - f.deg, by omega⟩]
      · intro heq
        have h2 : toCoords (timeReflect (f.X ⟨f.deg - 1 - j.val, by omega⟩)) 0 =
            -toCoords (f.X ⟨f.deg - 1 - j.val, by omega⟩) 0 := by
          simp [timeReflect, vec4, ofCoords, toCoords]
        rw [h2] at heq
        linarith [f.h_pos ⟨i.val - f.deg, by omega⟩, f.h_pos ⟨f.deg - 1 - j.val, by omega⟩]
      · intro heq
        have hval : i.val - f.deg = j.val - f.deg :=
          congrArg Fin.val (f.h_order.2.injective heq)
        exact hij (Fin.ext (by omega))
  let ρ : ℝ := min ρ0 δ
  have hρ_pos : 0 < ρ := lt_min hρ0_pos hδ_pos
  have hρ_sep : ∀ (u : ℝ) (hu : |u| < r) (i j : Fin (f.deg + f.deg)), i ≠ j →
      ρ ≤ ‖safeReflectConcatMixed (shiftAnyPositiveTimeTestData (u / 2) f (h_pos_half u hu)).X
              (shiftAnyPositiveTimeTestData (u / 2) f (h_pos_half u hu)).X i -
            safeReflectConcatMixed (shiftAnyPositiveTimeTestData (u / 2) f (h_pos_half u hu)).X
              (shiftAnyPositiveTimeTestData (u / 2) f (h_pos_half u hu)).X j‖ := by
    intro u hu i j hij
    let X_u := safeReflectConcatMixed (shiftAnyPositiveTimeTestData (u / 2) f (h_pos_half u hu)).X
      (shiftAnyPositiveTimeTestData (u / 2) f (h_pos_half u hu)).X
    have h_coord_le : |toCoords (X_u i) 0 - toCoords (X_u j) 0| ≤ ‖X_u i - X_u j‖ := by
      have := PiLp.norm_apply_le (p := 2) (X_u i - X_u j) 0
      simpa [Real.norm_eq_abs, toCoords] using this
    refine le_trans ?_ h_coord_le
    have hρ0_ij : ρ0 ≤ |toCoords (safeReflectConcatMixed f.X f.X i) 0 -
        toCoords (safeReflectConcatMixed f.X f.X j) 0| := by
      have h_mem := Finset.inf'_le (fun p : Fin (f.deg + f.deg) × Fin (f.deg + f.deg) => sep_i p.1 p.2)
        (Finset.mem_univ (i, j))
      simpa [sep_i, hij] using h_mem
    have hu_abs := abs_lt.mp hu
    dsimp [X_u, shiftAnyPositiveTimeTestData]
    unfold safeReflectConcatMixed at hρ0_ij ⊢
    by_cases hi : i.val < f.deg
    · by_cases hj : j.val < f.deg
      · simp only [dite_eq_left hi, dite_eq_left hj] at hρ0_ij ⊢
        have h_eq :
            toCoords (timeReflect (euclideanShift (u / 2) 0 f.X ⟨f.deg - 1 - i.val, by omega⟩)) 0 -
            toCoords (timeReflect (euclideanShift (u / 2) 0 f.X ⟨f.deg - 1 - j.val, by omega⟩)) 0 =
            toCoords (timeReflect (f.X ⟨f.deg - 1 - i.val, by omega⟩)) 0 -
            toCoords (timeReflect (f.X ⟨f.deg - 1 - j.val, by omega⟩)) 0 := by
          simp [timeReflect, euclideanShift, vec4, ofCoords, toCoords]
        rw [h_eq]
        exact le_trans (min_le_left _ _) hρ0_ij
      · simp only [dite_eq_left hi, dite_eq_right hj]
        have h_val :
            toCoords (timeReflect (euclideanShift (u / 2) 0 f.X ⟨f.deg - 1 - i.val, by omega⟩)) 0 -
            toCoords (euclideanShift (u / 2) 0 f.X ⟨j.val - f.deg, by omega⟩) 0 =
            -(toCoords (f.X ⟨f.deg - 1 - i.val, by omega⟩) 0 +
              toCoords (f.X ⟨j.val - f.deg, by omega⟩) 0 + u) := by
          simp [timeReflect, euclideanShift, vec4, ofCoords, toCoords]; ring
        rw [h_val, abs_neg, abs_of_pos (by linarith [hδ_le ⟨f.deg - 1 - i.val, by omega⟩, hδ_le ⟨j.val - f.deg, by omega⟩, hr_le_δ, hu_abs.1])]
        exact le_trans (min_le_right _ _) (by linarith [hδ_le ⟨f.deg - 1 - i.val, by omega⟩, hδ_le ⟨j.val - f.deg, by omega⟩, hr_le_δ, hu_abs.1])
    · by_cases hj : j.val < f.deg
      · simp only [dite_eq_right hi, dite_eq_left hj]
        have h_val :
            toCoords (euclideanShift (u / 2) 0 f.X ⟨i.val - f.deg, by omega⟩) 0 -
            toCoords (timeReflect (euclideanShift (u / 2) 0 f.X ⟨f.deg - 1 - j.val, by omega⟩)) 0 =
            toCoords (f.X ⟨i.val - f.deg, by omega⟩) 0 +
              toCoords (f.X ⟨f.deg - 1 - j.val, by omega⟩) 0 + u := by
          simp [timeReflect, euclideanShift, vec4, ofCoords, toCoords]; ring
        rw [h_val, abs_of_pos (by linarith [hδ_le ⟨i.val - f.deg, by omega⟩, hδ_le ⟨f.deg - 1 - j.val, by omega⟩, hr_le_δ, hu_abs.1])]
        exact le_trans (min_le_right _ _) (by linarith [hδ_le ⟨i.val - f.deg, by omega⟩, hδ_le ⟨f.deg - 1 - j.val, by omega⟩, hr_le_δ, hu_abs.1])
      · simp only [dite_eq_right hi, dite_eq_right hj] at hρ0_ij ⊢
        have h_eq :
            toCoords (euclideanShift (u / 2) 0 f.X ⟨i.val - f.deg, by omega⟩) 0 -
            toCoords (euclideanShift (u / 2) 0 f.X ⟨j.val - f.deg, by omega⟩) 0 =
            toCoords (f.X ⟨i.val - f.deg, by omega⟩) 0 -
            toCoords (f.X ⟨j.val - f.deg, by omega⟩) 0 := by
          simp [euclideanShift, vec4, ofCoords, toCoords]
        rw [h_eq]
        exact le_trans (min_le_left _ _) hρ0_ij
  -- Uniform OS0 upper bound B on (-r, r)
  obtain ⟨α, β, s, hα_pos, _, _, h_pt⟩ :=
    os.os0_temperedness (f.deg + f.deg) (safeReflectConcatLabels f.ops f.ops)
  let Rsum : ℝ := ∑ k : Fin (f.deg + f.deg), (‖safeReflectConcatMixed f.X f.X k‖ + 1) ^ 2
  let B : ℝ := max 1
    ((α ^ (f.deg + f.deg)) * ((Nat.factorial (f.deg + f.deg) : ℝ) ^ β) *
      (1 + Rsum) ^ (s * (f.deg + f.deg)) * (1 + (1 / ρ)) ^ (s * (f.deg + f.deg)))
  have hψ_bdd : ∀ u : ℝ, |u| < r → ψ u ≤ B := by
    intro u hu
    dsimp [ψ]
    rw [dite_eq_left hu, gnsSingleState_norm_sq_eq_sesqOS]
    let X_u := safeReflectConcatMixed (shiftAnyPositiveTimeTestData (u / 2) f (h_pos_half u hu)).X
      (shiftAnyPositiveTimeTestData (u / 2) f (h_pos_half u hu)).X
    have h_os0 := h_pt (f.deg + f.deg) id X_u ρ hρ_pos (hρ_sep u hu)
    have h_sum_le : ∑ k : Fin (f.deg + f.deg), ‖X_u k‖ ^ 2 ≤ Rsum := by
      apply Finset.sum_le_sum
      intro k _
      have hu_half : |u / 2| ≤ 1 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [(abs_lt.mp hu).2, hr_le_one]
      let shiftVec : EuclideanSpace4 :=
        if k.val < f.deg then vec4 (-(u / 2)) 0 0 0 else vec4 (u / 2) 0 0 0
      have h_eq : X_u k = safeReflectConcatMixed f.X f.X k + shiftVec := by
        ext μ
        dsimp [X_u, shiftAnyPositiveTimeTestData, shiftVec]
        unfold safeReflectConcatMixed
        split_ifs <;> fin_cases μ <;> simp [timeReflect, euclideanShift, vec4, ofCoords, toCoords]
        exact add_comm _ _
      have h_sv : ‖shiftVec‖ ≤ 1 := by
        dsimp [shiftVec]
        split_ifs
        · rw [norm_vec4_time_eq, abs_neg]; exact hu_half
        · rw [norm_vec4_time_eq]; exact hu_half
      exact pow_le_pow_left₀ (norm_nonneg _)
        (by rw [h_eq]; exact (norm_add_le _ _).trans (add_le_add_right h_sv _)) 2
    have h_step : (sesqOS os (shiftAnyPositiveTimeTestData (u / 2) f (h_pos_half u hu))
        (shiftAnyPositiveTimeTestData (u / 2) f (h_pos_half u hu))).re ≤
        α ^ (f.deg + f.deg) * (Nat.factorial (f.deg + f.deg) : ℝ) ^ β *
          (1 + ∑ k : Fin (f.deg + f.deg), ‖X_u k‖ ^ 2) ^ (s * (f.deg + f.deg)) *
          (1 + 1 / ρ) ^ (s * (f.deg + f.deg)) :=
      (Complex.re_le_norm _).trans h_os0
    refine h_step.trans (le_trans ?_ (le_max_right _ _))
    gcongr
  -- Continuity of ψ at 0 via midpoint convexity of g = log ∘ ψ
  let g : ℝ → ℝ := fun u => Real.log (ψ u)
  have hg_mid : ∀ u v : ℝ, |u| < r → |v| < r → g ((u + v) / 2) ≤ (g u + g v) / 2 := by
    intro u v hu hv
    have h_p_uv : 0 < ψ ((u + v) / 2) := hψ_pos_on _ (abs_lt.mpr
      ⟨by linarith [(abs_lt.mp hu).1, (abs_lt.mp hv).1],
       by linarith [(abs_lt.mp hu).2, (abs_lt.mp hv).2]⟩)
    have h_log := Real.log_le_log (sq_pos_of_pos h_p_uv) (hψ_mid u v hu hv)
    rw [Real.log_pow, Real.log_mul (hψ_pos_on u hu).ne' (hψ_pos_on v hv).ne'] at h_log
    dsimp [g]
    push_cast at h_log
    linarith
  have hg_bdd : ∀ u : ℝ, |u| < r → g u ≤ Real.log B := fun u hu =>
    Real.log_le_log (hψ_pos_on u hu) (hψ_bdd u hu)
  have hg_lip := midpoint_convex_lipschitz_at_zero hr_pos hg_mid hg_bdd
  have hg_cont : Tendsto g (𝓝 0) (𝓝 (g 0)) := by
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    let L : ℝ := 2 * (Real.log B - g 0) / r + 1
    have hL_pos : 0 < L := by
      have : 0 ≤ 2 * (Real.log B - g 0) / r :=
        div_nonneg (by linarith [hg_bdd 0 (by simpa using hr_pos)]) hr_pos.le
      linarith
    refine ⟨min r (ε / L), lt_min hr_pos (div_pos hε hL_pos), fun x hx => ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    rw [Real.dist_eq]
    have h_lt_r : |x| < r := lt_of_lt_of_le hx (min_le_left _ _)
    have h_lt_eps : |x| < ε / L := lt_of_lt_of_le hx (min_le_right _ _)
    have h_lip := hg_lip x h_lt_r
    have h_mul : (2 * (Real.log B - g 0) / r) * |x| ≤ L * |x| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x)
    exact lt_of_le_of_lt (h_lip.trans h_mul) ((lt_div_iff₀' hL_pos).mp h_lt_eps)
  have hψ_cont : Tendsto ψ (𝓝 0) (𝓝 (ψ 0)) := by
    have h_exp : Tendsto (fun u => Real.exp (g u)) (𝓝 0) (𝓝 (Real.exp (g 0))) :=
      (Real.continuous_exp.tendsto (g 0)).comp hg_cont
    rw [Real.exp_log hψ0_pos] at h_exp
    refine h_exp.congr' ?_
    filter_upwards [Metric.ball_mem_nhds 0 hr_pos] with u hu
    exact Real.exp_log (hψ_pos_on u (by simpa [Metric.mem_ball, Real.dist_eq] using hu))
  -- ‖T(t) |f⟩ - |f⟩‖² = ψ(2t) + ψ(0) - 2 ψ(t) → 0 as t → 0⁺
  have h_norm_sq_tendsto :
      Tendsto (fun t : ℝ => ‖gnsCompletedSemigroupCurve os (gnsSingleState os f) t -
          gnsSingleState os f‖ ^ 2) (𝓝[≥] 0) (𝓝 0) := by
    have h_rhs : Tendsto (fun t : ℝ => ψ (2 * t) + ψ 0 - 2 * ψ t) (𝓝[≥] 0) (𝓝 0) := by
      have h2t : Tendsto (fun t : ℝ => 2 * t) (𝓝[≥] 0) (𝓝 0) := by
        have : Tendsto (fun t : ℝ => 2 * t) (𝓝 (0 : ℝ)) (𝓝 (2 * 0)) := tendsto_id.const_mul (2 : ℝ)
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h1 : Tendsto (fun t : ℝ => ψ (2 * t)) (𝓝[≥] 0) (𝓝 (ψ 0)) := hψ_cont.comp h2t
      have h2 : Tendsto ψ (𝓝[≥] 0) (𝓝 (ψ 0)) := hψ_cont.mono_left nhdsWithin_le_nhds
      have h_comb := (h1.add (tendsto_const_nhds (x := ψ 0))).sub (h2.const_mul 2)
      rwa [show ψ 0 + ψ 0 - 2 * ψ 0 = 0 by ring] at h_comb
    refine h_rhs.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : (0 : ℝ) < r / 2))]
      with t ht_nn ht_lt
    have ht : 0 ≤ t := ht_nn
    have ht_lt' : t < r / 2 := ht_lt
    have h2t_r : |2 * t| < r := by rw [abs_of_nonneg (by linarith)]; linarith
    have h_curve : gnsCompletedSemigroupCurve os (gnsSingleState os f) t =
        gnsSingleState os (shiftAnyPositiveTimeTestData t f (fun i => by linarith [f.h_pos i])) := by
      simp only [gnsCompletedSemigroupCurve, dite_eq_left ht, gnsCompletedSemigroup_apply_single]
      rfl
    rw [h_curve]
    let ft := shiftAnyPositiveTimeTestData t f (fun i => by linarith [f.h_pos i])
    have h_expand : ‖gnsSingleState os ft - gnsSingleState os f‖ ^ 2 =
        ‖gnsSingleState os ft‖ ^ 2 - 2 * (inner ℂ (gnsSingleState os ft) (gnsSingleState os f)).re +
        ‖gnsSingleState os f‖ ^ 2 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right,
          inner_sub_right]
      change (inner ℂ (gnsSingleState os ft) (gnsSingleState os ft) -
              inner ℂ (gnsSingleState os ft) (gnsSingleState os f) -
              (inner ℂ (gnsSingleState os f) (gnsSingleState os ft) -
               inner ℂ (gnsSingleState os f) (gnsSingleState os f))).re = _
      simp only [Complex.sub_re]
      have h_sym : (inner ℂ (gnsSingleState os f) (gnsSingleState os ft)).re =
          (inner ℂ (gnsSingleState os ft) (gnsSingleState os f)).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      have h1 : (inner ℂ (gnsSingleState os ft) (gnsSingleState os ft)).re = ‖gnsSingleState os ft‖ ^ 2 :=
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (gnsSingleState os ft)).symm
      have h2 : (inner ℂ (gnsSingleState os f) (gnsSingleState os f)).re = ‖gnsSingleState os f‖ ^ 2 :=
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (gnsSingleState os f)).symm
      linarith
    have h_term1 : ‖gnsSingleState os ft‖ ^ 2 = ψ (2 * t) := by
      dsimp [ψ]
      rw [dite_eq_left h2t_r]
      have h_eq_ft : ft = shiftAnyPositiveTimeTestData (2 * t / 2) f (h_pos_half (2 * t) h2t_r) :=
        shiftAny_eq_of_eq f (by ring : t = 2 * t / 2) _ _
      rw [h_eq_ft]
    have h_term2 : (inner ℂ (gnsSingleState os ft) (gnsSingleState os f)).re = ψ t := by
      have hf_eq := (shiftAny_zero_eq f (fun i => by linarith [f.h_pos i])).symm
      conv_lhs => rw [hf_eq]
      have h := hψ_inner_eq t 0 h2t_r (by simpa using hr_pos)
        (fun i => by linarith [f.h_pos i]) (fun i => by linarith [f.h_pos i])
      simpa [add_zero] using h
    rw [h_expand, h_term1, h_term2, ← hψ_zero_eq]
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_sqrt := (Real.continuous_sqrt.tendsto 0).comp h_norm_sq_tendsto
  rw [Real.sqrt_zero] at h_sqrt
  exact h_sqrt.congr fun t => Real.sqrt_sq (norm_nonneg _)

/-- Right continuity of `t ↦ T(t) x` at `t = 0⁺` for every `x : GNSLinearPreHilbert os`. -/
theorem gnsCompletedSemigroup_tendsto_zero_linear
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (x : GNSLinearPreHilbert os) :
    Tendsto (fun t : ℝ => gnsCompletedSemigroupCurve os (gnsLinearToCompleted os x) t)
      (𝓝[≥] 0) (𝓝 (gnsLinearToCompleted os x)) := by
  refine Quotient.inductionOn x fun φ => ?_
  let mkQ : FormalPosTimeState G Curv → GNSCompletedHilbert os :=
    fun a => gnsLinearToCompleted os (Submodule.Quotient.mk a)
  change Tendsto (fun t : ℝ => gnsCompletedSemigroupCurve os (mkQ φ) t) (𝓝[≥] 0) (𝓝 (mkQ φ))
  refine Finsupp.induction_linear φ ?_ ?_ ?_
  · have h0 : mkQ 0 = 0 := by
      dsimp [mkQ]
      change gnsLinearToCompleted os 0 = 0
      exact map_zero _
    rw [h0]
    have h_eq : ∀ t : ℝ, gnsCompletedSemigroupCurve os 0 t = 0 := by
      intro t; unfold gnsCompletedSemigroupCurve; split_ifs <;> simp
    simp_rw [h_eq]
    exact tendsto_const_nhds
  · intro a b ha hb
    have h_add : mkQ (a + b) = mkQ a + mkQ b := by
      dsimp [mkQ]
      exact map_add _ _ _
    rw [h_add]
    have h_eq : ∀ t : ℝ,
        gnsCompletedSemigroupCurve os (mkQ a + mkQ b) t =
        gnsCompletedSemigroupCurve os (mkQ a) t + gnsCompletedSemigroupCurve os (mkQ b) t := by
      intro t; unfold gnsCompletedSemigroupCurve; split_ifs <;> simp
    simp_rw [h_eq]
    exact ha.add hb
  · intro f c
    have h_smul : mkQ (Finsupp.single f c) = c • gnsSingleState os f := by
      have h_eq : Finsupp.single f c = c • Finsupp.single f (1 : ℂ) := by
        ext g; simp [Finsupp.smul_single]
      dsimp [mkQ]
      rw [h_eq, Submodule.Quotient.mk_smul, map_smul]; rfl
    rw [h_smul]
    have h_eq : ∀ t : ℝ,
        gnsCompletedSemigroupCurve os (c • gnsSingleState os f) t =
        c • gnsCompletedSemigroupCurve os (gnsSingleState os f) t := by
      intro t; unfold gnsCompletedSemigroupCurve; split_ifs <;> simp
    simp_rw [h_eq]
    exact (gnsCompletedSemigroup_tendsto_zero_single os f).const_smul c

/-- **Unconditional Right Continuity at `0⁺` on all of `GNSCompletedHilbert os`**:
    `3ε`-argument using `‖gnsCompletedSemigroup os t ht‖ ≤ 1` and density of `gnsLinearToCompleted os`. -/
theorem gnsCompletedSemigroup_tendsto_zero
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : GNSCompletedHilbert os) :
    Tendsto (fun t : ℝ => gnsCompletedSemigroupCurve os ψ t) (𝓝[≥] 0) (𝓝 ψ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp (gnsLinearToCompleted_denseRange os) ψ (ε / 3) (by linarith)
  have h_x := Metric.tendsto_nhds.mp (gnsCompletedSemigroup_tendsto_zero_linear os x) (ε / 3) (by linarith)
  filter_upwards [self_mem_nhdsWithin, h_x] with t ht_nn htx
  have ht : 0 ≤ t := ht_nn
  rw [dist_eq_norm] at hx htx ⊢
  have h_split :
      gnsCompletedSemigroupCurve os ψ t - ψ =
      gnsCompletedSemigroup os t ht (ψ - gnsLinearToCompleted os x) +
      (gnsCompletedSemigroupCurve os (gnsLinearToCompleted os x) t - gnsLinearToCompleted os x) +
      (gnsLinearToCompleted os x - ψ) := by
    simp only [gnsCompletedSemigroupCurve, dite_eq_left ht, map_sub]
    abel
  rw [h_split]
  have h1 : ‖gnsCompletedSemigroup os t ht (ψ - gnsLinearToCompleted os x)‖ ≤
      ‖ψ - gnsLinearToCompleted os x‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (gnsCompletedSemigroup_norm_le_one os t ht) (norm_nonneg _)).trans_eq
        (one_mul _))
  have h_sym : ‖gnsLinearToCompleted os x - ψ‖ = ‖ψ - gnsLinearToCompleted os x‖ :=
    norm_sub_rev _ _
  have h_tri :
      ‖gnsCompletedSemigroup os t ht (ψ - gnsLinearToCompleted os x) +
        (gnsCompletedSemigroupCurve os (gnsLinearToCompleted os x) t - gnsLinearToCompleted os x) +
        (gnsLinearToCompleted os x - ψ)‖ ≤
      ‖gnsCompletedSemigroup os t ht (ψ - gnsLinearToCompleted os x)‖ +
        ‖gnsCompletedSemigroupCurve os (gnsLinearToCompleted os x) t - gnsLinearToCompleted os x‖ +
        ‖gnsLinearToCompleted os x - ψ‖ := by
    have h_ab := norm_add_le
      (gnsCompletedSemigroup os t ht (ψ - gnsLinearToCompleted os x) +
        (gnsCompletedSemigroupCurve os (gnsLinearToCompleted os x) t - gnsLinearToCompleted os x))
      (gnsLinearToCompleted os x - ψ)
    have h_a := norm_add_le
      (gnsCompletedSemigroup os t ht (ψ - gnsLinearToCompleted os x))
      (gnsCompletedSemigroupCurve os (gnsLinearToCompleted os x) t - gnsLinearToCompleted os x)
    linarith
  linarith

theorem gnsCompletedSemigroupCurve_add
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : GNSCompletedHilbert os)
    {t1 t2 : ℝ} (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) :
    gnsCompletedSemigroupCurve os ψ (t1 + t2) =
      gnsCompletedSemigroup os t1 ht1 (gnsCompletedSemigroupCurve os ψ t2) := by
  simp only [gnsCompletedSemigroupCurve, dite_eq_left (add_nonneg ht1 ht2), dite_eq_left ht2]
  have h_app := ContinuousLinearMap.ext_iff.mp (gnsCompletedSemigroup_add os t1 t2 ht1 ht2) ψ
  simpa [ContinuousLinearMap.comp_apply] using h_app

private theorem gnsCompletedSemigroup_eq_of_eq
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {t₁ t₂ : ℝ} (ht : t₁ = t₂) (h1 : 0 ≤ t₁) (h2 : 0 ≤ t₂) :
    gnsCompletedSemigroup os t₁ h1 = gnsCompletedSemigroup os t₂ h2 := by
  subst ht; rfl

/-- **Unconditional Strong Continuity of `gnsCompletedSemigroup os` on `[0, ∞)`**:
    For every `ψ ∈ GNSCompletedHilbert os`, the map `t ↦ T(t) ψ` is continuous on `Set.Ici 0`. -/
theorem gnsCompletedSemigroup_continuousOn
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : GNSCompletedHilbert os) :
    ContinuousOn (gnsCompletedSemigroupCurve os ψ) (Set.Ici 0) := by
  intro t ht_mem
  have ht : 0 ≤ t := ht_mem
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have h0 := Metric.tendsto_nhds.mp (gnsCompletedSemigroup_tendsto_zero os ψ) ε hε
  rw [eventually_nhdsWithin_iff] at h0
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp h0
  rw [eventually_nhdsWithin_iff]
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun s hs hs_mem => ?_⟩
  have hs_nn : 0 ≤ s := hs_mem
  rw [Real.dist_eq] at hs
  rw [dist_eq_norm]
  simp only [gnsCompletedSemigroupCurve, dite_eq_left ht, dite_eq_left hs_nn]
  by_cases h_le : t ≤ s
  · have h_sub_nn : 0 ≤ s - t := sub_nonneg.mpr h_le
    have h_eq : gnsCompletedSemigroup os s hs_nn ψ - gnsCompletedSemigroup os t ht ψ =
        gnsCompletedSemigroup os t ht (gnsCompletedSemigroup os (s - t) h_sub_nn ψ - ψ) := by
      rw [map_sub]
      congr 1
      have h_add := ContinuousLinearMap.ext_iff.mp (gnsCompletedSemigroup_add os t (s - t) ht h_sub_nn) ψ
      simp only [ContinuousLinearMap.comp_apply] at h_add
      rw [gnsCompletedSemigroup_eq_of_eq os (by ring : s = t + (s - t)) hs_nn (add_nonneg ht h_sub_nn), h_add]
    rw [h_eq]
    have h_dist_st : dist (s - t) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h_sub_nn]
      exact lt_of_le_of_lt (le_abs_self _) hs
    have h_bd := hδ h_dist_st h_sub_nn
    simp only [gnsCompletedSemigroupCurve, dite_eq_left h_sub_nn, dist_eq_norm] at h_bd
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (gnsCompletedSemigroup_norm_le_one os t ht) (norm_nonneg _)).trans_eq
        (one_mul _))).trans_lt h_bd
  · have h_sub_nn : 0 ≤ t - s := sub_nonneg.mpr (lt_of_not_ge h_le).le
    have h_eq : gnsCompletedSemigroup os s hs_nn ψ - gnsCompletedSemigroup os t ht ψ =
        -gnsCompletedSemigroup os s hs_nn (gnsCompletedSemigroup os (t - s) h_sub_nn ψ - ψ) := by
      rw [map_sub, neg_sub]
      congr 1
      have h_add := ContinuousLinearMap.ext_iff.mp (gnsCompletedSemigroup_add os s (t - s) hs_nn h_sub_nn) ψ
      simp only [ContinuousLinearMap.comp_apply] at h_add
      rw [gnsCompletedSemigroup_eq_of_eq os (by ring : t = s + (t - s)) ht (add_nonneg hs_nn h_sub_nn), h_add]
    rw [h_eq, norm_neg]
    have h_dist_ts : dist (t - s) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h_sub_nn]
      rw [abs_sub_comm, abs_of_nonneg h_sub_nn] at hs
      exact hs
    have h_bd := hδ h_dist_ts h_sub_nn
    simp only [gnsCompletedSemigroupCurve, dite_eq_left h_sub_nn, dist_eq_norm] at h_bd
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (gnsCompletedSemigroup_norm_le_one os s hs_nn) (norm_nonneg _)).trans_eq
        (one_mul _))).trans_lt h_bd

/-! ============================================================================
    PART II: INFINITESIMAL GENERATOR `H` ON `Dom(H) ⊆ GNSCompletedHilbert os`
    ============================================================================ -/

/-- The domain `Dom(H)` of the infinitesimal generator `H` of `gnsCompletedSemigroup os`. -/
def gnsHamiltonianDom
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    Submodule ℂ (GNSCompletedHilbert os) where
  carrier := {ψ | ∃ Hψ : GNSCompletedHilbert os,
    HasDerivWithinAt (gnsCompletedSemigroupCurve os ψ) (-Hψ) (Set.Ici 0) 0}
  zero_mem' := by
    refine ⟨0, ?_⟩
    have h_eq : gnsCompletedSemigroupCurve os 0 = fun _ => (0 : GNSCompletedHilbert os) := by
      ext t; unfold gnsCompletedSemigroupCurve; split_ifs <;> simp
    rw [h_eq, neg_zero]
    exact hasDerivWithinAt_const 0 (Set.Ici 0) 0
  add_mem' := by
    rintro φ ψ ⟨Hφ, hφ⟩ ⟨Hψ, hψ⟩
    refine ⟨Hφ + Hψ, ?_⟩
    have h_eq : gnsCompletedSemigroupCurve os (φ + ψ) =
        fun t => gnsCompletedSemigroupCurve os φ t + gnsCompletedSemigroupCurve os ψ t := by
      ext t; unfold gnsCompletedSemigroupCurve; split_ifs <;> simp
    rw [h_eq, neg_add]
    exact hφ.add hψ
  smul_mem' := by
    rintro c ψ ⟨Hψ, hψ⟩
    refine ⟨c • Hψ, ?_⟩
    have h_eq : gnsCompletedSemigroupCurve os (c • ψ) =
        fun t => c • gnsCompletedSemigroupCurve os ψ t := by
      ext t; unfold gnsCompletedSemigroupCurve; split_ifs <;> simp
    rw [h_eq, ← smul_neg]
    exact hψ.const_smul c

/-- Uniqueness of the right derivative defining `H ψ`. -/
theorem gnsHamiltonian_deriv_unique
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {ψ H₁ H₂ : GNSCompletedHilbert os}
    (h₁ : HasDerivWithinAt (gnsCompletedSemigroupCurve os ψ) (-H₁) (Set.Ici 0) 0)
    (h₂ : HasDerivWithinAt (gnsCompletedSemigroupCurve os ψ) (-H₂) (Set.Ici 0) 0) :
    H₁ = H₂ := by
  have hs1 := hasDerivWithinAt_iff_tendsto_slope.mp h₁
  have hs2 := hasDerivWithinAt_iff_tendsto_slope.mp h₂
  rw [ici_diff_zero] at hs1 hs2
  exact neg_injective (tendsto_nhds_unique hs1 hs2)

/-- The infinitesimal generator `H : Dom(H) →ₗ[ℂ] GNSCompletedHilbert os`. -/
noncomputable def gnsHamiltonian
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    gnsHamiltonianDom os →ₗ[ℂ] GNSCompletedHilbert os where
  toFun ψ := Classical.choose ψ.2
  map_add' φ ψ := by
    have hφ := Classical.choose_spec φ.2
    have hψ := Classical.choose_spec ψ.2
    have h_sum : HasDerivWithinAt
        (gnsCompletedSemigroupCurve os ((φ + ψ : gnsHamiltonianDom os) : GNSCompletedHilbert os))
        (-(Classical.choose φ.2 + Classical.choose ψ.2)) (Set.Ici 0) 0 := by
      have h_eq : gnsCompletedSemigroupCurve os
          ((φ + ψ : gnsHamiltonianDom os) : GNSCompletedHilbert os) =
          fun t => gnsCompletedSemigroupCurve os (φ : GNSCompletedHilbert os) t +
                   gnsCompletedSemigroupCurve os (ψ : GNSCompletedHilbert os) t := by
        ext t; unfold gnsCompletedSemigroupCurve; split_ifs <;> simp
      rw [h_eq, neg_add]
      exact hφ.add hψ
    exact gnsHamiltonian_deriv_unique os (Classical.choose_spec (φ + ψ).2) h_sum
  map_smul' c ψ := by
    have hψ := Classical.choose_spec ψ.2
    have h_sm : HasDerivWithinAt
        (gnsCompletedSemigroupCurve os ((c • ψ : gnsHamiltonianDom os) : GNSCompletedHilbert os))
        (-(c • Classical.choose ψ.2)) (Set.Ici 0) 0 := by
      have h_eq : gnsCompletedSemigroupCurve os
          ((c • ψ : gnsHamiltonianDom os) : GNSCompletedHilbert os) =
          fun t => c • gnsCompletedSemigroupCurve os (ψ : GNSCompletedHilbert os) t := by
        ext t; unfold gnsCompletedSemigroupCurve; split_ifs <;> simp
      rw [h_eq, ← smul_neg]
      exact hψ.const_smul c
    exact gnsHamiltonian_deriv_unique os (Classical.choose_spec (c • ψ).2) h_sm

theorem gnsHamiltonian_hasDerivWithinAt
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : gnsHamiltonianDom os) :
    HasDerivWithinAt (gnsCompletedSemigroupCurve os (ψ : GNSCompletedHilbert os))
      (-gnsHamiltonian os ψ) (Set.Ici 0) 0 :=
  Classical.choose_spec ψ.2

theorem gnsHamiltonian_eq_of_hasDerivWithinAt
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : gnsHamiltonianDom os) {v : GNSCompletedHilbert os}
    (hv : HasDerivWithinAt (gnsCompletedSemigroupCurve os (ψ : GNSCompletedHilbert os))
      (-v) (Set.Ici 0) 0) :
    gnsHamiltonian os ψ = v :=
  gnsHamiltonian_deriv_unique os (gnsHamiltonian_hasDerivWithinAt os ψ) hv

/-- The vacuum `Ω` lies in `Dom(H)` with `H Ω = 0`. -/
theorem gnsCompletedVacuum_mem_dom
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    gnsCompletedVacuum os ∈ gnsHamiltonianDom os := by
  refine ⟨0, ?_⟩
  have h_eq : gnsCompletedSemigroupCurve os (gnsCompletedVacuum os) =
      fun _ => gnsCompletedVacuum os := by
    ext t; unfold gnsCompletedSemigroupCurve
    split_ifs with ht
    · exact gnsCompletedSemigroup_vacuum os t ht
    · rfl
  rw [h_eq, neg_zero]
  exact hasDerivWithinAt_const 0 (Set.Ici 0) (gnsCompletedVacuum os)

theorem gnsHamiltonian_vacuum
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    gnsHamiltonian os ⟨gnsCompletedVacuum os, gnsCompletedVacuum_mem_dom os⟩ = 0 := by
  refine gnsHamiltonian_eq_of_hasDerivWithinAt os _ ?_
  have h_eq : gnsCompletedSemigroupCurve os (gnsCompletedVacuum os) =
      fun _ => gnsCompletedVacuum os := by
    ext t; unfold gnsCompletedSemigroupCurve
    split_ifs with ht
    · exact gnsCompletedSemigroup_vacuum os t ht
    · rfl
  rw [h_eq, neg_zero]
  exact hasDerivWithinAt_const 0 (Set.Ici 0) (gnsCompletedVacuum os)

/-- **Symmetry of `gnsHamiltonian os` on `Dom(H)`**: `⟪H φ, ψ⟫ = ⟪φ, H ψ⟫`. -/
theorem gnsHamiltonian_symmetric
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (φ ψ : gnsHamiltonianDom os) :
    inner ℂ (gnsHamiltonian os φ) (ψ : GNSCompletedHilbert os) =
      inner ℂ (φ : GNSCompletedHilbert os) (gnsHamiltonian os ψ) := by
  have hφ := gnsHamiltonian_hasDerivWithinAt os φ
  have hψ := gnsHamiltonian_hasDerivWithinAt os ψ
  let Lψ : GNSCompletedHilbert os →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ (ψ : GNSCompletedHilbert os)).restrictScalars ℝ)
  let Lφ : GNSCompletedHilbert os →L[ℝ] ℂ :=
    (innerSL ℂ (φ : GNSCompletedHilbert os)).restrictScalars ℝ
  have h_lhs : HasDerivWithinAt (fun t : ℝ => Lψ (gnsCompletedSemigroupCurve os (φ : _) t))
      (Lψ (-gnsHamiltonian os φ)) (Set.Ici 0) 0 :=
    Lψ.hasFDerivAt.comp_hasDerivWithinAt 0 hφ
  have h_rhs : HasDerivWithinAt (fun t : ℝ => Lφ (gnsCompletedSemigroupCurve os (ψ : _) t))
      (Lφ (-gnsHamiltonian os ψ)) (Set.Ici 0) 0 :=
    Lφ.hasFDerivAt.comp_hasDerivWithinAt 0 hψ
  have h_fun_eq : ∀ t ∈ Set.Ici (0 : ℝ),
      Lφ (gnsCompletedSemigroupCurve os (ψ : GNSCompletedHilbert os) t) =
      Lψ (gnsCompletedSemigroupCurve os (φ : GNSCompletedHilbert os) t) := by
    intro t ht
    have ht' : 0 ≤ t := ht
    change inner ℂ (φ : GNSCompletedHilbert os) (gnsCompletedSemigroupCurve os (ψ : GNSCompletedHilbert os) t) =
      starRingEnd ℂ (inner ℂ (ψ : GNSCompletedHilbert os) (gnsCompletedSemigroupCurve os (φ : GNSCompletedHilbert os) t))
    rw [inner_conj_symm]
    simp only [gnsCompletedSemigroupCurve, dite_eq_left ht']
    exact (gnsCompletedSemigroup_inner_symm os t ht' _ _).symm
  have h_rhs' := h_lhs.congr h_fun_eq (h_fun_eq 0 (Set.mem_Ici.mpr le_rfl))
  have hs1 := hasDerivWithinAt_iff_tendsto_slope.mp h_rhs'
  have hs2 := hasDerivWithinAt_iff_tendsto_slope.mp h_rhs
  rw [ici_diff_zero] at hs1 hs2
  have h_val : Lψ (-gnsHamiltonian os φ) = Lφ (-gnsHamiltonian os ψ) :=
    tendsto_nhds_unique hs1 hs2
  change starRingEnd ℂ (inner ℂ (ψ : GNSCompletedHilbert os) (-gnsHamiltonian os φ)) =
    inner ℂ (φ : GNSCompletedHilbert os) (-gnsHamiltonian os ψ) at h_val
  rw [inner_neg_right, map_neg, inner_neg_right, inner_conj_symm] at h_val
  exact neg_injective h_val

/-- **Non-negativity of `gnsHamiltonian os` on `Dom(H)`**: `0 ≤ Re ⟪ψ, H ψ⟫`. -/
theorem gnsHamiltonian_nonneg
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : gnsHamiltonianDom os) :
    0 ≤ (inner ℂ (ψ : GNSCompletedHilbert os) (gnsHamiltonian os ψ)).re := by
  let Lre : GNSCompletedHilbert os →L[ℝ] ℝ :=
    Complex.reCLM.comp ((innerSL ℂ (ψ : GNSCompletedHilbert os)).restrictScalars ℝ)
  have h_in : HasDerivWithinAt
      (fun t : ℝ => Lre (gnsCompletedSemigroupCurve os (ψ : GNSCompletedHilbert os) t))
      (Lre (-gnsHamiltonian os ψ)) (Set.Ici 0) 0 :=
    Lre.hasFDerivAt.comp_hasDerivWithinAt 0 (gnsHamiltonian_hasDerivWithinAt os ψ)
  have h_slope := hasDerivWithinAt_iff_tendsto_slope.mp h_in
  rw [ici_diff_zero] at h_slope
  have h_nonpos : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      slope (fun s : ℝ => Lre (gnsCompletedSemigroupCurve os (ψ : GNSCompletedHilbert os) s)) 0 t ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht_pos
    have ht : 0 ≤ t := ht_pos.le
    rw [slope_def_field, sub_zero, gnsCompletedSemigroupCurve_zero]
    change ((inner ℂ (ψ : GNSCompletedHilbert os) (gnsCompletedSemigroupCurve os (ψ : GNSCompletedHilbert os) t)).re -
        (inner ℂ (ψ : GNSCompletedHilbert os) (ψ : GNSCompletedHilbert os)).re) / t ≤ 0
    simp only [gnsCompletedSemigroupCurve, dite_eq_left ht]
    have h_cs : (inner ℂ (ψ : GNSCompletedHilbert os) (gnsCompletedSemigroup os t ht (ψ : GNSCompletedHilbert os))).re ≤
        ‖(ψ : GNSCompletedHilbert os)‖ ^ 2 := by
      have h1 := (Complex.re_le_norm _).trans
        (norm_inner_le_norm (𝕜 := ℂ) (ψ : GNSCompletedHilbert os)
          (gnsCompletedSemigroup os t ht (ψ : GNSCompletedHilbert os)))
      have h2 : ‖gnsCompletedSemigroup os t ht (ψ : GNSCompletedHilbert os)‖ ≤ ‖(ψ : GNSCompletedHilbert os)‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul_of_nonneg_right (gnsCompletedSemigroup_norm_le_one os t ht) (norm_nonneg _)).trans_eq
            (one_mul _))
      calc (inner ℂ (ψ : GNSCompletedHilbert os) (gnsCompletedSemigroup os t ht (ψ : GNSCompletedHilbert os))).re
          ≤ ‖(ψ : GNSCompletedHilbert os)‖ * ‖gnsCompletedSemigroup os t ht (ψ : GNSCompletedHilbert os)‖ := h1
        _ ≤ ‖(ψ : GNSCompletedHilbert os)‖ * ‖(ψ : GNSCompletedHilbert os)‖ := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = ‖(ψ : GNSCompletedHilbert os)‖ ^ 2 := (sq _).symm
    have h_self : (inner ℂ (ψ : GNSCompletedHilbert os) (ψ : GNSCompletedHilbert os)).re =
        ‖(ψ : GNSCompletedHilbert os)‖ ^ 2 :=
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (ψ : GNSCompletedHilbert os)).symm
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) ht
  have h_le : Lre (-gnsHamiltonian os ψ) ≤ 0 := le_of_tendsto h_slope h_nonpos
  change (inner ℂ (ψ : GNSCompletedHilbert os) (-gnsHamiltonian os ψ)).re ≤ 0 at h_le
  rw [inner_neg_right, Complex.neg_re] at h_le
  linarith

/-- Invariance of `Dom(H)` under `T(s)` and commutation `H (T(s) ψ) = T(s) (H ψ)`. -/
theorem gnsHamiltonian_semigroup_comm
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (s : ℝ) (hs : 0 ≤ s) (ψ : gnsHamiltonianDom os) :
    ∃ h_mem : gnsCompletedSemigroup os s hs (ψ : GNSCompletedHilbert os) ∈ gnsHamiltonianDom os,
      gnsHamiltonian os ⟨gnsCompletedSemigroup os s hs (ψ : GNSCompletedHilbert os), h_mem⟩ =
        gnsCompletedSemigroup os s hs (gnsHamiltonian os ψ) := by
  let Ts : GNSCompletedHilbert os →L[ℝ] GNSCompletedHilbert os :=
    (gnsCompletedSemigroup os s hs).restrictScalars ℝ
  have h_d := Ts.hasFDerivAt.comp_hasDerivWithinAt 0 (gnsHamiltonian_hasDerivWithinAt os ψ)
  have h_eq : ∀ t ∈ Set.Ici (0 : ℝ),
      gnsCompletedSemigroupCurve os (gnsCompletedSemigroup os s hs (ψ : _)) t =
      Ts (gnsCompletedSemigroupCurve os (ψ : _) t) := by
    intro t ht
    have ht' : 0 ≤ t := ht
    simp only [gnsCompletedSemigroupCurve, dite_eq_left ht']
    change gnsCompletedSemigroup os t ht' (gnsCompletedSemigroup os s hs (ψ : _)) =
      gnsCompletedSemigroup os s hs (gnsCompletedSemigroup os t ht' (ψ : _))
    have h1 := ContinuousLinearMap.ext_iff.mp (gnsCompletedSemigroup_add os t s ht' hs) (ψ : _)
    have h2 := ContinuousLinearMap.ext_iff.mp (gnsCompletedSemigroup_add os s t hs ht') (ψ : _)
    simp only [ContinuousLinearMap.comp_apply] at h1 h2
    rw [← h1, ← h2, gnsCompletedSemigroup_eq_of_eq os (add_comm t s) (add_nonneg ht' hs) (add_nonneg hs ht')]
  have h_d' : HasDerivWithinAt
      (gnsCompletedSemigroupCurve os (gnsCompletedSemigroup os s hs (ψ : _)))
      (-(gnsCompletedSemigroup os s hs (gnsHamiltonian os ψ))) (Set.Ici 0) 0 := by
    have h_map : Ts (-gnsHamiltonian os ψ) = -(gnsCompletedSemigroup os s hs (gnsHamiltonian os ψ)) :=
      map_neg Ts _
    rw [← h_map]
    exact h_d.congr h_eq (h_eq 0 (Set.mem_Ici.mpr le_rfl))
  have h_mem : gnsCompletedSemigroup os s hs (ψ : _) ∈ gnsHamiltonianDom os := ⟨_, h_d'⟩
  exact ⟨h_mem, gnsHamiltonian_eq_of_hasDerivWithinAt os ⟨_, h_mem⟩ h_d'⟩

/-! ============================================================================
    PART III: UNCONDITIONAL SEMIGROUP AVERAGES & DENSITY OF `Dom(H)`
    ============================================================================ -/

/-- Semigroup time average `A_a(w) = ∫ t in 0..a, T(t) w dt` for `a ≥ 0`. -/
noncomputable def semigroupAvg
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (w : GNSCompletedHilbert os) (a : ℝ) : GNSCompletedHilbert os :=
  ∫ t in (0 : ℝ)..a, gnsCompletedSemigroupCurve os w t

private theorem right_deriv_integral_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E} (hF : ContinuousOn F (Set.Ici 0))
    {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (fun h : ℝ => ∫ u in (0 : ℝ)..(x + h), F u) (F x) (Set.Ici 0) 0 := by
  have h_int : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable F volume a b := fun a b ha hb =>
    (hF.mono (uIcc_subset_Ici_of_nonneg ha hb)).intervalIntegrable
  rw [hasDerivWithinAt_iff_tendsto_slope, ici_diff_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hF x hx) (ε / 2) (by linarith)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)] with h hh_pos hh_lt
  have hh_nn : 0 ≤ h := hh_pos.le
  have h_split := intervalIntegral.integral_add_adjacent_intervals
    (h_int 0 x le_rfl hx) (h_int x (x + h) hx (by linarith))
  have h_sub : (∫ u in (0 : ℝ)..(x + h), F u) - (∫ u in (0 : ℝ)..(x + 0), F u) =
      ∫ u in x..(x + h), F u := by
    rw [add_zero, ← h_split, add_sub_cancel_left]
  rw [slope_def_module, sub_zero, h_sub]
  have h_const : h⁻¹ • (∫ u in x..(x + h), F x) = F x := by
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ hh_pos.ne', one_smul]
  rw [dist_eq_norm, ← h_const, ← smul_sub,
      ← intervalIntegral.integral_sub (h_int x (x + h) hx (by linarith)) intervalIntegrable_const,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh_pos)]
  have hh_lt' : h < δ := hh_lt
  have h_bd : ‖∫ u in x..(x + h), (F u - F x)‖ ≤ (ε / 2) * |(x + h) - x| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [Set.uIoc_of_le (by linarith : x ≤ x + h)] at hu
    have hu_nn : 0 ≤ u := by linarith [hu.1]
    have hd : dist u x < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith [hu.1])]
      linarith [hu.2]
    have := hδ hu_nn hd
    rw [dist_eq_norm] at this
    exact this.le
  rw [add_sub_cancel_left, abs_of_pos hh_pos] at h_bd
  have hh_ne : h ≠ 0 := (Set.mem_Ioi.mp hh_pos).ne'
  calc h⁻¹ * ‖∫ u in x..(x + h), (F u - F x)‖
      ≤ h⁻¹ * ((ε / 2) * h) := mul_le_mul_of_nonneg_left h_bd (inv_nonneg.mpr hh_nn)
    _ = ε / 2 := by field_simp [hh_ne]
    _ < ε := by linarith

/-- **Fundamental Theorem of Calculus for `semigroupAvg`**:
    For every `w ∈ GNSCompletedHilbert os` and `a ≥ 0`, `A_a(w) ∈ Dom(H)` and
    `H (A_a(w)) = w - T(a) w`. -/
theorem semigroupAvg_mem_dom_and_H
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (w : GNSCompletedHilbert os) {a : ℝ} (ha : 0 ≤ a) :
    ∃ h_mem : semigroupAvg os w a ∈ gnsHamiltonianDom os,
      gnsHamiltonian os ⟨semigroupAvg os w a, h_mem⟩ =
        w - gnsCompletedSemigroup os a ha w := by
  have h_cont : ContinuousOn (gnsCompletedSemigroupCurve os w) (Set.Ici 0) :=
    gnsCompletedSemigroup_continuousOn os w
  have h_int : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      IntervalIntegrable (gnsCompletedSemigroupCurve os w) volume x y := fun x y hx hy =>
    (h_cont.mono (uIcc_subset_Ici_of_nonneg hx hy)).intervalIntegrable
  have h_shift_eq : ∀ h ∈ Set.Ici (0 : ℝ),
      gnsCompletedSemigroupCurve os (semigroupAvg os w a) h =
        (∫ u in (0 : ℝ)..(a + h), gnsCompletedSemigroupCurve os w u) -
        (∫ u in (0 : ℝ)..(0 + h), gnsCompletedSemigroupCurve os w u) := by
    intro h hh_mem
    have hh : 0 ≤ h := hh_mem
    rw [zero_add, semigroupAvg]
    change (if ht : 0 ≤ h then gnsCompletedSemigroup os h ht _ else _) = _
    rw [dite_eq_left hh]
    rw [← (gnsCompletedSemigroup os h hh).intervalIntegral_comp_comm (h_int 0 a le_rfl ha)]
    have h_congr :
        (∫ t in (0 : ℝ)..a, gnsCompletedSemigroup os h hh (gnsCompletedSemigroupCurve os w t)) =
        (∫ t in (0 : ℝ)..a, gnsCompletedSemigroupCurve os w (t + h)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le ha] at ht
      rw [← gnsCompletedSemigroupCurve_add os w hh ht.1, add_comm]
    rw [h_congr, intervalIntegral.integral_comp_add_right, zero_add]
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (h_int 0 h le_rfl hh) (h_int h (a + h) hh (by linarith)))
  have h_ftca := right_deriv_integral_at h_cont ha
  have h_ftc0 := right_deriv_integral_at h_cont le_rfl
  rw [gnsCompletedSemigroupCurve_zero] at h_ftc0
  have h_ta : gnsCompletedSemigroupCurve os w a = gnsCompletedSemigroup os a ha w := by
    simp only [gnsCompletedSemigroupCurve, dite_eq_left ha]
  rw [h_ta] at h_ftca
  have h_deriv : HasDerivWithinAt (gnsCompletedSemigroupCurve os (semigroupAvg os w a))
      (-(w - gnsCompletedSemigroup os a ha w)) (Set.Ici 0) 0 := by
    have h_sub := h_ftca.sub h_ftc0
    rw [show gnsCompletedSemigroup os a ha w - w = -(w - gnsCompletedSemigroup os a ha w) by abel] at h_sub
    exact h_sub.congr h_shift_eq (h_shift_eq 0 (Set.mem_Ici.mpr le_rfl))
  have h_mem : semigroupAvg os w a ∈ gnsHamiltonianDom os := ⟨_, h_deriv⟩
  exact ⟨h_mem, gnsHamiltonian_eq_of_hasDerivWithinAt os ⟨_, h_mem⟩ h_deriv⟩

/-- **Density of `Dom(H)` in `GNSCompletedHilbert os`**:
    For every `w`, `a⁻¹ • semigroupAvg os w a ∈ Dom(H)` and converges to `w` as `a → 0⁺`. -/
theorem gnsHamiltonianDom_dense
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    Dense (gnsHamiltonianDom os : Set (GNSCompletedHilbert os)) := by
  intro w
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h0 := Metric.tendsto_nhds.mp (gnsCompletedSemigroup_tendsto_zero os w) (ε / 2) (by linarith)
  rw [eventually_nhdsWithin_iff] at h0
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp h0
  let a : ℝ := δ / 2
  have ha_pos : 0 < a := div_pos hδ_pos zero_lt_two
  have h_mem : ((a⁻¹ : ℝ) : ℂ) • semigroupAvg os w a ∈ gnsHamiltonianDom os :=
    (gnsHamiltonianDom os).smul_mem _ (semigroupAvg_mem_dom_and_H os w ha_pos.le).1
  refine ⟨((a⁻¹ : ℝ) : ℂ) • semigroupAvg os w a, h_mem, ?_⟩
  rw [dist_eq_norm]
  have h_eq : w - ((a⁻¹ : ℝ) : ℂ) • semigroupAvg os w a =
      a⁻¹ • ∫ t in (0 : ℝ)..a, (w - gnsCompletedSemigroupCurve os w t) := by
    have h_int_T : IntervalIntegrable (gnsCompletedSemigroupCurve os w) volume 0 a :=
      ((gnsCompletedSemigroup_continuousOn os w).mono (uIcc_subset_Ici_of_nonneg le_rfl ha_pos.le)).intervalIntegrable
    rw [intervalIntegral.integral_sub intervalIntegrable_const h_int_T,
        intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul,
        inv_mul_cancel₀ ha_pos.ne', one_smul]
    rfl
  rw [h_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le)]
  have h_int_bd :
      ‖∫ t in (0 : ℝ)..a, (w - gnsCompletedSemigroupCurve os w t)‖ ≤ (ε / 2) * |a - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le ha_pos.le] at ht
    have ht_lt : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]
      have ht2 : t ≤ a := ht.2
      dsimp [a] at ht2
      linarith
    have h_bd := hδ ht_lt ht.1.le
    rw [dist_eq_norm, norm_sub_rev] at h_bd
    exact h_bd.le
  rw [sub_zero, abs_of_pos ha_pos] at h_int_bd
  calc a⁻¹ * ‖∫ t in (0 : ℝ)..a, (w - gnsCompletedSemigroupCurve os w t)‖
      ≤ a⁻¹ * ((ε / 2) * a) := mul_le_mul_of_nonneg_left h_int_bd (inv_nonneg.mpr ha_pos.le)
    _ = ε / 2 := by field_simp [ha_pos.ne']
    _ < ε := by linarith

/-- Smooth/weighted semigroup average `∫ t in 0..1, φ(t) • T(t) w dt`. -/
noncomputable def semigroupWeightedAvg
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (φ : ℝ → ℝ) (w : GNSCompletedHilbert os) : GNSCompletedHilbert os :=
  ∫ t in (0 : ℝ)..1, (φ t : ℂ) • gnsCompletedSemigroupCurve os w t

/-- **C¹ Weighted Semigroup Average lies in `Dom(H)`**:
    For any `C¹` weight `φ` vanishing at `0` and `1`, `∫₀¹ φ(t) T(t) w dt ∈ Dom(H)`
    with `H (∫₀¹ φ(t) T(t) w dt) = ∫₀¹ φ'(t) T(t) w dt`. -/
theorem semigroupWeightedAvg_mem_dom_and_H
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (φ φ' : ℝ → ℝ)
    (hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hφ'_cont : ContinuousOn φ' (Set.Icc 0 1))
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0)
    (w : GNSCompletedHilbert os) :
    ∃ h_mem : semigroupWeightedAvg os φ w ∈ gnsHamiltonianDom os,
      gnsHamiltonian os ⟨semigroupWeightedAvg os φ w, h_mem⟩ =
        semigroupWeightedAvg os φ' w := by
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
  have h_T_cont : ContinuousOn (gnsCompletedSemigroupCurve os w) (Set.Ici 0) :=
    gnsCompletedSemigroup_continuousOn os w
  have h_slope : Tendsto
      (fun h : ℝ => h⁻¹ • (gnsCompletedSemigroupCurve os (semigroupWeightedAvg os φ w) h -
        semigroupWeightedAvg os φ w))
      (𝓝[>] 0) (𝓝 (-semigroupWeightedAvg os φ' w)) := by
    have h_int_w : IntervalIntegrable
        (fun t : ℝ => (φ t : ℂ) • gnsCompletedSemigroupCurve os w t) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact (Complex.continuous_ofReal.comp_continuousOn hφ_cont).smul
        (h_T_cont.mono fun t ht => ht.1)
    have h_int_w' : IntervalIntegrable
        (fun t : ℝ => (φ' t : ℂ) • gnsCompletedSemigroupCurve os w t) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact (Complex.continuous_ofReal.comp_continuousOn hφ'_cont).smul
        (h_T_cont.mono fun t ht => ht.1)
    rw [Metric.tendsto_nhds]
    intro ε hε
    let M_T : ℝ := ‖w‖ + 1
    have h_MT_pos : 0 < M_T := by positivity
    have h_bound_T : ∀ t : ℝ, 0 ≤ t → ‖gnsCompletedSemigroupCurve os w t‖ ≤ M_T := by
      intro t ht
      simp only [gnsCompletedSemigroupCurve, dite_eq_left ht]
      have h_le : ‖gnsCompletedSemigroup os t ht w‖ ≤ ‖w‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul_of_nonneg_right (gnsCompletedSemigroup_norm_le_one os t ht) (norm_nonneg _)).trans_eq
            (one_mul _))
      linarith
    have h_uc : UniformContinuousOn φ' (Set.Icc 0 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hφ'_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp h_uc (ε / (4 * M_T)) (by positivity)
    obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ'_cont
    let C_bd : ℝ := max C' 1
    have hC_pos : 0 < C_bd := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let h_max : ℝ := min (1 / 2 : ℝ) (min δ (ε / (8 * C_bd * M_T)))
    have h_h_max : 0 < h_max := lt_min (by norm_num) (lt_min hδ_pos (by positivity))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds h_h_max)]
      with h hh_pos hh_lt
    have hh_nn : 0 ≤ h := hh_pos.le
    have hh_lt' : h < h_max := hh_lt
    have hh_half : h < 1 / 2 := lt_of_lt_of_le hh_lt' (min_le_left _ _)
    have hh_δ : h < δ := lt_of_lt_of_le hh_lt' (le_trans (min_le_right _ _) (min_le_left _ _))
    have hh_C : h < ε / (8 * C_bd * M_T) :=
      lt_of_lt_of_le hh_lt' (le_trans (min_le_right _ _) (min_le_right _ _))
    have h_Th : gnsCompletedSemigroupCurve os (semigroupWeightedAvg os φ w) h =
        ∫ u in h..(1 + h), (φ (u - h) : ℂ) • gnsCompletedSemigroupCurve os w u := by
      have h_lhs : gnsCompletedSemigroupCurve os (semigroupWeightedAvg os φ w) h =
          gnsCompletedSemigroup os h hh_nn
            (∫ t in (0 : ℝ)..1, (φ t : ℂ) • gnsCompletedSemigroupCurve os w t) := by
        simp only [gnsCompletedSemigroupCurve, dite_eq_left hh_nn, semigroupWeightedAvg]
      rw [h_lhs, ← (gnsCompletedSemigroup os h hh_nn).intervalIntegral_comp_comm h_int_w]
      have h_cg : (∫ t in (0 : ℝ)..1,
            gnsCompletedSemigroup os h hh_nn ((φ t : ℂ) • gnsCompletedSemigroupCurve os w t)) =
          (∫ t in (0 : ℝ)..1, (φ t : ℂ) • gnsCompletedSemigroupCurve os w (t + h)) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le zero_le_one] at ht
        rw [map_smul, ← gnsCompletedSemigroupCurve_add os w hh_nn ht.1, add_comm]
      rw [h_cg]
      have h_sub := intervalIntegral.integral_comp_add_right
        (fun u : ℝ => (φ (u - h) : ℂ) • gnsCompletedSemigroupCurve os w u) h (a := 0) (b := 1)
      simpa [zero_add, add_sub_cancel_right] using h_sub
    have h_int_sub_lo : IntervalIntegrable
        (fun u : ℝ => (φ (u - h) : ℂ) • gnsCompletedSemigroupCurve os w u) volume h 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      have h_comp : ContinuousOn (fun u => φ (u - h)) (Set.Icc h 1) :=
        hφ_cont.comp (continuous_id.sub continuous_const).continuousOn
          (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      exact (Complex.continuous_ofReal.comp_continuousOn h_comp).smul
        (h_T_cont.mono fun u hu => le_trans hh_nn hu.1)
    have h_int_sub_hi : IntervalIntegrable
        (fun u : ℝ => (φ (u - h) : ℂ) • gnsCompletedSemigroupCurve os w u) volume 1 (1 + h) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      have h_comp : ContinuousOn (fun u => φ (u - h)) (Set.Icc 1 (1 + h)) :=
        hφ_cont.comp (continuous_id.sub continuous_const).continuousOn
          (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      exact (Complex.continuous_ofReal.comp_continuousOn h_comp).smul
        (h_T_cont.mono fun u hu => le_trans zero_le_one hu.1)
    have h_int_orig_lo : IntervalIntegrable
        (fun u : ℝ => (φ u : ℂ) • gnsCompletedSemigroupCurve os w u) volume 0 h :=
      h_int_w.mono_set (by rw [Set.uIcc_of_le hh_nn, Set.uIcc_of_le zero_le_one]; intro u hu; exact ⟨hu.1, by linarith [hu.2]⟩)
    have h_int_orig_hi : IntervalIntegrable
        (fun u : ℝ => (φ u : ℂ) • gnsCompletedSemigroupCurve os w u) volume h 1 :=
      h_int_w.mono_set (by rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le zero_le_one]; intro u hu; exact ⟨by linarith [hu.1], hu.2⟩)
    have h_int_p_lo : IntervalIntegrable
        (fun u : ℝ => (φ' u : ℂ) • gnsCompletedSemigroupCurve os w u) volume 0 h :=
      h_int_w'.mono_set (by rw [Set.uIcc_of_le hh_nn, Set.uIcc_of_le zero_le_one]; intro u hu; exact ⟨hu.1, by linarith [hu.2]⟩)
    have h_int_p_hi : IntervalIntegrable
        (fun u : ℝ => (φ' u : ℂ) • gnsCompletedSemigroupCurve os w u) volume h 1 :=
      h_int_w'.mono_set (by rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le zero_le_one]; intro u hu; exact ⟨by linarith [hu.1], hu.2⟩)
    have h_split_Th := intervalIntegral.integral_add_adjacent_intervals h_int_sub_lo h_int_sub_hi
    have h_split_W := intervalIntegral.integral_add_adjacent_intervals h_int_orig_lo h_int_orig_hi
    have h_split_Wp := intervalIntegral.integral_add_adjacent_intervals h_int_p_lo h_int_p_hi
    have h_diff_eq :
        h⁻¹ • (gnsCompletedSemigroupCurve os (semigroupWeightedAvg os φ w) h -
          semigroupWeightedAvg os φ w) - (-semigroupWeightedAvg os φ' w) =
        (∫ u in h..1, (((φ (u - h) - φ u) / h + φ' u : ℝ) : ℂ) • gnsCompletedSemigroupCurve os w u) +
        (h⁻¹ • ∫ u in (1 : ℝ)..(1 + h), (φ (u - h) : ℂ) • gnsCompletedSemigroupCurve os w u) +
        (-(h⁻¹ • ∫ u in (0 : ℝ)..h, (φ u : ℂ) • gnsCompletedSemigroupCurve os w u)) +
        (∫ u in (0 : ℝ)..h, (φ' u : ℂ) • gnsCompletedSemigroupCurve os w u) := by
      rw [h_Th, sub_neg_eq_add]
      unfold semigroupWeightedAvg
      rw [← h_split_Th, ← h_split_W, ← h_split_Wp]
      have h_mid :
          h⁻¹ • ((∫ u in h..1, (φ (u - h) : ℂ) • gnsCompletedSemigroupCurve os w u) -
                 (∫ u in h..1, (φ u : ℂ) • gnsCompletedSemigroupCurve os w u)) +
          (∫ u in h..1, (φ' u : ℂ) • gnsCompletedSemigroupCurve os w u) =
          ∫ u in h..1, (((φ (u - h) - φ u) / h + φ' u : ℝ) : ℂ) • gnsCompletedSemigroupCurve os w u := by
        rw [← intervalIntegral.integral_sub h_int_sub_lo h_int_orig_hi,
            ← intervalIntegral.integral_smul,
            ← intervalIntegral.integral_add (by exact (h_int_sub_lo.sub h_int_orig_hi).smul h⁻¹) h_int_p_hi]
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [← sub_smul, ← Complex.ofReal_sub, ← smul_assoc]
        have h_rc : (h⁻¹ : ℝ) • ((φ (u - h) - φ u : ℝ) : ℂ) = (((φ (u - h) - φ u) / h : ℝ) : ℂ) := by
          change ((h⁻¹ : ℝ) : ℂ) * ((φ (u - h) - φ u : ℝ) : ℂ) = _
          rw [← Complex.ofReal_mul]; congr 1; ring
        rw [h_rc, Complex.ofReal_add, add_smul]
      rw [← h_mid]
      simp only [smul_add, smul_sub]
      abel
    have h_mvt_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ' t| ≤ C_bd := fun t ht =>
      le_trans (by simpa [Real.norm_eq_abs] using hC' t ht) (le_max_left _ _)
    have hh_ne : h ≠ 0 := (Set.mem_Ioi.mp hh_pos).ne'
    have h_t1 :
        ‖∫ u in h..1, (((φ (u - h) - φ u) / h + φ' u : ℝ) : ℂ) • gnsCompletedSemigroupCurve os w u‖ ≤
        ε / 4 := by
      have h_le := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u : ℝ => (((φ (u - h) - φ u) / h + φ' u : ℝ) : ℂ) • gnsCompletedSemigroupCurve os w u)
        (C := ε / 4) (a := h) (b := 1) fun u hu => by
        rw [Set.uIoc_of_le (by linarith)] at hu
        have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
        have hh_pos' : 0 < h := hh_pos
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' (by linarith : u - h < u)
          (hφ_cont.mono fun t ht => ⟨by linarith [ht.1, hu.1], by linarith [ht.2, hu.2]⟩)
          (fun t ht => hφ_deriv t ⟨by linarith [ht.1, hu.1], by linarith [ht.2, hu.2]⟩)
        have hc_icc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hc_mem.1, hu.1], by linarith [hc_mem.2, hu.2]⟩
        have h_slope_eq : (φ (u - h) - φ u) / h + φ' u = φ' u - φ' c := by
          rw [show u - (u - h) = h by ring] at hc_eq
          have h_neg : (φ (u - h) - φ u) / h = -((φ u - φ (u - h)) / h) := by ring
          rw [h_neg, ← hc_eq]; ring
        have h_dist : dist c u < δ := by
          rw [Real.dist_eq, abs_of_neg (by linarith [hc_mem.2])]; linarith [hc_mem.1]
        have h_φ_bd : |φ' u - φ' c| ≤ ε / (4 * M_T) := by
          have := hδ u hu_mem c hc_icc (by rwa [dist_comm])
          rw [Real.dist_eq] at this; exact this.le
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, h_slope_eq]
        calc |φ' u - φ' c| * ‖gnsCompletedSemigroupCurve os w u‖
            ≤ (ε / (4 * M_T)) * M_T :=
              mul_le_mul h_φ_bd (h_bound_T u hu_mem.1) (norm_nonneg _) (by positivity)
          _ = ε / 4 := by field_simp [h_MT_pos.ne']
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 - h)] at h_le
      calc _ ≤ ε / 4 * (1 - h) := h_le
        _ ≤ ε / 4 * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ε / 4 := mul_one _
    have hφ_lo_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |φ s| ≤ C_bd * s := by
      intro s hs
      by_cases hs0 : s = 0
      · subst hs0; simp [hφ0]
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' (lt_of_le_of_ne hs.1 (Ne.symm hs0))
        (hφ_cont.mono fun t ht => ⟨ht.1, le_trans ht.2 hs.2⟩)
        (fun t ht => hφ_deriv t ⟨ht.1.le, le_trans ht.2.le hs.2⟩)
      rw [hφ0, sub_zero, sub_zero] at hc_eq
      have h_eq : φ s = φ' c * s := by field_simp [hs0] at hc_eq; linarith
      rw [h_eq, abs_mul, abs_of_nonneg hs.1]
      exact mul_le_mul_of_nonneg_right (h_mvt_bound c ⟨hc_mem.1.le, le_trans hc_mem.2.le hs.2⟩) hs.1
    have hφ_hi_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |φ s| ≤ C_bd * (1 - s) := by
      intro s hs
      by_cases hs1 : s = 1
      · subst hs1; simp [hφ1]
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' (lt_of_le_of_ne hs.2 hs1)
        (hφ_cont.mono fun t ht => ⟨le_trans hs.1 ht.1, ht.2⟩)
        (fun t ht => hφ_deriv t ⟨le_trans hs.1 ht.1.le, ht.2.le⟩)
      rw [hφ1, zero_sub] at hc_eq
      have h_pos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)
      have h_eq : φ s = -(φ' c * (1 - s)) := by field_simp [h_pos.ne'] at hc_eq; linarith
      rw [h_eq, abs_neg, abs_mul, abs_of_pos h_pos]
      exact mul_le_mul_of_nonneg_right (h_mvt_bound c ⟨le_trans hs.1 hc_mem.1.le, hc_mem.2.le⟩) h_pos.le
    have h_t2 :
        ‖h⁻¹ • ∫ u in (1 : ℝ)..(1 + h), (φ (u - h) : ℂ) • gnsCompletedSemigroupCurve os w u‖ ≤
        C_bd * h * M_T := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_nn)]
      have h_le := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u : ℝ => (φ (u - h) : ℂ) • gnsCompletedSemigroupCurve os w u)
        (C := C_bd * h * M_T) (a := 1) (b := 1 + h) fun u hu => by
          rw [Set.uIoc_of_le (by linarith)] at hu
          have h_mem : u - h ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          have h1 : |φ (u - h)| ≤ C_bd * h :=
            (hφ_hi_bd (u - h) h_mem).trans (mul_le_mul_of_nonneg_left (by linarith [hu.1]) hC_pos.le)
          exact mul_le_mul h1 (h_bound_T u (by linarith [hu.1])) (norm_nonneg _) (by positivity)
      rw [show (1 + h) - 1 = h by ring, abs_of_pos hh_pos] at h_le
      calc h⁻¹ * ‖∫ u in (1 : ℝ)..(1 + h), (φ (u - h) : ℂ) • gnsCompletedSemigroupCurve os w u‖
          ≤ h⁻¹ * (C_bd * h * M_T * h) := mul_le_mul_of_nonneg_left h_le (inv_nonneg.mpr hh_nn)
        _ = C_bd * h * M_T := by field_simp [hh_ne]
    have h_t3 :
        ‖-(h⁻¹ • ∫ u in (0 : ℝ)..h, (φ u : ℂ) • gnsCompletedSemigroupCurve os w u)‖ ≤
        C_bd * h * M_T := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_nn)]
      have h_le := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u : ℝ => (φ u : ℂ) • gnsCompletedSemigroupCurve os w u)
        (C := C_bd * h * M_T) (a := 0) (b := h) fun u hu => by
          rw [Set.uIoc_of_le hh_nn] at hu
          have h_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, by linarith [hu.2]⟩
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          have h1 : |φ u| ≤ C_bd * h :=
            (hφ_lo_bd u h_mem).trans (mul_le_mul_of_nonneg_left hu.2 hC_pos.le)
          exact mul_le_mul h1 (h_bound_T u hu.1.le) (norm_nonneg _) (by positivity)
      rw [sub_zero, abs_of_pos hh_pos] at h_le
      calc h⁻¹ * ‖∫ u in (0 : ℝ)..h, (φ u : ℂ) • gnsCompletedSemigroupCurve os w u‖
          ≤ h⁻¹ * (C_bd * h * M_T * h) := mul_le_mul_of_nonneg_left h_le (inv_nonneg.mpr hh_nn)
        _ = C_bd * h * M_T := by field_simp [hh_ne]
    have h_t4 :
        ‖∫ u in (0 : ℝ)..h, (φ' u : ℂ) • gnsCompletedSemigroupCurve os w u‖ ≤
        C_bd * h * M_T := by
      have h_le := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u : ℝ => (φ' u : ℂ) • gnsCompletedSemigroupCurve os w u)
        (C := C_bd * M_T) (a := 0) (b := h) fun u hu => by
          rw [Set.uIoc_of_le hh_nn] at hu
          have h_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, by linarith [hu.2]⟩
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (h_mvt_bound u h_mem) (h_bound_T u hu.1.le) (norm_nonneg _) hC_pos.le
      rw [sub_zero, abs_of_pos hh_pos] at h_le
      linarith
    have h_CMT : C_bd * h * M_T < ε / 8 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * C_bd * M_T)).mp hh_C
      linarith
    rw [dist_eq_norm, h_diff_eq]
    have h_tri1 := norm_add_le
      ((∫ u in h..1, (((φ (u - h) - φ u) / h + φ' u : ℝ) : ℂ) • gnsCompletedSemigroupCurve os w u) +
        (h⁻¹ • ∫ u in (1 : ℝ)..(1 + h), (φ (u - h) : ℂ) • gnsCompletedSemigroupCurve os w u) +
        (-(h⁻¹ • ∫ u in (0 : ℝ)..h, (φ u : ℂ) • gnsCompletedSemigroupCurve os w u)))
      (∫ u in (0 : ℝ)..h, (φ' u : ℂ) • gnsCompletedSemigroupCurve os w u)
    have h_tri2 := norm_add_le
      ((∫ u in h..1, (((φ (u - h) - φ u) / h + φ' u : ℝ) : ℂ) • gnsCompletedSemigroupCurve os w u) +
        (h⁻¹ • ∫ u in (1 : ℝ)..(1 + h), (φ (u - h) : ℂ) • gnsCompletedSemigroupCurve os w u))
      (-(h⁻¹ • ∫ u in (0 : ℝ)..h, (φ u : ℂ) • gnsCompletedSemigroupCurve os w u))
    have h_tri3 := norm_add_le
      (∫ u in h..1, (((φ (u - h) - φ u) / h + φ' u : ℝ) : ℂ) • gnsCompletedSemigroupCurve os w u)
      (h⁻¹ • ∫ u in (1 : ℝ)..(1 + h), (φ (u - h) : ℂ) • gnsCompletedSemigroupCurve os w u)
    linarith
  have h_deriv : HasDerivWithinAt (gnsCompletedSemigroupCurve os (semigroupWeightedAvg os φ w))
      (-semigroupWeightedAvg os φ' w) (Set.Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope, ici_diff_zero]
    exact h_slope.congr fun h => by
      simp [slope_def_module, gnsCompletedSemigroupCurve_zero]
  have h_mem : semigroupWeightedAvg os φ w ∈ gnsHamiltonianDom os := ⟨_, h_deriv⟩
  exact ⟨h_mem, gnsHamiltonian_eq_of_hasDerivWithinAt os ⟨_, h_mem⟩ h_deriv⟩

/-! ============================================================================
    PART IV: UNCONDITIONAL CLUSTERING & HAMILTONIAN MASS GAP TRANSFER
    ============================================================================ -/

/-- **Unconditional Exponential Decay on `GNSLinearPreHilbert os`**:
    For every `x ∈ GNSLinearPreHilbert os` with `⟪Ω, x⟫ = 0`, OS4 exponential clustering
    and iterated Cauchy–Schwarz give `‖T(t) x‖ ≤ exp(-os.mass_rate * t) * ‖x‖`. -/
theorem gnsLinearSemigroup_ortho_exp_decay
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (x : GNSLinearPreHilbert os)
    (h_ortho : inner ℂ (gnsLinearVacuum os) x = 0) :
    ∀ (t : ℝ) (ht : 0 ≤ t),
      ‖gnsLinearSemigroup os t ht x‖ ≤ Real.exp (-os.mass_rate * t) * ‖x‖ := by
  refine Quotient.inductionOn x (fun φ hφ => ?_) h_ortho
  let vac := vacuumTestData G Curv
  have h_sch_cast : ∀ {n m : ℕ} (h : n = m)
      (l1 : Fin n → ObservableLabel G Curv) (x1 : Fin n → EuclideanSpace4)
      (l2 : Fin m → ObservableLabel G Curv) (x2 : Fin m → EuclideanSpace4),
      (∀ k : Fin n, l1 k = l2 (Fin.cast h k)) →
      (∀ k : Fin n, x1 k = x2 (Fin.cast h k)) →
      os.schwinger n l1 x1 = os.schwinger m l2 x2 := by
    rintro n m rfl l1 x1 l2 x2 hl hx
    have h_l : l1 = l2 := funext hl
    have h_x : x1 = x2 := funext hx
    rw [h_l, h_x]
  have h_vac_left : ∀ g : PositiveTimeTestData G Curv,
      sesqOS os vac g = os.schwinger g.deg g.ops g.X := by
    intro g
    unfold sesqOS osSesquilinearForm vac vacuumTestData
    dsimp only
    refine h_sch_cast (Nat.zero_add g.deg) _ _ _ _ ?_ ?_
    · intro k; unfold safeReflectConcatLabels
      rw [dite_eq_right (by omega)]; congr 1
    · intro k; unfold safeReflectConcatMixed
      rw [dite_eq_right (by omega)]; congr 1
  have h_inner_vac : sesqOSLinear os (Finsupp.single vac 1) φ =
      φ.sum fun g cg => cg * os.schwinger g.deg g.ops g.X := by
    unfold sesqOSLinear
    rw [Finsupp.sum_single_index (by simp)]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [map_one, one_mul, h_vac_left g]
  have h_vac_right : ∀ f : PositiveTimeTestData G Curv,
      sesqOS os f vac =
        os.schwinger f.deg (reverseConjLabels f.ops) (reverseReflectConfig f.X) := by
    intro f
    unfold sesqOS osSesquilinearForm vac vacuumTestData
    dsimp only
    refine h_sch_cast (Nat.add_zero f.deg) _ _ _ _ ?_ ?_
    · intro k; unfold safeReflectConcatLabels reverseConjLabels
      have hk : k.val < f.deg := by omega
      simp only [dite_eq_left hk]
      rfl
    · intro k; unfold safeReflectConcatMixed reverseReflectConfig
      have hk : k.val < f.deg := by omega
      simp only [dite_eq_left hk]
      rfl
  have h_inner_vac' : sesqOSLinear os φ (Finsupp.single vac 1) =
      φ.sum fun f cf => starRingEnd ℂ cf *
        os.schwinger f.deg (reverseConjLabels f.ops) (reverseReflectConfig f.X) := by
    unfold sesqOSLinear
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only
    rw [Finsupp.sum_single_index (by simp), mul_one, h_vac_right f]
  choose C_fg hC_nn hC_bd using fun f g => sesqOS_shift_clustering os f g
  let C₁ : ℝ := ∑ f ∈ φ.support, ∑ g ∈ φ.support, ‖φ f‖ * ‖φ g‖ * C_fg f g
  have hC₁_nn : 0 ≤ C₁ :=
    Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun g _ =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hC_nn f g)
  have hC₁ : ∀ (s : ℝ) (hs : 0 ≤ s),
      ‖sesqOSLinear os φ (shiftFormalPosTimeState s hs φ) -
        sesqOSLinear os φ (Finsupp.single vac 1) * sesqOSLinear os (Finsupp.single vac 1) φ‖ ≤
      C₁ * Real.exp (-os.mass_rate * s) := by
    intro s hs
    have h_eq1 : sesqOSLinear os φ (shiftFormalPosTimeState s hs φ) =
        ∑ f ∈ φ.support, ∑ g ∈ φ.support,
          starRingEnd ℂ (φ f) * φ g * sesqOS os f (shiftPositiveTimeTestData s hs g) := by
      unfold sesqOSLinear shiftFormalPosTimeState
      refine Finset.sum_congr rfl fun f _ => ?_
      change (Finsupp.mapDomain (shiftPositiveTimeTestData s hs) φ).sum
        (fun g cg => starRingEnd ℂ (φ f) * cg * sesqOS os f g) = _
      rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
      rfl
    have h_eq2 : sesqOSLinear os φ (Finsupp.single vac 1) * sesqOSLinear os (Finsupp.single vac 1) φ =
        ∑ f ∈ φ.support, ∑ g ∈ φ.support,
          starRingEnd ℂ (φ f) * φ g *
            (os.schwinger f.deg (reverseConjLabels f.ops) (reverseReflectConfig f.X) *
              os.schwinger g.deg g.ops g.X) := by
      rw [h_inner_vac, h_inner_vac']
      unfold Finsupp.sum
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by ring
    rw [h_eq1, h_eq2, ← Finset.sum_sub_distrib]
    calc ‖∑ f ∈ φ.support, (∑ g ∈ φ.support,
            starRingEnd ℂ (φ f) * φ g * sesqOS os f (shiftPositiveTimeTestData s hs g) -
          ∑ g ∈ φ.support,
            starRingEnd ℂ (φ f) * φ g *
              (os.schwinger f.deg (reverseConjLabels f.ops) (reverseReflectConfig f.X) *
                os.schwinger g.deg g.ops g.X))‖
        ≤ ∑ f ∈ φ.support, ‖∑ g ∈ φ.support,
            starRingEnd ℂ (φ f) * φ g *
              (sesqOS os f (shiftPositiveTimeTestData s hs g) -
                os.schwinger f.deg (reverseConjLabels f.ops) (reverseReflectConfig f.X) *
                  os.schwinger g.deg g.ops g.X)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_)
          rw [← Finset.sum_sub_distrib]
          exact le_of_eq (congrArg norm (Finset.sum_congr rfl fun g _ => by ring))
      _ ≤ ∑ f ∈ φ.support, ∑ g ∈ φ.support,
            ‖φ f‖ * ‖φ g‖ * (C_fg f g * Real.exp (-os.mass_rate * s)) := by
          refine Finset.sum_le_sum fun f _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
          rw [norm_mul, norm_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_left (hC_bd f g s hs) (by positivity)
      _ = C₁ * Real.exp (-os.mass_rate * s) := by
          dsimp [C₁]; simp_rw [← mul_assoc, Finset.sum_mul]
  have h_vac_prod_re_nonpos :
      (sesqOSLinear os φ (Finsupp.single vac 1) * sesqOSLinear os (Finsupp.single vac 1) φ).re ≤ 0 := by
    have h_orth : sesqOSHerm os (Finsupp.single vac 1) φ = 0 := hφ
    unfold sesqOSHerm at h_orth
    have h_sum_zero :
        sesqOSLinear os (Finsupp.single vac 1) φ +
        starRingEnd ℂ (sesqOSLinear os φ (Finsupp.single vac 1)) = 0 :=
      (mul_eq_zero.mp h_orth).resolve_left (by norm_num : (1 / 2 : ℂ) ≠ 0)
    have h_b : sesqOSLinear os φ (Finsupp.single vac 1) =
        -starRingEnd ℂ (sesqOSLinear os (Finsupp.single vac 1) φ) := by
      have h1 : starRingEnd ℂ (sesqOSLinear os φ (Finsupp.single vac 1)) =
          -sesqOSLinear os (Finsupp.single vac 1) φ := eq_neg_of_add_eq_zero_right h_sum_zero
      have h2 := congrArg (starRingEnd ℂ) h1
      rw [map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply] at h2
      exact h2
    rw [h_b, neg_mul, Complex.neg_re, ← Complex.normSq_eq_conj_mul_self]
    simp only [Complex.ofReal_re]
    exact neg_nonpos.mpr (Complex.normSq_nonneg _)
  have h_mat_cluster_re : ∀ (s : ℝ) (hs : 0 ≤ s),
      (sesqOSHerm os φ (shiftFormalPosTimeState s hs φ)).re ≤ C₁ * Real.exp (-os.mass_rate * s) := by
    intro s hs
    let z := sesqOSLinear os φ (Finsupp.single vac 1) * sesqOSLinear os (Finsupp.single vac 1) φ
    let Δ := sesqOSLinear os φ (shiftFormalPosTimeState s hs φ) - z
    have h_herm_re :
        (sesqOSHerm os φ (shiftFormalPosTimeState s hs φ)).re = z.re + Δ.re := by
      unfold sesqOSHerm
      rw [sesqOSLinear_shift_symm os s hs φ φ]
      have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [h12, Complex.re_ofReal_mul, Complex.add_re, Complex.conj_re]
      have hΔ : Δ.re = (sesqOSLinear os φ (shiftFormalPosTimeState s hs φ)).re - z.re :=
        Complex.sub_re _ _
      rw [hΔ]
      ring
    rw [h_herm_re]
    have hΔ_re : Δ.re ≤ C₁ * Real.exp (-os.mass_rate * s) :=
      (Complex.re_le_norm Δ).trans (hC₁ s hs)
    linarith [h_vac_prod_re_nonpos]
  have h_shift_norm : ∀ (s : ℝ) (hs : 0 ≤ s),
      ‖gnsLinearSemigroup os s hs (Submodule.Quotient.mk φ)‖ ≤
        Real.sqrt C₁ * Real.exp (-os.mass_rate * s) := by
    intro s hs
    have h_sq : ‖gnsLinearSemigroup os s hs (Submodule.Quotient.mk φ)‖ ^ 2 =
        (sesqOSHerm os φ (shiftFormalPosTimeState (s + s) (add_nonneg hs hs) φ)).re := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
          gnsLinearSemigroup_inner_symm os s hs,
          gnsLinearSemigroup_mk, gnsLinearSemigroup_mk, shiftFormalPosTimeState_add]
      rfl
    have h_le : ‖gnsLinearSemigroup os s hs (Submodule.Quotient.mk φ)‖ ^ 2 ≤
        (Real.sqrt C₁ * Real.exp (-os.mass_rate * s)) ^ 2 := by
      rw [h_sq, mul_pow, Real.sq_sqrt hC₁_nn, ← Real.exp_nat_mul]
      have h_eq : (2 : ℕ) * (-os.mass_rate * s) = -os.mass_rate * (s + s) := by push_cast; ring
      rw [h_eq]
      exact h_mat_cluster_re (s + s) (add_nonneg hs hs)
    exact le_of_sq_le_sq h_le (by positivity)
  exact gnsLinearSemigroup_exp_decay_of_shift_bound os (Submodule.Quotient.mk φ)
    os.mass_rate (Real.sqrt C₁) (Real.sqrt_nonneg C₁) h_shift_norm

/-- **Unconditional Exponential Decay on ALL of `GNSCompletedHilbert os`**:
    For every `ψ ∈ GNSCompletedHilbert os` with `⟪Ω, ψ⟫ = 0` and every `t ≥ 0`,
    `‖gnsCompletedSemigroup os t ht ψ‖ ≤ exp(-os.mass_rate * t) * ‖ψ‖`. -/
theorem gnsCompletedSemigroup_ortho_exp_decay
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : GNSCompletedHilbert os)
    (h_ortho : inner ℂ (gnsCompletedVacuum os) ψ = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖gnsCompletedSemigroup os t ht ψ‖ ≤ Real.exp (-os.mass_rate * t) * ‖ψ‖ := by
  let P_orth : GNSCompletedHilbert os →L[ℂ] GNSCompletedHilbert os :=
    ContinuousLinearMap.id ℂ _ - (innerSL ℂ (gnsCompletedVacuum os)).smulRight (gnsCompletedVacuum os)
  have h_P_ψ : P_orth ψ = ψ := by
    simp [P_orth, innerSL_apply_apply, h_ortho]
  have h_P_lin : ∀ x : GNSLinearPreHilbert os,
      ∃ y : GNSLinearPreHilbert os,
        gnsLinearToCompleted os y = P_orth (gnsLinearToCompleted os x) ∧
        inner ℂ (gnsLinearVacuum os) y = 0 := by
    intro x
    let c := inner ℂ (gnsLinearVacuum os) x
    refine ⟨x - c • gnsLinearVacuum os, ?_, ?_⟩
    · simp only [P_orth, map_sub, map_smul, sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      have h_in : inner ℂ (gnsCompletedVacuum os) (gnsLinearToCompleted os x) = c := by
        rw [gnsCompletedVacuum]; exact (gnsLinearToCompleted os).inner_map_map _ _
      rw [h_in]; rfl
    · rw [inner_sub_right, inner_smul_right, inner_gnsLinearVacuum_self, mul_one, sub_self]
  have h_le_P : ∀ z : GNSCompletedHilbert os,
      ‖gnsCompletedSemigroup os t ht (P_orth z)‖ ≤ Real.exp (-os.mass_rate * t) * ‖P_orth z‖ := by
    intro z
    refine (gnsLinearToCompleted_denseRange os).induction_on z ?_ ?_
    · exact isClosed_le
        (((gnsCompletedSemigroup os t ht).comp P_orth).continuous.norm)
        (continuous_const.mul P_orth.continuous.norm)
    · intro x
      obtain ⟨y, hy_eq, hy_orth⟩ := h_P_lin x
      rw [← hy_eq]
      exact (gnsCompletedSemigroup_exp_decay_of_linear os y os.mass_rate
        (gnsLinearSemigroup_ortho_exp_decay os y hy_orth)).1 t ht
  simpa [h_P_ψ] using h_le_P ψ

/-- **Unconditional Hamiltonian Mass Gap Bound on `Dom(H) ∩ Ωᗮ`**:
    `os.mass_rate * ‖ψ‖ ≤ ‖gnsHamiltonian os ψ‖` for every `ψ ∈ Dom(H)` orthogonal to `Ω`. -/
theorem gnsHamiltonian_mass_gap_bound
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : gnsHamiltonianDom os)
    (h_ortho : inner ℂ (gnsCompletedVacuum os) (ψ : GNSCompletedHilbert os) = 0) :
    os.mass_rate * ‖(ψ : GNSCompletedHilbert os)‖ ≤ ‖gnsHamiltonian os ψ‖ := by
  have h_exp_deriv : HasDerivAt (fun t : ℝ => Real.exp (-os.mass_rate * t)) (-os.mass_rate) 0 := by
    simpa using ((hasDerivAt_id' 0).const_mul (-os.mass_rate)).exp
  have h_sub_deriv := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h_exp_deriv
  rw [sub_neg_eq_add, zero_add] at h_sub_deriv
  have hd_slope := h_sub_deriv.tendsto_slope_zero_right
  have h_lhs : Tendsto (fun t : ℝ => (t⁻¹ * (1 - Real.exp (-os.mass_rate * t))) * ‖(ψ : GNSCompletedHilbert os)‖)
      (𝓝[>] 0) (𝓝 (os.mass_rate * ‖(ψ : GNSCompletedHilbert os)‖)) := by
    have h_eq : (fun t : ℝ => t⁻¹ • (((fun _ : ℝ => (1 : ℝ)) - fun t => Real.exp (-os.mass_rate * t)) (0 + t) -
        ((fun _ : ℝ => (1 : ℝ)) - fun t => Real.exp (-os.mass_rate * t)) 0)) =
        (fun t : ℝ => t⁻¹ * (1 - Real.exp (-os.mass_rate * t))) := by
      ext t; simp [zero_add, smul_eq_mul]
    rw [h_eq] at hd_slope
    exact hd_slope.mul_const _
  have h_rhs : Tendsto (fun t : ℝ => ‖t⁻¹ • (gnsCompletedSemigroupCurve os (ψ : GNSCompletedHilbert os) t -
        (ψ : GNSCompletedHilbert os))‖)
      (𝓝[>] 0) (𝓝 ‖gnsHamiltonian os ψ‖) := by
    have h_sl := hasDerivWithinAt_iff_tendsto_slope.mp (gnsHamiltonian_hasDerivWithinAt os ψ)
    rw [ici_diff_zero] at h_sl
    have hn := h_sl.norm
    rw [norm_neg] at hn
    exact hn.congr fun t => by simp [slope_def_module, gnsCompletedSemigroupCurve_zero]
  have h_le : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (t⁻¹ * (1 - Real.exp (-os.mass_rate * t))) * ‖(ψ : GNSCompletedHilbert os)‖ ≤
      ‖t⁻¹ • (gnsCompletedSemigroupCurve os (ψ : GNSCompletedHilbert os) t -
        (ψ : GNSCompletedHilbert os))‖ := by
    filter_upwards [self_mem_nhdsWithin] with t ht_pos
    have ht : 0 ≤ t := ht_pos.le
    simp only [gnsCompletedSemigroupCurve, dite_eq_left ht]
    have h_cl := gnsCompletedSemigroup_ortho_exp_decay os (ψ : GNSCompletedHilbert os) h_ortho t ht
    have h_rev : ‖(ψ : GNSCompletedHilbert os)‖ - ‖gnsCompletedSemigroup os t ht (ψ : GNSCompletedHilbert os)‖ ≤
        ‖gnsCompletedSemigroup os t ht (ψ : GNSCompletedHilbert os) - (ψ : GNSCompletedHilbert os)‖ := by
      have := norm_sub_norm_le (ψ : GNSCompletedHilbert os)
        (gnsCompletedSemigroup os t ht (ψ : GNSCompletedHilbert os))
      rwa [norm_sub_rev] at this
    have h_chain : (1 - Real.exp (-os.mass_rate * t)) * ‖(ψ : GNSCompletedHilbert os)‖ ≤
        ‖gnsCompletedSemigroup os t ht (ψ : GNSCompletedHilbert os) - (ψ : GNSCompletedHilbert os)‖ := by
      linarith
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht), mul_assoc]
    exact mul_le_mul_of_nonneg_left h_chain (inv_nonneg.mpr ht)
  exact le_of_tendsto_of_tendsto h_lhs h_rhs h_le

/-! ============================================================================
    PART V: UNCONDITIONAL FINITE-MASS WITNESS FROM ASYMPTOTIC FREEDOM
    ============================================================================ -/

/-- **Unconditional Existence of a Nonzero Vacuum-Orthogonal State `w ⊥ Ω`**:
    Derived directly from `os.os_short_distance_asymptotic_freedom` on `Curv.tr_F_sq`
    and `os.os1_euclidean_invariance` (translation invariance of the 1-point function). -/
theorem exists_nonzero_ortho_of_asymptotic_freedom
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    ∃ w : GNSCompletedHilbert os,
      inner ℂ (gnsCompletedVacuum os) w = 0 ∧ w ≠ 0 := by
  let P := Curv.tr_F_sq
  let opP : ObservableLabel G Curv := .localCurv P
  let opP_conj : ObservableLabel G Curv := .localCurv (Curv.conj P)
  let e0 : EuclideanSpace4 := vec4 1 0 0 0
  have he0_ne : e0 ≠ 0 := by
    intro h
    have := congrArg (fun v => toCoords v 0) h
    norm_num [e0, vec4, ofCoords, toCoords] at this
  have he0_norm : ‖e0‖ = 1 := by
    rw [norm_vec4_time_eq]; norm_num
  have h_af := os.os_short_distance_asymptotic_freedom e0 he0_ne
  dsimp only at h_af
  rw [Curv.tr_F_sq_dim, he0_norm, one_pow, div_one] at h_af
  have hc_pos : 0 < Curv.uv_two_point_coeff P := Curv.uv_two_point_coeff_pos P Curv.tr_F_sq_nonzero
  have h_s1_const : ∀ (op : ObservableLabel G Curv) (x y : EuclideanSpace4),
      os.schwinger 1 ![op] ![x] = os.schwinger 1 ![op] ![y] := by
    intro op x y
    have h_inv := os.os1_euclidean_invariance 1 ![op] 1 (x - y) ![y] (by simp) Matrix.det_one
      (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    have h_op :
        (fun i => match (![op] : Fin 1 → ObservableLabel G Curv) i with
          | .localCurv Q => .localCurv (Curv.transform 1 Q)
          | .wilsonChar chi => .wilsonChar chi) = ![op] := by
      ext i; fin_cases i
      cases op with
      | localCurv Q => simp [Curv.transform_id]
      | wilsonChar chi => rfl
    have h_pt : (fun i => euclideanTransform 1 (x - y) ((![y] : Fin 1 → EuclideanSpace4) i)) = ![x] := by
      ext i μ; fin_cases i
      change toCoords (x - y) μ + ((1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec (toCoords y)) μ = toCoords x μ
      rw [Matrix.one_mulVec]
      change (toCoords x μ - toCoords y μ) + toCoords y μ = toCoords x μ
      ring
    exact (congrArg₂ (os.schwinger 1) h_op h_pt).symm.trans h_inv
  let mkPos : (s : ℝ) → 0 < s → PositiveTimeTestData G Curv := fun s hs =>
    { deg := 1
      ops := ![opP]
      X := ![vec4 (s / 2) 0 0 0]
      h_pos := fun i => by fin_cases i; change 0 < s / 2; linarith
      h_order := ⟨fun i => by fin_cases i; change 0 < s / 2; linarith,
                  fun a b hab => by exfalso; omega⟩ }
  let c0 : ℂ := inner ℂ (gnsCompletedVacuum os) (gnsSingleState os (mkPos 1 zero_lt_one))
  have h_inner_const : ∀ (s : ℝ) (hs : 0 < s),
      inner ℂ (gnsCompletedVacuum os) (gnsSingleState os (mkPos s hs)) = c0 := by
    intro s hs
    have h_eq : ∀ (r : ℝ) (hr : 0 < r),
        inner ℂ (gnsCompletedVacuum os) (gnsSingleState os (mkPos r hr)) =
        (1 / 2 : ℂ) * (os.schwinger 1 ![opP] ![0] + starRingEnd ℂ (os.schwinger 1 ![opP_conj] ![0])) := by
      intro r hr
      unfold gnsCompletedVacuum gnsSingleState
      rw [(gnsLinearToCompleted os).inner_map_map]
      change sesqOSHerm os (Finsupp.single (vacuumTestData G Curv) 1)
          (Finsupp.single (mkPos r hr) 1) = _
      unfold sesqOSHerm
      simp only [sesqOSLinear_single_single, map_one, one_mul]
      have h1 : sesqOS os (vacuumTestData G Curv) (mkPos r hr) = os.schwinger 1 ![opP] ![0] := by
        have h_eq : sesqOS os (vacuumTestData G Curv) (mkPos r hr) =
            os.schwinger 1 ![opP] ![vec4 (r / 2) 0 0 0] := by
          unfold sesqOS osSesquilinearForm vacuumTestData mkPos
          dsimp only
          have : ∀ {n m : ℕ} (h : n = m) (l1 : Fin n → ObservableLabel G Curv)
              (x1 : Fin n → EuclideanSpace4) (l2 : Fin m → ObservableLabel G Curv)
              (x2 : Fin m → EuclideanSpace4),
              (∀ k : Fin n, l1 k = l2 (Fin.cast h k)) →
              (∀ k : Fin n, x1 k = x2 (Fin.cast h k)) →
              os.schwinger n l1 x1 = os.schwinger m l2 x2 := by
            rintro n m rfl l1 x1 l2 x2 hl hx
            rw [funext hl, funext hx]; rfl
          refine this (by decide : 0 + 1 = 1) _ _ _ _ ?_ ?_
          · intro k; fin_cases k; rfl
          · intro k; fin_cases k; ext μ; fin_cases μ <;> simp [safeReflectConcatMixed, vec4, ofCoords]
        exact h_eq.trans (h_s1_const opP _ 0)
      have h2 : sesqOS os (mkPos r hr) (vacuumTestData G Curv) = os.schwinger 1 ![opP_conj] ![0] := by
        have h_eq : sesqOS os (mkPos r hr) (vacuumTestData G Curv) =
            os.schwinger 1 ![opP_conj] ![vec4 (-(r / 2)) 0 0 0] := by
          unfold sesqOS osSesquilinearForm vacuumTestData mkPos
          dsimp only
          have : ∀ {n m : ℕ} (h : n = m) (l1 : Fin n → ObservableLabel G Curv)
              (x1 : Fin n → EuclideanSpace4) (l2 : Fin m → ObservableLabel G Curv)
              (x2 : Fin m → EuclideanSpace4),
              (∀ k : Fin n, l1 k = l2 (Fin.cast h k)) →
              (∀ k : Fin n, x1 k = x2 (Fin.cast h k)) →
              os.schwinger n l1 x1 = os.schwinger m l2 x2 := by
            rintro n m rfl l1 x1 l2 x2 hl hx
            rw [funext hl, funext hx]; rfl
          refine this (by decide : 1 + 0 = 1) _ _ _ _ ?_ ?_
          · intro k; fin_cases k; rfl
          · intro k; fin_cases k; ext μ; fin_cases μ <;> simp [safeReflectConcatMixed, timeReflect, vec4, ofCoords, toCoords]
        exact h_eq.trans (h_s1_const opP_conj _ 0)
      rw [h1, h2]
    rw [h_eq s hs, ← h_eq 1 zero_lt_one]
  let S1_prod : ℝ := (os.schwinger 1 ![opP_conj] ![0] * os.schwinger 1 ![opP] ![0]).re
  let K : ℝ := ‖c0‖ ^ 2 + |S1_prod| + 1
  have h_pref_tendsto :
      Tendsto (fun s : ℝ => s ^ (2 * 4) * (-Real.log s) ^ Curv.anomalous_exponent P)
        (𝓝[>] 0) (𝓝 0) := by
    let γ := Curv.anomalous_exponent P
    have h_eq : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        s ^ (2 * 4) * (-Real.log s) ^ γ =
        Real.exp (-(8 : ℝ) * (-Real.log s)) * (-Real.log s) ^ γ := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have h_pow : s ^ (2 * 4) = Real.exp (-(8 : ℝ) * (-Real.log s)) := by
        have h_log : -(8 : ℝ) * (-Real.log s) = (8 : ℕ) * Real.log s := by push_cast; ring
        rw [h_log, Real.exp_nat_mul, Real.exp_log hs]
      rw [h_pow]
    have h_top : Tendsto (fun t : ℝ => Real.exp (-(8 : ℝ) * t) * t ^ γ) atTop (𝓝 0) := by
      have h_sub : Tendsto (fun y : ℝ => y ^ γ * Real.exp (-y)) atTop (𝓝 0) := by
        simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero γ 1 zero_lt_one
      have h_scaled := (h_sub.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 8))).const_mul
        ((8 : ℝ) ^ (-γ))
      rw [mul_zero] at h_scaled
      refine h_scaled.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp only [Function.comp_apply, id_eq]
      rw [Real.mul_rpow (by norm_num) ht.le]
      have h_cancel : (8 : ℝ) ^ (-γ) * (8 : ℝ) ^ γ = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 8), neg_add_cancel, Real.rpow_zero]
      calc (8 : ℝ) ^ (-γ) * ((8 : ℝ) ^ γ * t ^ γ * Real.exp (-((8 : ℝ) * t)))
          = ((8 : ℝ) ^ (-γ) * (8 : ℝ) ^ γ) * (Real.exp (-(8 : ℝ) * t) * t ^ γ) := by
            rw [show -((8 : ℝ) * t) = -(8 : ℝ) * t by ring]; ring
        _ = Real.exp (-(8 : ℝ) * t) * t ^ γ := by rw [h_cancel, one_mul]
    exact (h_top.comp (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)).congr'
      (h_eq.mono fun _ h => h.symm)
  have h_ev1 : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      Curv.uv_two_point_coeff P / 2 <
        s ^ (2 * 4) * (-Real.log s) ^ Curv.anomalous_exponent P *
          (os.schwinger 2 ![opP_conj, opP] ![s • e0, 0] -
            os.schwinger 1 ![opP_conj] ![s • e0] * os.schwinger 1 ![opP] ![0]).re :=
    h_af.eventually (Ioi_mem_nhds (by linarith))
  have h_ev2 : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      s ^ (2 * 4) * (-Real.log s) ^ Curv.anomalous_exponent P < Curv.uv_two_point_coeff P / (2 * K) :=
    h_pref_tendsto.eventually (Iio_mem_nhds (by positivity))
  have h_ev3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have h_all : ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      Curv.uv_two_point_coeff P / 2 <
        s ^ (2 * 4) * (-Real.log s) ^ Curv.anomalous_exponent P *
          (os.schwinger 2 ![opP_conj, opP] ![s • e0, 0] -
            os.schwinger 1 ![opP_conj] ![s • e0] * os.schwinger 1 ![opP] ![0]).re ∧
      s ^ (2 * 4) * (-Real.log s) ^ Curv.anomalous_exponent P < Curv.uv_two_point_coeff P / (2 * K) := by
    have h_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s < 1 ∧
        Curv.uv_two_point_coeff P / 2 <
          s ^ (2 * 4) * (-Real.log s) ^ Curv.anomalous_exponent P *
            (os.schwinger 2 ![opP_conj, opP] ![s • e0, 0] -
              os.schwinger 1 ![opP_conj] ![s • e0] * os.schwinger 1 ![opP] ![0]).re ∧
        s ^ (2 * 4) * (-Real.log s) ^ Curv.anomalous_exponent P < Curv.uv_two_point_coeff P / (2 * K) := by
      filter_upwards [self_mem_nhdsWithin, h_ev3, h_ev1, h_ev2] with s hs hs1 h1 h2
      exact ⟨hs, hs1, h1, h2⟩
    exact h_ev.exists
  obtain ⟨s, hs_pos, hs_lt1, h_bd1, h_bd2⟩ := h_all
  have h_pref_pos : 0 < s ^ (2 * 4) * (-Real.log s) ^ Curv.anomalous_exponent P :=
    mul_pos (pow_pos hs_pos _) (Real.rpow_pos_of_pos (neg_pos.mpr (Real.log_neg hs_pos hs_lt1)) _)
  have h_S2c_gt_K :
      K < (os.schwinger 2 ![opP_conj, opP] ![s • e0, 0] -
            os.schwinger 1 ![opP_conj] ![s • e0] * os.schwinger 1 ![opP] ![0]).re := by
    by_contra h_le
    push Not at h_le
    have h_K_pos : 0 < K := by positivity
    have h1 := mul_le_mul_of_nonneg_left h_le h_pref_pos.le
    have h2 : s ^ (2 * 4) * (-Real.log s) ^ Curv.anomalous_exponent P * K <
        Curv.uv_two_point_coeff P / 2 :=
      (mul_lt_mul_of_pos_right h_bd2 h_K_pos).trans_eq (by field_simp [h_K_pos.ne'])
    have h_gt : Curv.uv_two_point_coeff P / 2 <
        s ^ (2 * 4) * (-Real.log s) ^ Curv.anomalous_exponent P * K := lt_of_lt_of_le h_bd1 h1
    exact lt_asymm h_gt h2
  have h_S2_gt : ‖c0‖ ^ 2 < (os.schwinger 2 ![opP_conj, opP] ![s • e0, 0]).re := by
    rw [Complex.sub_re, h_s1_const opP_conj (s • e0) 0] at h_S2c_gt_K
    have : -S1_prod ≤ |S1_prod| := neg_le_abs S1_prod
    dsimp [K] at h_S2c_gt_K
    linarith
  let v := gnsSingleState os (mkPos s hs_pos)
  have h_v_norm_sq : ‖v‖ ^ 2 = (os.schwinger 2 ![opP_conj, opP] ![s • e0, 0]).re := by
    rw [show ‖v‖ ^ 2 = (sesqOS os (mkPos s hs_pos) (mkPos s hs_pos)).re from
      gnsSingleState_norm_sq_eq_sesqOS os (mkPos s hs_pos)]
    congr 1
    unfold sesqOS osSesquilinearForm mkPos
    dsimp only
    have h_lbl : safeReflectConcatLabels ![opP] ![opP] = ![opP_conj, opP] := by
      ext k; fin_cases k <;> rfl
    have h_inv := os.os1_euclidean_invariance 2
      (safeReflectConcatLabels ![opP] ![opP])
      1 (vec4 (-(s / 2)) 0 0 0)
      (safeReflectConcatMixed ![vec4 (s / 2) 0 0 0] ![vec4 (s / 2) 0 0 0])
      (by simp) Matrix.det_one
      (safeReflectConcatMixed_pairwise_ne
        (X := ![vec4 (s / 2) 0 0 0]) (Y := ![vec4 (s / 2) 0 0 0])
        (fun i => by fin_cases i; change 0 < s / 2; linarith)
        (fun i => by fin_cases i; change 0 < s / 2; linarith)
        (fun i j hij => (hij (Subsingleton.elim i j)).elim)
        (fun i j hij => (hij (Subsingleton.elim i j)).elim))
    have h_op :
        (fun i => match safeReflectConcatLabels ![opP] ![opP] i with
          | .localCurv Q => .localCurv (Curv.transform 1 Q)
          | .wilsonChar chi => .wilsonChar chi) = ![opP_conj, opP] := by
      rw [h_lbl]; ext k; fin_cases k <;> simp [opP, opP_conj, Curv.transform_id]
    have h_pt :
        (fun k => euclideanTransform 1 (vec4 (-(s / 2)) 0 0 0)
          (safeReflectConcatMixed ![vec4 (s / 2) 0 0 0] ![vec4 (s / 2) 0 0 0] k)) =
        ![-(s • e0), 0] := by
      ext k μ
      fin_cases k <;> fin_cases μ <;>
        simp [safeReflectConcatMixed, timeReflect, euclideanTransform, e0, vec4, ofCoords, toCoords]
      ring
    have h_sym_s2 : os.schwinger 2 ![opP_conj, opP] ![-(s • e0), 0] =
        os.schwinger 2 ![opP_conj, opP] ![s • e0, 0] := by
      have h_inv2 := os.os1_euclidean_invariance 2 ![opP_conj, opP] 1 (s • e0) ![-(s • e0), 0]
        (by simp) Matrix.det_one
        (fun i j hij heq => by
          have h0 := congrArg (fun p => toCoords p 0) heq
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · change -(s * 1) = 0 at h0; linarith
          · change 0 = -(s * 1) at h0; linarith
          · exact (hij rfl).elim)
      have h_op2 :
          (fun i => match (![opP_conj, opP] : Fin 2 → ObservableLabel G Curv) i with
            | .localCurv Q => .localCurv (Curv.transform 1 Q)
            | .wilsonChar chi => .wilsonChar chi) = ![opP_conj, opP] := by
        ext k; fin_cases k <;> simp [opP, opP_conj, Curv.transform_id]
      have h_pt2 : (fun k => euclideanTransform 1 (s • e0) ((![-(s • e0), 0] : Fin 2 → EuclideanSpace4) k)) =
          ![0, s • e0] := by
        ext k μ; fin_cases k <;> fin_cases μ <;> simp [euclideanTransform, e0, vec4, ofCoords, toCoords]
      have h_step1 : os.schwinger 2 ![opP_conj, opP] ![0, s • e0] =
          os.schwinger 2 ![opP_conj, opP] ![-(s • e0), 0] :=
        (congrArg₂ (os.schwinger 2) h_op2 h_pt2).symm.trans h_inv2
      let Rrot : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, -1, 1, 1]
      have hR_orth : Rrot.transpose * Rrot = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Rrot, Matrix.mul_apply, Matrix.diagonal]
      have hR_det : Matrix.det Rrot = 1 := by
        simp [Rrot, Matrix.det_diagonal, Fin.prod_univ_four]
      have h_tr_P : Curv.transform Rrot P = P :=
        Curv.transform_euclid_tr_F_sq Rrot hR_orth hR_det
      have h_tr_Pc : Curv.transform Rrot (Curv.conj P) = Curv.conj P := by
        change Curv.transform Rrot (Curv.conj Curv.tr_F_sq) = Curv.conj Curv.tr_F_sq
        rw [Curv.tr_F_sq_self_conj]; exact h_tr_P
      have h_inv3 := os.os1_euclidean_invariance 2 ![opP_conj, opP] Rrot (s • e0) ![0, s • e0]
        hR_orth hR_det
        (fun i j hij heq => by
          have h0 := congrArg (fun p => toCoords p 0) heq
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · change 0 = s * 1 at h0; linarith
          · change s * 1 = 0 at h0; linarith
          · exact (hij rfl).elim)
      have h_op3 :
          (fun i => match (![opP_conj, opP] : Fin 2 → ObservableLabel G Curv) i with
            | .localCurv Q => .localCurv (Curv.transform Rrot Q)
            | .wilsonChar chi => .wilsonChar chi) = ![opP_conj, opP] := by
        ext k; fin_cases k
        · change ObservableLabel.localCurv (Curv.transform Rrot (Curv.conj P)) = opP_conj; rw [h_tr_Pc]
        · change ObservableLabel.localCurv (Curv.transform Rrot P) = opP; rw [h_tr_P]
      have h_pt3 : (fun k => euclideanTransform Rrot (s • e0) ((![0, s • e0] : Fin 2 → EuclideanSpace4) k)) =
          ![s • e0, 0] := by
        ext k μ; fin_cases k <;> fin_cases μ <;>
          simp [euclideanTransform, Rrot, Matrix.mulVec_diagonal, e0, vec4, ofCoords, toCoords]
      have h_step2 : os.schwinger 2 ![opP_conj, opP] ![s • e0, 0] =
          os.schwinger 2 ![opP_conj, opP] ![0, s • e0] :=
        (congrArg₂ (os.schwinger 2) h_op3 h_pt3).symm.trans h_inv3
      exact h_step1.symm.trans h_step2.symm
    exact ((congrArg₂ (os.schwinger 2) h_op h_pt).symm.trans h_inv).symm.trans h_sym_s2
  let w : GNSCompletedHilbert os := v - c0 • gnsCompletedVacuum os
  have hw_ortho : inner ℂ (gnsCompletedVacuum os) w = 0 := by
    dsimp [w]
    rw [inner_sub_right, inner_smul_right, inner_gnsCompletedVacuum_self, mul_one,
        h_inner_const s hs_pos, sub_self]
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hv_eq : v = c0 • gnsCompletedVacuum os := sub_eq_zero.mp hw0
    have h_n : ‖v‖ ^ 2 = ‖c0‖ ^ 2 := by
      rw [hv_eq, norm_smul, norm_gnsCompletedVacuum, mul_one]
    linarith [h_v_norm_sq, h_S2_gt]
  exact ⟨w, hw_ortho, hw_ne⟩

/-- **Unconditional Finite-Mass Witness on `GNSCompletedHilbert os`**:
    Constructed via `ψ = ∫ t in 0..1, T(t) w dt` with explicit generator `H ψ = w - T(1) w`
    and bound `‖H ψ‖ ≤ 2 * ‖w‖` (no spectral theorem required). -/
theorem gnsHamiltonian_finite_mass_witness
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    ∃ (M : ℝ) (ψ : gnsHamiltonianDom os),
      0 < M ∧
      inner ℂ (gnsCompletedVacuum os) (ψ : GNSCompletedHilbert os) = 0 ∧
      (ψ : GNSCompletedHilbert os) ≠ 0 ∧
      ‖gnsHamiltonian os ψ‖ ≤ M * ‖(ψ : GNSCompletedHilbert os)‖ := by
  obtain ⟨w, hw_ortho, hw_ne⟩ := exists_nonzero_ortho_of_asymptotic_freedom os
  let ψ_val : GNSCompletedHilbert os := semigroupAvg os w 1
  obtain ⟨h_mem, h_H⟩ := semigroupAvg_mem_dom_and_H os w zero_le_one
  let ψ : gnsHamiltonianDom os := ⟨ψ_val, h_mem⟩
  have h_cont : ContinuousOn (gnsCompletedSemigroupCurve os w) (Set.Ici 0) :=
    gnsCompletedSemigroup_continuousOn os w
  have h_int : IntervalIntegrable (gnsCompletedSemigroupCurve os w) volume 0 1 :=
    (h_cont.mono (uIcc_subset_Ici_of_nonneg le_rfl zero_le_one)).intervalIntegrable
  have h_ortho : inner ℂ (gnsCompletedVacuum os) ψ_val = 0 := by
    change (innerSL ℂ (gnsCompletedVacuum os)) (∫ t in (0 : ℝ)..1, gnsCompletedSemigroupCurve os w t) = 0
    rw [← (innerSL ℂ (gnsCompletedVacuum os)).intervalIntegral_comp_comm h_int]
    have h_eq : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        innerSL ℂ (gnsCompletedVacuum os) (gnsCompletedSemigroupCurve os w t) = 0 := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      simp only [innerSL_apply_apply, gnsCompletedSemigroupCurve, dite_eq_left ht.1]
      rw [← gnsCompletedSemigroup_inner_symm os t ht.1,
          gnsCompletedSemigroup_vacuum os t ht.1, hw_ortho]
    rw [intervalIntegral.integral_congr h_eq, intervalIntegral.integral_zero]
  have h_ne : ψ_val ≠ 0 := by
    intro h0
    have h_in0 : (inner ℂ w ψ_val).re = 0 := by rw [h0, inner_zero_right, Complex.zero_re]
    have h_in_eq : (inner ℂ w ψ_val).re =
        ∫ t in (0 : ℝ)..1, (inner ℂ w (gnsCompletedSemigroupCurve os w t)).re := by
      change Complex.reCLM ((innerSL ℂ w) (∫ t in (0 : ℝ)..1, gnsCompletedSemigroupCurve os w t)) = _
      have h_int_in : IntervalIntegrable (fun t => (innerSL ℂ w) (gnsCompletedSemigroupCurve os w t)) volume 0 1 :=
        ((innerSL ℂ w).continuous.comp_continuousOn
          (h_cont.mono (uIcc_subset_Ici_of_nonneg le_rfl zero_le_one))).intervalIntegrable
      rw [← (innerSL ℂ w).intervalIntegral_comp_comm h_int,
          ← Complex.reCLM.intervalIntegral_comp_comm h_int_in]
      rfl
    have h_pos_fun : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ (inner ℂ w (gnsCompletedSemigroupCurve os w t)).re := by
      intro t ht
      simp only [gnsCompletedSemigroupCurve, dite_eq_left ht.1]
      have ht2 : 0 ≤ t / 2 := by linarith [ht.1]
      have h_add := ContinuousLinearMap.ext_iff.mp (gnsCompletedSemigroup_add os (t / 2) (t / 2) ht2 ht2) w
      simp only [ContinuousLinearMap.comp_apply] at h_add
      have h_sq_op : gnsCompletedSemigroup os t ht.1 w =
          gnsCompletedSemigroup os (t / 2) ht2 (gnsCompletedSemigroup os (t / 2) ht2 w) := by
        rw [gnsCompletedSemigroup_eq_of_eq os (by ring : t = t / 2 + t / 2) ht.1 (add_nonneg ht2 ht2), h_add]
      rw [h_sq_op, ← gnsCompletedSemigroup_inner_symm os (t / 2) ht2]
      have h_re : (inner ℂ (gnsCompletedSemigroup os (t / 2) ht2 w)
            (gnsCompletedSemigroup os (t / 2) ht2 w)).re =
          ‖gnsCompletedSemigroup os (t / 2) ht2 w‖ ^ 2 :=
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
      rw [h_re]
      exact sq_nonneg _
    have h_cont_re : ContinuousOn (fun t => (inner ℂ w (gnsCompletedSemigroupCurve os w t)).re) (Set.Icc 0 1) :=
      Complex.continuous_re.comp_continuousOn
        ((innerSL ℂ w).continuous.comp_continuousOn (h_cont.mono fun t ht => ht.1))
    have h_at0 : 0 < (inner ℂ w (gnsCompletedSemigroupCurve os w 0)).re := by
      rw [gnsCompletedSemigroupCurve_zero]
      have h_eq : (inner ℂ w w).re = ‖w‖ ^ 2 :=
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
      rw [h_eq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    let c : ℝ := (inner ℂ w (gnsCompletedSemigroupCurve os w 0)).re / 2
    have hc_pos : 0 < c := div_pos h_at0 zero_lt_two
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (h_cont_re 0 ⟨le_rfl, zero_le_one⟩)
      c hc_pos
    let η : ℝ := min 1 (δ / 2)
    have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hδ_pos zero_lt_two)
    have hη_le1 : η ≤ 1 := min_le_left _ _
    have h_int_lo : IntervalIntegrable (fun t => (inner ℂ w (gnsCompletedSemigroupCurve os w t)).re) volume 0 η :=
      (h_cont_re.mono (by rw [Set.uIcc_of_le hη_pos.le]; intro t ht; exact ⟨ht.1, le_trans ht.2 hη_le1⟩)).intervalIntegrable
    have h_int_hi : IntervalIntegrable (fun t => (inner ℂ w (gnsCompletedSemigroupCurve os w t)).re) volume η 1 :=
      (h_cont_re.mono (by rw [Set.uIcc_of_le hη_le1]; intro t ht; exact ⟨le_trans hη_pos.le ht.1, ht.2⟩)).intervalIntegrable
    have h_split := intervalIntegral.integral_add_adjacent_intervals h_int_lo h_int_hi
    have h_hi_nn : 0 ≤ ∫ t in η..1, (inner ℂ w (gnsCompletedSemigroupCurve os w t)).re :=
      intervalIntegral.integral_nonneg hη_le1 fun t ht => h_pos_fun t ⟨le_trans hη_pos.le ht.1, ht.2⟩
    have h_lo_ge : c * η ≤ ∫ t in (0 : ℝ)..η, (inner ℂ w (gnsCompletedSemigroupCurve os w t)).re := by
      have := intervalIntegral.integral_mono_on (f := fun _ : ℝ => c) hη_pos.le intervalIntegrable_const h_int_lo
        (fun t ht => by
          have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2 hη_le1⟩
          have hd : dist t 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
            exact lt_of_le_of_lt ht.2 (lt_of_le_of_lt (min_le_right _ _) (by linarith))
          have hb := hδ ht_icc hd
          rw [Real.dist_eq] at hb
          change c ≤ _
          dsimp [c] at hb ⊢
          linarith [(abs_lt.mp hb).1])
      simpa [mul_comm] using this
    linarith [h_in0, h_in_eq, h_split, h_hi_nn, h_lo_ge, mul_pos hc_pos hη_pos]
  have h_H_le : ‖gnsHamiltonian os ψ‖ ≤ 2 * ‖w‖ := by
    rw [h_H]
    have h1 : ‖gnsCompletedSemigroup os 1 zero_le_one w‖ ≤ ‖w‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_right (gnsCompletedSemigroup_norm_le_one os 1 zero_le_one) (norm_nonneg _)).trans_eq
          (one_mul _))
    calc ‖w - gnsCompletedSemigroup os 1 zero_le_one w‖
        ≤ ‖w‖ + ‖gnsCompletedSemigroup os 1 zero_le_one w‖ := norm_sub_le _ _
      _ ≤ 2 * ‖w‖ := by linarith
  have hψ_pos : 0 < ‖ψ_val‖ := norm_pos_iff.mpr h_ne
  let M : ℝ := 2 * ‖w‖ / ‖ψ_val‖
  have hM_pos : 0 < M := div_pos (mul_pos zero_lt_two (norm_pos_iff.mpr hw_ne)) hψ_pos
  refine ⟨M, ψ, hM_pos, h_ortho, h_ne, ?_⟩
  calc ‖gnsHamiltonian os ψ‖
      ≤ 2 * ‖w‖ := h_H_le
    _ = M * ‖ψ_val‖ := by dsimp [M]; field_simp [hψ_pos.ne']

/-- **Track 3 Part A Capstone**:
    For every `os : OsterwalderSchraderYangMills G Curv`, the canonical GNS generator
    `gnsHamiltonian os` on `gnsHamiltonianDom os ⊆ GNSCompletedHilbert os` is dense,
    symmetric, non-negative, annihilates `Ω`, satisfies the strict spectral gap
    `os.mass_rate * ‖ψ‖ ≤ ‖H ψ‖` on `Dom(H) ∩ Ωᗮ`, and admits a nonzero finite-mass
    excited state — all without any separability assumption or extra continuity axiom. -/
theorem gnsHamiltonian_has_mass_gap_unconditional
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    Dense (gnsHamiltonianDom os : Set (GNSCompletedHilbert os)) ∧
    (∀ φ ψ : gnsHamiltonianDom os,
      inner ℂ (gnsHamiltonian os φ) (ψ : GNSCompletedHilbert os) =
        inner ℂ (φ : GNSCompletedHilbert os) (gnsHamiltonian os ψ)) ∧
    (∀ ψ : gnsHamiltonianDom os,
      0 ≤ (inner ℂ (ψ : GNSCompletedHilbert os) (gnsHamiltonian os ψ)).re) ∧
    (gnsHamiltonian os ⟨gnsCompletedVacuum os, gnsCompletedVacuum_mem_dom os⟩ = 0) ∧
    (0 < os.mass_rate) ∧
    (∀ ψ : gnsHamiltonianDom os,
      inner ℂ (gnsCompletedVacuum os) (ψ : GNSCompletedHilbert os) = 0 →
      os.mass_rate * ‖(ψ : GNSCompletedHilbert os)‖ ≤ ‖gnsHamiltonian os ψ‖) ∧
    (∃ (M : ℝ) (ψ : gnsHamiltonianDom os),
      0 < M ∧
      inner ℂ (gnsCompletedVacuum os) (ψ : GNSCompletedHilbert os) = 0 ∧
      (ψ : GNSCompletedHilbert os) ≠ 0 ∧
      ‖gnsHamiltonian os ψ‖ ≤ M * ‖(ψ : GNSCompletedHilbert os)‖) :=
  ⟨gnsHamiltonianDom_dense os,
   gnsHamiltonian_symmetric os,
   gnsHamiltonian_nonneg os,
   gnsHamiltonian_vacuum os,
   os.mass_rate_pos,
   gnsHamiltonian_mass_gap_bound os,
   gnsHamiltonian_finite_mass_witness os⟩

end YangMills.Track3
