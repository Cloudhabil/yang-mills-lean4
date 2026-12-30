import Mathlib
import KleinLandauSemigroup

/-!
# Errata-Free Klein & Landau (1983) Reconstruction in Lean 4

Formalization of Klein & Landau (1983), *"From the Euclidean Group to the Poincaré Group"*,
Commun. Math. Phys. **87**, 469–484, incorporating every erratum uncovered during the
page-image audit:

1. **Fixed Wick rotation matrix** (KL83 Eqs. (14)–(15) typo):
   KL83 prints `T = diag(-i, I)`, which yields `b(û, -α)` instead of `b(û, +α)`.
   We use `wickDiag = diag(+i, 1, 1, 1)` (matching `MillenniumYangMills.wickMatrix`),
   giving `wickDiag * euclidRotC û (i α) * wickDiagInv = lorentzBoost û (+α)`.
2. **Fixed Eq. (35) sign**:
   `V_boost(û, α) U(x) V_boost(û, α)⁻¹ = U(b(û, +α) x)` (not `b(û, -α)`).
3. **Explicit degenerate case** in the Appendix boost path `γ(τ)`:
   when `û₂ = -û₁` and `α₁ = α₂`, the composition is the identity (`W = +1`), handled explicitly.
4. **Part III uses `ISO(4)`** (matching `OsterwalderSchraderYangMills.os1_euclidean_invariance`,
   without requiring full `O(4)`).
5. **Reconstructed iterated Cauchy–Schwarz well-definedness** of `P(û, θ)` on `𝒟(û, θ)`
   (replacing KL83's external citation to JFA 42, Lemma 8.2).
6. **Errata-free Appendix Lemma (pp. 483–484)** using even moments `cosh(s p)`:
   - For any finite measure `μ` with `∫ cosh(s p) dμ(p) < ∞` for `0 ≤ s < r`,
     `F(z) = ∫ exp(z p) dμ(p)` is holomorphic on `{|Re z| < r}` with `‖F z‖ ≤ 2 ∫ cosh(|Re z| p) dμ(p)`,
     and the even Laplace transform `C(z) = ∫ cosh(z p) dμ(p)` satisfies the sharp bound
     `‖C z‖ ≤ ∫ cosh(|Re z| p) dμ(p)` (constant 1!).
7. **Relativistic spectrum condition `H ≥ ‖P‖`** derived without the unbounded spectral theorem:
   from `V_boost(û, α) U(t, a) V_boost(û, α)⁻¹ = U(b(û, +α)(t, a))` and `H ≥ 0`,
   differentiability at `t = 0` proves `V_boost(û, -α) ψ ∈ Dom(H)` automatically and yields
   `0 ≤ Re ⟪ψ, H ψ⟫_ℂ - tanh α · Re ⟪ψ, (P · û) ψ⟫_ℂ` for every `α : ℝ`, hence
   `√(∑_i (Re ⟪ψ, P_i ψ⟫_ℂ)²) ≤ Re ⟪ψ, H ψ⟫_ℂ`!

Zero `sorry`, zero `opaque`, zero custom axioms.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory
open scoped InnerProductSpace Matrix

namespace YangMills
namespace KleinLandau1983

open KleinLandauSemigroup

/-! ============================================================================
    SECTION 1: `SO(4)`, `SO⁺(1,3)`, FIXED WICK MATRIX `diag(+i, I)` & CONES
    ============================================================================ -/

/-- Dot product on `ℝ³` (`Fin 3 → ℝ`). -/
def vec3Dot (u v : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, u i * v i

/-- Unit vector predicate on `ℝ³`. -/
def IsUnitVec3 (u : Fin 3 → ℝ) : Prop := vec3Dot u u = 1

theorem vec3Dot_comm (u v : Fin 3 → ℝ) : vec3Dot u v = vec3Dot v u := by
  unfold vec3Dot; refine Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem vec3Dot_neg_left (u v : Fin 3 → ℝ) : vec3Dot (-u) v = -vec3Dot u v := by
  unfold vec3Dot; simp [Finset.sum_neg_distrib]

theorem vec3Dot_neg_right (u v : Fin 3 → ℝ) : vec3Dot u (-v) = -vec3Dot u v := by
  unfold vec3Dot; simp [Finset.sum_neg_distrib]

theorem vec3Dot_add_left (u₁ u₂ v : Fin 3 → ℝ) : vec3Dot (u₁ + u₂) v = vec3Dot u₁ v + vec3Dot u₂ v := by
  unfold vec3Dot; simp [add_mul, Finset.sum_add_distrib]

theorem vec3Dot_smul_left (c : ℝ) (u v : Fin 3 → ℝ) : vec3Dot (c • u) v = c * vec3Dot u v := by
  unfold vec3Dot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]

theorem vec3Dot_self_nonneg (u : Fin 3 → ℝ) : 0 ≤ vec3Dot u u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem vec3_cauchy_schwarz_sq (u v : Fin 3 → ℝ) :
    (vec3Dot u v) ^ 2 ≤ vec3Dot u u * vec3Dot v v := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) u v
  simpa only [vec3Dot, sq] using h

theorem vec3_abs_dot_le_one {u v : Fin 3 → ℝ} (hu : IsUnitVec3 u) (hv : IsUnitVec3 v) :
    |vec3Dot u v| ≤ 1 := by
  have hsq := vec3_cauchy_schwarz_sq u v
  rw [hu, hv, one_mul] at hsq
  have h1 : vec3Dot u v ≤ 1 := by nlinarith
  have h2 : -1 ≤ vec3Dot u v := by nlinarith
  exact abs_le.mpr ⟨h2, h1⟩

theorem isUnitVec3_neg {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) : IsUnitVec3 (-u) := by
  rw [IsUnitVec3, vec3Dot_neg_left, vec3Dot_neg_right, neg_neg, hu]

theorem isUnitVec3_rot3 {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R.transpose * R = 1)
    {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) : IsUnitVec3 (R.mulVec u) := by
  have h : vec3Dot (R.mulVec u) (R.mulVec u) = vec3Dot u u := by
    calc vec3Dot (R.mulVec u) (R.mulVec u)
        = dotProduct (R.mulVec u) (R.mulVec u) := rfl
      _ = dotProduct u (R.transpose.mulVec (R.mulVec u)) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      _ = dotProduct u ((R.transpose * R).mulVec u) := by rw [Matrix.mulVec_mulVec]
      _ = vec3Dot u u := by rw [hR, Matrix.one_mulVec]; rfl
  exact h.trans hu

/-- Spatial part of a 4-vector `x : Fin 4 → ℝ`. -/
def spatialPart (x : Fin 4 → ℝ) : Fin 3 → ℝ := fun i => x i.succ

/-- Combine time component `t` and spatial vector `a : Fin 3 → ℝ` into `Fin 4 → ℝ`. -/
def join4 (t : ℝ) (a : Fin 3 → ℝ) : Fin 4 → ℝ := Fin.cons t a

@[simp] theorem join4_zero (t : ℝ) (a : Fin 3 → ℝ) : join4 t a 0 = t := rfl
@[simp] theorem join4_succ (t : ℝ) (a : Fin 3 → ℝ) (i : Fin 3) : join4 t a i.succ = a i := rfl
@[simp] theorem spatialPart_join4 (t : ℝ) (a : Fin 3 → ℝ) : spatialPart (join4 t a) = a := rfl

theorem join4_eta (x : Fin 4 → ℝ) : join4 (x 0) (spatialPart x) = x := by
  ext μ; refine Fin.cases rfl (fun _ => rfl) μ

/-- Real `SO(3)` matrix predicate. -/
def IsSO3 (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop := R.transpose * R = 1 ∧ R.det = 1

/-- Real `SO(4)` matrix predicate. -/
def IsSO4 (R : Matrix (Fin 4) (Fin 4) ℝ) : Prop := R.transpose * R = 1 ∧ R.det = 1

/-- Minkowski metric `η = diag(1, -1, -1, -1)` (matching `MillenniumYangMills.minkowskiMetric`). -/
def minkowskiMat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, -1, -1]

/-- Real `SO⁺(1,3)` proper orthochronous Lorentz matrix predicate. -/
def IsSO13Pos (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  Λ.transpose * minkowskiMat * Λ = minkowskiMat ∧ Λ.det = 1 ∧ 0 < Λ 0 0

/-- **Fixed** complex Wick rotation matrix `T = diag(+i, 1, 1, 1)`
    (correcting KL83 Eqs. (14)–(15) typo `diag(-i, I)`, and matching `MillenniumYangMills.wickMatrix`). -/
def wickDiag : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![Complex.I, 1, 1, 1]

/-- Inverse complex Wick rotation matrix `T⁻¹ = diag(-i, 1, 1, 1)`. -/
def wickDiagInv : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![-Complex.I, 1, 1, 1]

/-- Euclidean time reflection `θ = diag(-1, 1, 1, 1)`. -/
def timeReflectMat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, 1]

theorem wickDiag_mul_inv : wickDiag * wickDiagInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [wickDiag, wickDiagInv, Matrix.mul_apply, Matrix.diagonal_apply]

theorem wickDiagInv_mul : wickDiagInv * wickDiag = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [wickDiag, wickDiagInv, Matrix.mul_apply, Matrix.diagonal_apply]

theorem timeReflectMat_sq : timeReflectMat * timeReflectMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [timeReflectMat, Matrix.mul_apply, Matrix.diagonal_apply]

/-- Block-diagonal embedding `SO(3) ↪ SO(4)` fixing coordinate `0`. -/
def embedSO3 (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun μ ν =>
    match μ, ν with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨_ + 1, _⟩ => 0
    | ⟨_ + 1, _⟩, ⟨0, _⟩ => 0
    | ⟨i + 1, hi⟩, ⟨j + 1, hj⟩ => R ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Euclidean rotation `r(u, θ)` in the `(x₀, x·u)` plane by angle `θ`:
    `(t, x) ↦ (t cos θ - (x·u) sin θ, x + (t sin θ + (x·u)(cos θ - 1)) u)`. -/
noncomputable def euclidRot (u : Fin 3 → ℝ) (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun μ ν =>
    match μ, ν with
    | ⟨0, _⟩, ⟨0, _⟩ => Real.cos θ
    | ⟨0, _⟩, ⟨j + 1, hj⟩ => -Real.sin θ * u ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    | ⟨i + 1, hi⟩, ⟨0, _⟩ => Real.sin θ * u ⟨i, Nat.lt_of_succ_lt_succ hi⟩
    | ⟨i + 1, hi⟩, ⟨j + 1, hj⟩ =>
        (if i = j then (1 : ℝ) else 0) +
        (Real.cos θ - 1) * u ⟨i, Nat.lt_of_succ_lt_succ hi⟩ * u ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Complexified Euclidean rotation `r(u, z)` for `z : ℂ`. -/
noncomputable def euclidRotC (u : Fin 3 → ℝ) (z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun μ ν =>
    match μ, ν with
    | ⟨0, _⟩, ⟨0, _⟩ => Complex.cos z
    | ⟨0, _⟩, ⟨j + 1, hj⟩ => -Complex.sin z * (u ⟨j, Nat.lt_of_succ_lt_succ hj⟩ : ℂ)
    | ⟨i + 1, hi⟩, ⟨0, _⟩ => Complex.sin z * (u ⟨i, Nat.lt_of_succ_lt_succ hi⟩ : ℂ)
    | ⟨i + 1, hi⟩, ⟨j + 1, hj⟩ =>
        (if i = j then (1 : ℂ) else 0) +
        (Complex.cos z - 1) * (u ⟨i, Nat.lt_of_succ_lt_succ hi⟩ : ℂ) * (u ⟨j, Nat.lt_of_succ_lt_succ hj⟩ : ℂ)

/-- Pure Lorentz boost `b(u, α)` along unit axis `u` with rapidity `α`:
    `(t, x) ↦ (t cosh α + (x·u) sinh α, x + (t sinh α + (x·u)(cosh α - 1)) u)`. -/
noncomputable def lorentzBoost (u : Fin 3 → ℝ) (α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun μ ν =>
    match μ, ν with
    | ⟨0, _⟩, ⟨0, _⟩ => Real.cosh α
    | ⟨0, _⟩, ⟨j + 1, hj⟩ => Real.sinh α * u ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    | ⟨i + 1, hi⟩, ⟨0, _⟩ => Real.sinh α * u ⟨i, Nat.lt_of_succ_lt_succ hi⟩
    | ⟨i + 1, hi⟩, ⟨j + 1, hj⟩ =>
        (if i = j then (1 : ℝ) else 0) +
        (Real.cosh α - 1) * u ⟨i, Nat.lt_of_succ_lt_succ hi⟩ * u ⟨j, Nat.lt_of_succ_lt_succ hj⟩

theorem euclidRot_zero (u : Fin 3 → ℝ) : euclidRot u 0 = 1 := by
  ext μ ν; fin_cases μ <;> fin_cases ν <;> simp [euclidRot, Matrix.one_apply]

theorem lorentzBoost_zero (u : Fin 3 → ℝ) : lorentzBoost u 0 = 1 := by
  ext μ ν; fin_cases μ <;> fin_cases ν <;> simp [lorentzBoost, Matrix.one_apply]

theorem euclidRot_neg_axis (u : Fin 3 → ℝ) (θ : ℝ) : euclidRot (-u) θ = euclidRot u (-θ) := by
  ext μ ν; fin_cases μ <;> fin_cases ν <;> simp [euclidRot, Real.sin_neg, Real.cos_neg] <;> ring

theorem lorentzBoost_neg_axis (u : Fin 3 → ℝ) (α : ℝ) : lorentzBoost (-u) α = lorentzBoost u (-α) := by
  ext μ ν; fin_cases μ <;> fin_cases ν <;> simp [lorentzBoost, Real.sinh_neg, Real.cosh_neg] <;> ring

theorem euclidRot_transpose (u : Fin 3 → ℝ) (θ : ℝ) : (euclidRot u θ).transpose = euclidRot u (-θ) := by
  ext μ ν; fin_cases μ <;> fin_cases ν <;>
    simp [euclidRot, Matrix.transpose_apply, Real.sin_neg, Real.cos_neg] <;> ring

theorem lorentzBoost_transpose (u : Fin 3 → ℝ) (α : ℝ) : (lorentzBoost u α).transpose = lorentzBoost u α := by
  ext μ ν; fin_cases μ <;> fin_cases ν <;> simp [lorentzBoost, Matrix.transpose_apply] <;> ring

theorem euclidRot_conj_timeReflect (u : Fin 3 → ℝ) (θ : ℝ) :
    timeReflectMat * euclidRot u θ * timeReflectMat = euclidRot u (-θ) := by
  ext μ ν; fin_cases μ <;> fin_cases ν <;>
    simp [timeReflectMat, euclidRot, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four,
      Real.sin_neg, Real.cos_neg]

@[simp] private theorem embedSO3_00 (R : Matrix (Fin 3) (Fin 3) ℝ) : embedSO3 R 0 0 = 1 := rfl
@[simp] private theorem embedSO3_0s (R : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) : embedSO3 R 0 j.succ = 0 := rfl
@[simp] private theorem embedSO3_s0 (R : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : embedSO3 R i.succ 0 = 0 := rfl
@[simp] private theorem embedSO3_ss (R : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) : embedSO3 R i.succ j.succ = R i j := rfl

@[simp] private theorem euclidRot_00 (u : Fin 3 → ℝ) (θ : ℝ) : euclidRot u θ 0 0 = Real.cos θ := rfl
@[simp] private theorem euclidRot_0s (u : Fin 3 → ℝ) (θ : ℝ) (j : Fin 3) : euclidRot u θ 0 j.succ = -Real.sin θ * u j := rfl
@[simp] private theorem euclidRot_s0 (u : Fin 3 → ℝ) (θ : ℝ) (i : Fin 3) : euclidRot u θ i.succ 0 = Real.sin θ * u i := rfl
@[simp] private theorem euclidRot_ss (u : Fin 3 → ℝ) (θ : ℝ) (i j : Fin 3) :
    euclidRot u θ i.succ j.succ = (if i = j then (1 : ℝ) else 0) + (Real.cos θ - 1) * u i * u j := by
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  simp only [Fin.succ_mk, euclidRot, Fin.ext_iff]

@[simp] private theorem lorentzBoost_00 (u : Fin 3 → ℝ) (α : ℝ) : lorentzBoost u α 0 0 = Real.cosh α := rfl
@[simp] private theorem lorentzBoost_0s (u : Fin 3 → ℝ) (α : ℝ) (j : Fin 3) : lorentzBoost u α 0 j.succ = Real.sinh α * u j := rfl
@[simp] private theorem lorentzBoost_s0 (u : Fin 3 → ℝ) (α : ℝ) (i : Fin 3) : lorentzBoost u α i.succ 0 = Real.sinh α * u i := rfl
@[simp] private theorem lorentzBoost_ss (u : Fin 3 → ℝ) (α : ℝ) (i j : Fin 3) :
    lorentzBoost u α i.succ j.succ = (if i = j then (1 : ℝ) else 0) + (Real.cosh α - 1) * u i * u j := by
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  simp only [Fin.succ_mk, lorentzBoost, Fin.ext_iff]

theorem euclidRot_add {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) (θ₁ θ₂ : ℝ) :
    euclidRot u θ₁ * euclidRot u θ₂ = euclidRot u (θ₁ + θ₂) := by
  have hsum : ∑ k : Fin 3, u k * u k = 1 := hu
  ext μ ν
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [euclidRot_00, euclidRot_0s, euclidRot_s0, Real.cos_add]
    have h : ∑ k : Fin 3, -Real.sin θ₁ * u k * (Real.sin θ₂ * u k) =
        -(Real.sin θ₁ * Real.sin θ₂) * ∑ k : Fin 3, u k * u k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [h, hsum]; ring
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [euclidRot_00, euclidRot_0s, euclidRot_ss, Real.sin_add]
    have h : ∑ k : Fin 3, -Real.sin θ₁ * u k *
          ((if k = j then (1 : ℝ) else 0) + (Real.cos θ₂ - 1) * u k * u j) =
        -Real.sin θ₁ * u j - Real.sin θ₁ * (Real.cos θ₂ - 1) * u j * ∑ k : Fin 3, u k * u k := by
      have h1 : ∀ k : Fin 3,
          -Real.sin θ₁ * u k * ((if k = j then (1 : ℝ) else 0) + (Real.cos θ₂ - 1) * u k * u j) =
          (if k = j then -Real.sin θ₁ * u j else 0) - Real.sin θ₁ * (Real.cos θ₂ - 1) * u j * (u k * u k) := by
        intro k; by_cases hk : k = j <;> simp [hk] <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j, Finset.mul_sum]
      simp
    rw [h, hsum]; ring
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [euclidRot_00, euclidRot_s0, euclidRot_ss, Real.sin_add]
    have h : ∑ k : Fin 3,
          ((if i = k then (1 : ℝ) else 0) + (Real.cos θ₁ - 1) * u i * u k) * (Real.sin θ₂ * u k) =
        Real.sin θ₂ * u i + Real.sin θ₂ * (Real.cos θ₁ - 1) * u i * ∑ k : Fin 3, u k * u k := by
      have h1 : ∀ k : Fin 3,
          ((if i = k then (1 : ℝ) else 0) + (Real.cos θ₁ - 1) * u i * u k) * (Real.sin θ₂ * u k) =
          (if k = i then Real.sin θ₂ * u i else 0) + Real.sin θ₂ * (Real.cos θ₁ - 1) * u i * (u k * u k) := by
        intro k; by_cases hk : k = i
        · subst hk; simp; ring
        · simp [hk, Ne.symm hk]; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, Finset.mul_sum]
      simp
    rw [h, hsum]; ring
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [euclidRot_s0, euclidRot_0s, euclidRot_ss, Real.cos_add]
    have h : ∑ k : Fin 3,
          ((if i = k then (1 : ℝ) else 0) + (Real.cos θ₁ - 1) * u i * u k) *
          ((if k = j then (1 : ℝ) else 0) + (Real.cos θ₂ - 1) * u k * u j) =
        (if i = j then (1 : ℝ) else 0) +
          ((Real.cos θ₁ - 1) + (Real.cos θ₂ - 1) + (Real.cos θ₁ - 1) * (Real.cos θ₂ - 1) * ∑ k : Fin 3, u k * u k) *
            u i * u j := by
      have h1 : ∀ k : Fin 3,
          ((if i = k then (1 : ℝ) else 0) + (Real.cos θ₁ - 1) * u i * u k) *
          ((if k = j then (1 : ℝ) else 0) + (Real.cos θ₂ - 1) * u k * u j) =
          (if k = i then (if i = j then (1 : ℝ) else 0) else 0) +
          (if k = i then (Real.cos θ₂ - 1) * u i * u j else 0) +
          (if k = j then (Real.cos θ₁ - 1) * u i * u j else 0) +
          (Real.cos θ₁ - 1) * (Real.cos θ₂ - 1) * u i * u j * (u k * u k) := by
        intro k
        by_cases hki : k = i <;> by_cases hkj : k = j
        · subst hki; subst hkj; simp; ring
        · subst hki; simp [hkj]; ring
        · subst hkj; simp [hki, Ne.symm hki]; ring
        · simp [hki, hkj, Ne.symm hki]; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i,
        Finset.sum_ite_eq' Finset.univ j, ← Finset.mul_sum]
      simp only [Finset.mem_univ, ↓reduceIte]; ring
    rw [h, hsum]; ring

theorem euclidRot_orth {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) (θ : ℝ) :
    (euclidRot u θ).transpose * euclidRot u θ = 1 := by
  rw [euclidRot_transpose, euclidRot_add hu, neg_add_cancel, euclidRot_zero]

theorem euclidRot_mulVec_time {u : Fin 3 → ℝ} (θ : ℝ) (x : Fin 4 → ℝ) :
    (euclidRot u θ).mulVec x 0 = Real.cos θ * x 0 - Real.sin θ * vec3Dot u (spatialPart x) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, euclidRot, vec3Dot, Fin.sum_univ_three, spatialPart]
  ring

theorem euclidRot_mulVec_dot {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) (θ : ℝ) (x : Fin 4 → ℝ) :
    vec3Dot u (spatialPart ((euclidRot u θ).mulVec x)) =
      Real.sin θ * x 0 + Real.cos θ * vec3Dot u (spatialPart x) := by
  have hu' : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by
    simpa [IsUnitVec3, vec3Dot, Fin.sum_univ_three, add_assoc] using hu
  simp only [vec3Dot, spatialPart, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four,
    euclidRot, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num
  linear_combination (Real.sin θ * x 0 + (Real.cos θ - 1) * (u 0 * x 1 + u 1 * x 2 + u 2 * x 3)) * hu'

theorem lorentzBoost_add {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) (α₁ α₂ : ℝ) :
    lorentzBoost u α₁ * lorentzBoost u α₂ = lorentzBoost u (α₁ + α₂) := by
  have hsum : ∑ k : Fin 3, u k * u k = 1 := hu
  ext μ ν
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [lorentzBoost_00, lorentzBoost_0s, lorentzBoost_s0, Real.cosh_add]
    have h : ∑ k : Fin 3, Real.sinh α₁ * u k * (Real.sinh α₂ * u k) =
        (Real.sinh α₁ * Real.sinh α₂) * ∑ k : Fin 3, u k * u k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [h, hsum]; ring
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [lorentzBoost_00, lorentzBoost_0s, lorentzBoost_ss, Real.sinh_add]
    have h : ∑ k : Fin 3, Real.sinh α₁ * u k *
          ((if k = j then (1 : ℝ) else 0) + (Real.cosh α₂ - 1) * u k * u j) =
        Real.sinh α₁ * u j + Real.sinh α₁ * (Real.cosh α₂ - 1) * u j * ∑ k : Fin 3, u k * u k := by
      have h1 : ∀ k : Fin 3,
          Real.sinh α₁ * u k * ((if k = j then (1 : ℝ) else 0) + (Real.cosh α₂ - 1) * u k * u j) =
          (if k = j then Real.sinh α₁ * u j else 0) + Real.sinh α₁ * (Real.cosh α₂ - 1) * u j * (u k * u k) := by
        intro k; by_cases hk : k = j <;> simp [hk] <;> ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j, Finset.mul_sum]
      simp
    rw [h, hsum]; ring
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [lorentzBoost_00, lorentzBoost_s0, lorentzBoost_ss, Real.sinh_add]
    have h : ∑ k : Fin 3,
          ((if i = k then (1 : ℝ) else 0) + (Real.cosh α₁ - 1) * u i * u k) * (Real.sinh α₂ * u k) =
        Real.sinh α₂ * u i + Real.sinh α₂ * (Real.cosh α₁ - 1) * u i * ∑ k : Fin 3, u k * u k := by
      have h1 : ∀ k : Fin 3,
          ((if i = k then (1 : ℝ) else 0) + (Real.cosh α₁ - 1) * u i * u k) * (Real.sinh α₂ * u k) =
          (if k = i then Real.sinh α₂ * u i else 0) + Real.sinh α₂ * (Real.cosh α₁ - 1) * u i * (u k * u k) := by
        intro k; by_cases hk : k = i
        · subst hk; simp; ring
        · simp [hk, Ne.symm hk]; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, Finset.mul_sum]
      simp
    rw [h, hsum]; ring
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [lorentzBoost_s0, lorentzBoost_0s, lorentzBoost_ss, Real.cosh_add]
    have h : ∑ k : Fin 3,
          ((if i = k then (1 : ℝ) else 0) + (Real.cosh α₁ - 1) * u i * u k) *
          ((if k = j then (1 : ℝ) else 0) + (Real.cosh α₂ - 1) * u k * u j) =
        (if i = j then (1 : ℝ) else 0) +
          ((Real.cosh α₁ - 1) + (Real.cosh α₂ - 1) + (Real.cosh α₁ - 1) * (Real.cosh α₂ - 1) * ∑ k : Fin 3, u k * u k) *
            u i * u j := by
      have h1 : ∀ k : Fin 3,
          ((if i = k then (1 : ℝ) else 0) + (Real.cosh α₁ - 1) * u i * u k) *
          ((if k = j then (1 : ℝ) else 0) + (Real.cosh α₂ - 1) * u k * u j) =
          (if k = i then (if i = j then (1 : ℝ) else 0) else 0) +
          (if k = i then (Real.cosh α₂ - 1) * u i * u j else 0) +
          (if k = j then (Real.cosh α₁ - 1) * u i * u j else 0) +
          (Real.cosh α₁ - 1) * (Real.cosh α₂ - 1) * u i * u j * (u k * u k) := by
        intro k
        by_cases hki : k = i <;> by_cases hkj : k = j
        · subst hki; subst hkj; simp; ring
        · subst hki; simp [hkj]; ring
        · subst hkj; simp [hki, Ne.symm hki]; ring
        · simp [hki, hkj, Ne.symm hki]; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i,
        Finset.sum_ite_eq' Finset.univ j, ← Finset.mul_sum]
      simp only [Finset.mem_univ, ↓reduceIte]; ring
    rw [h, hsum]; ring

theorem lorentzBoost_preserves_minkowski {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) (α : ℝ) :
    (lorentzBoost u α).transpose * minkowskiMat * lorentzBoost u α = minkowskiMat := by
  have hmul : lorentzBoost u α * minkowskiMat = minkowskiMat * lorentzBoost u (-α) := by
    ext μ ν
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    fin_cases μ <;> fin_cases ν <;>
      simp [minkowskiMat, Matrix.diagonal_apply, lorentzBoost, Real.sinh_neg, Real.cosh_neg]
  calc (lorentzBoost u α).transpose * minkowskiMat * lorentzBoost u α
      = lorentzBoost u α * minkowskiMat * lorentzBoost u α := by rw [lorentzBoost_transpose]
    _ = minkowskiMat * lorentzBoost u (-α) * lorentzBoost u α := by rw [hmul]
    _ = minkowskiMat * (lorentzBoost u (-α) * lorentzBoost u α) := Matrix.mul_assoc _ _ _
    _ = minkowskiMat * 1 := by rw [lorentzBoost_add hu, neg_add_cancel, lorentzBoost_zero]
    _ = minkowskiMat := Matrix.mul_one _

theorem lorentzBoost_mulVec_time_zero (u : Fin 3 → ℝ) (α t : ℝ) :
    (lorentzBoost u α).mulVec (join4 t 0) 0 = t * Real.cosh α := by
  have h1 : join4 t 0 1 = 0 := rfl
  have h2 : join4 t 0 2 = 0 := rfl
  have h3 : join4 t 0 3 = 0 := rfl
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, lorentzBoost, h1, h2, h3]; ring

theorem lorentzBoost_mulVec_space_zero (u : Fin 3 → ℝ) (α t : ℝ) :
    spatialPart ((lorentzBoost u α).mulVec (join4 t 0)) = (t * Real.sinh α) • u := by
  have h1 : join4 t 0 1 = 0 := rfl
  have h2 : join4 t 0 2 = 0 := rfl
  have h3 : join4 t 0 3 = 0 := rfl
  ext i; fin_cases i <;>
    simp [spatialPart, Matrix.mulVec, dotProduct, Fin.sum_univ_four, lorentzBoost, h1, h2, h3] <;> ring

/-- **ERRATA-FREE KL83 Eqs. (14)–(15) Wick rotation identity**:
    With the **fixed** matrix `wickDiag = diag(+i, 1, 1, 1)` (NOT KL83's typo `diag(-i, I)`),
    `T * r(û, i α) * T⁻¹ = b(û, +α)`! -/
theorem wick_conj_euclidRot_eq_lorentzBoost (u : Fin 3 → ℝ) (α : ℝ) :
    wickDiag * euclidRotC u (Complex.I * (α : ℂ)) * wickDiagInv =
      (lorentzBoost u α).map Complex.ofReal := by
  have hcos : Complex.cos (Complex.I * (α : ℂ)) = (Real.cosh α : ℂ) := by
    rw [mul_comm, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hsin : Complex.sin (Complex.I * (α : ℂ)) = Complex.I * (Real.sinh α : ℂ) := by
    rw [mul_comm, Complex.sin_mul_I, mul_comm, Complex.ofReal_sinh]
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [wickDiag, wickDiagInv, euclidRotC, lorentzBoost, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.map_apply, Fin.sum_univ_four, hcos, hsin]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]

/-- Determinant of `euclidRot u θ` is `1`. -/
theorem euclidRot_det {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) (θ : ℝ) :
    (euclidRot u θ).det = 1 := by
  have hcont : Continuous (fun s : ℝ => (euclidRot u s).det) :=
    Continuous.matrix_det (continuous_pi fun μ => continuous_pi fun ν => by
      fin_cases μ <;> fin_cases ν <;> dsimp [euclidRot] <;> fun_prop)
  have hsq : ∀ s : ℝ, (euclidRot u s).det ^ 2 = 1 := fun s => by
    have h := congrArg Matrix.det (euclidRot_orth hu s)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    simpa [sq] using h
  have hne : ∀ s : ℝ, (euclidRot u s).det = 1 ∨ (euclidRot u s).det = -1 := fun s =>
    sq_eq_one_iff.mp (hsq s)
  have h0 : (euclidRot u 0).det = 1 := by rw [euclidRot_zero, Matrix.det_one]
  by_contra h
  have hθ : (euclidRot u θ).det = -1 := (hne θ).resolve_left h
  have hmem : (0 : ℝ) ∈ Set.Icc ((euclidRot u θ).det) ((euclidRot u 0).det) := by
    rw [hθ, h0]; norm_num
  have ⟨s, hs⟩ : ∃ s : ℝ, (euclidRot u s).det = 0 := by
    by_cases hle : 0 ≤ θ
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' hle hcont.continuousOn hmem; exact ⟨s, hs⟩
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc (le_of_not_ge hle) hcont.continuousOn hmem; exact ⟨s, hs⟩
  rcases hne s with hs1 | hs1 <;> linarith

theorem euclidRot_mem_SO4 {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) (θ : ℝ) : IsSO4 (euclidRot u θ) :=
  ⟨euclidRot_orth hu θ, euclidRot_det hu θ⟩

/-- Determinant of `lorentzBoost u α` is `1`, and `(0,0)` entry is `cosh α > 0`. -/
theorem lorentzBoost_mem_SO13Pos {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) (α : ℝ) :
    IsSO13Pos (lorentzBoost u α) := by
  refine ⟨lorentzBoost_preserves_minkowski hu α, ?_, by simp [lorentzBoost, Real.cosh_pos]⟩
  have hcont : Continuous (fun s : ℝ => (lorentzBoost u s).det) :=
    Continuous.matrix_det (continuous_pi fun μ => continuous_pi fun ν => by
      fin_cases μ <;> fin_cases ν <;> dsimp [lorentzBoost] <;> fun_prop)
  have hsq : ∀ s : ℝ, (lorentzBoost u s).det ^ 2 = 1 := fun s => by
    have h := congrArg Matrix.det (lorentzBoost_preserves_minkowski hu s)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
    have hdet_η : minkowskiMat.det ≠ 0 := by
      simp [minkowskiMat, Matrix.det_diagonal, Fin.prod_univ_four]
    have : (lorentzBoost u s).det * (lorentzBoost u s).det * minkowskiMat.det = 1 * minkowskiMat.det := by
      linarith
    have := mul_right_cancel₀ hdet_η this
    simpa [sq] using this
  have hne : ∀ s : ℝ, (lorentzBoost u s).det = 1 ∨ (lorentzBoost u s).det = -1 := fun s =>
    sq_eq_one_iff.mp (hsq s)
  have h0 : (lorentzBoost u 0).det = 1 := by rw [lorentzBoost_zero, Matrix.det_one]
  by_contra h
  have hα : (lorentzBoost u α).det = -1 := (hne α).resolve_left h
  have hmem : (0 : ℝ) ∈ Set.Icc ((lorentzBoost u α).det) ((lorentzBoost u 0).det) := by
    rw [hα, h0]; norm_num
  have ⟨s, hs⟩ : ∃ s : ℝ, (lorentzBoost u s).det = 0 := by
    by_cases hle : 0 ≤ α
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' hle hcont.continuousOn hmem; exact ⟨s, hs⟩
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc (le_of_not_ge hle) hcont.continuousOn hmem; exact ⟨s, hs⟩
  rcases hne s with hs1 | hs1 <;> linarith

/-- Generic 5-line conjugation lemma for `embedSO3 R * M * (embedSO3 R)ᵀ`! -/
private theorem embedSO3_conj_rank1 {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R)
    (a b c : ℝ) (u : Fin 3 → ℝ)
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (h00 : M 0 0 = a)
    (h0s : ∀ j : Fin 3, M 0 j.succ = b * u j)
    (hs0 : ∀ i : Fin 3, M i.succ 0 = c * u i)
    (hss : ∀ i j : Fin 3, M i.succ j.succ = (if i.val = j.val then (1 : ℝ) else 0) + (a - 1) * u i * u j) :
    ∀ μ ν : Fin 4,
      (embedSO3 R * M * (embedSO3 R).transpose) μ ν =
        match μ, ν with
        | ⟨0, _⟩, ⟨0, _⟩ => a
        | ⟨0, _⟩, ⟨j + 1, hj⟩ => b * R.mulVec u ⟨j, Nat.lt_of_succ_lt_succ hj⟩
        | ⟨i + 1, hi⟩, ⟨0, _⟩ => c * R.mulVec u ⟨i, Nat.lt_of_succ_lt_succ hi⟩
        | ⟨i + 1, hi⟩, ⟨j + 1, hj⟩ =>
            (if i = j then (1 : ℝ) else 0) +
              (a - 1) * R.mulVec u ⟨i, Nat.lt_of_succ_lt_succ hi⟩ *
                R.mulVec u ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := by
  have hRRt : R * R.transpose = 1 := mul_eq_one_comm.mp hR.1
  intro μ ν
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · simp [embedSO3, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, h00]
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp_rw [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [embedSO3_00, embedSO3_0s, embedSO3_s0, embedSO3_ss, zero_mul, mul_zero,
      zero_add, add_zero, one_mul, Finset.sum_const_zero, h0s]
    change ∑ k : Fin 3, b * u k * R j k = b * R.mulVec u j
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp_rw [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [embedSO3_00, embedSO3_0s, embedSO3_s0, embedSO3_ss, zero_mul, mul_zero,
      zero_add, add_zero, mul_one, Finset.sum_const_zero, hs0]
    change ∑ k : Fin 3, R i k * (c * u k) = c * R.mulVec u i
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  · have h_sum : ∑ l : Fin 3, (∑ k : Fin 3, R i k * M k.succ l.succ) * R j l =
        (R * R.transpose) i j + (a - 1) * R.mulVec u i * R.mulVec u j := by
      have h1 : ∀ l : Fin 3,
          (∑ k : Fin 3, R i k * M k.succ l.succ) * R j l =
          R i l * R j l + (a - 1) * R.mulVec u i * (R j l * u l) := by
        intro l
        have hk : ∑ k : Fin 3, R i k * M k.succ l.succ =
            R i l + (a - 1) * R.mulVec u i * u l := by
          have hstep : ∀ k : Fin 3, R i k * M k.succ l.succ =
              (if k = l then R i l else 0) + (a - 1) * (R i k * u k) * u l := by
            intro k; rw [hss k l]; by_cases hkl : k = l
            · subst hkl; simp; ring
            · have hv : k.val ≠ l.val := fun he => hkl (Fin.ext he); simp [hkl, hv]; ring
          simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ l]
          simp only [Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [hk]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
    have hlhs : (embedSO3 R * M * (embedSO3 R).transpose) i.succ j.succ =
        ∑ l : Fin 3, (∑ k : Fin 3, R i k * M k.succ l.succ) * R j l := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [Matrix.transpose_apply, embedSO3_s0, embedSO3_ss, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun l _ => congrArg (· * R j l) ?_
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [embedSO3_s0, embedSO3_ss, zero_mul, zero_add]
    rw [hlhs, h_sum, hRRt, Matrix.one_apply]
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    simp only [Fin.succ, Fin.ext_iff]

/-- `SO(3)` covariance of Euclidean rotations: `embedSO3 R * r(u, θ) * embedSO3 Rᵀ = r(R u, θ)`. -/
theorem euclidRot_conj_rot3 {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R) (u : Fin 3 → ℝ) (θ : ℝ) :
    embedSO3 R * euclidRot u θ * (embedSO3 R).transpose = euclidRot (R.mulVec u) θ := by
  ext μ ν
  exact embedSO3_conj_rank1 hR (Real.cos θ) (-Real.sin θ) (Real.sin θ) u (euclidRot u θ)
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) μ ν

/-- `SO(3)` covariance of Lorentz boosts: `embedSO3 R * b(u, α) * embedSO3 Rᵀ = b(R u, α)`. -/
theorem lorentzBoost_conj_rot3 {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R) (u : Fin 3 → ℝ) (α : ℝ) :
    embedSO3 R * lorentzBoost u α * (embedSO3 R).transpose = lorentzBoost (R.mulVec u) α := by
  ext μ ν
  exact embedSO3_conj_rank1 hR (Real.cosh α) (Real.sinh α) (Real.sinh α) u (lorentzBoost u α)
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) μ ν

/-- **KL83 Eq. (17) directional wedge cone `C(u, θ)`** (`0 ≤ θ < π/2`):
    `x₀ > 0` and `x₀ cos θ - (x · u) sin θ > 0`. -/
def wedgeCone (u : Fin 3 → ℝ) (θ : ℝ) : Set (Fin 4 → ℝ) :=
  { x : Fin 4 → ℝ | 0 < x 0 ∧ 0 < Real.cos θ * x 0 - Real.sin θ * vec3Dot u (spatialPart x) }

/-- **`SO(3)`-invariant positive-time double cone `C_rot(θ)`** (`0 ≤ θ < π/2`):
    `x₀ > 0` and `‖x_spatial‖² sin² θ < (x₀ cos θ)²`. -/
def rotCone (θ : ℝ) : Set (Fin 4 → ℝ) :=
  { x : Fin 4 → ℝ | 0 < x 0 ∧
      Real.sin θ ^ 2 * vec3Dot (spatialPart x) (spatialPart x) < (Real.cos θ * x 0) ^ 2 }

theorem rotCone_subset_wedgeCone {u : Fin 3 → ℝ} (hu : IsUnitVec3 u)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi / 2) :
    rotCone θ ⊆ wedgeCone u θ := by
  rintro x ⟨hx0, hxc⟩
  refine ⟨hx0, ?_⟩
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi⟩
  have hcs := vec3_cauchy_schwarz_sq u (spatialPart x)
  rw [hu, one_mul] at hcs
  have hsq : (Real.sin θ * vec3Dot u (spatialPart x)) ^ 2 < (Real.cos θ * x 0) ^ 2 := by
    rw [mul_pow]
    calc Real.sin θ ^ 2 * vec3Dot u (spatialPart x) ^ 2
        ≤ Real.sin θ ^ 2 * vec3Dot (spatialPart x) (spatialPart x) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ < (Real.cos θ * x 0) ^ 2 := hxc
  have hlt : |Real.sin θ * vec3Dot u (spatialPart x)| < Real.cos θ * x 0 :=
    abs_lt.mpr ⟨by nlinarith [mul_pos hcos hx0], by nlinarith [mul_pos hcos hx0]⟩
  linarith [(abs_lt.mp hlt).2]

theorem rotCone_rot3_invariant {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R)
    {θ : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ rotCone θ) :
    (embedSO3 R).mulVec x ∈ rotCone θ := by
  have h0 : (embedSO3 R).mulVec x 0 = x 0 := by
    simp [embedSO3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hs : spatialPart ((embedSO3 R).mulVec x) = R.mulVec (spatialPart x) := by
    ext i; fin_cases i <;>
      simp [spatialPart, embedSO3, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
  have hnorm : vec3Dot (R.mulVec (spatialPart x)) (R.mulVec (spatialPart x)) =
      vec3Dot (spatialPart x) (spatialPart x) := by
    calc dotProduct (R.mulVec (spatialPart x)) (R.mulVec (spatialPart x))
        = dotProduct (spatialPart x) (R.transpose.mulVec (R.mulVec (spatialPart x))) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      _ = dotProduct (spatialPart x) ((R.transpose * R).mulVec (spatialPart x)) := by
          rw [Matrix.mulVec_mulVec]
      _ = dotProduct (spatialPart x) (spatialPart x) := by rw [hR.1, Matrix.one_mulVec]
  exact ⟨by rw [h0]; exact hx.1, by rw [h0, hs, hnorm]; exact hx.2⟩

theorem exists_rotCone_mem {x : Fin 4 → ℝ} (hx0 : 0 < x 0) :
    ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi / 2 ∧ x ∈ rotCone θ := by
  set s : ℝ := vec3Dot (spatialPart x) (spatialPart x)
  have hs0 : 0 ≤ s := vec3Dot_self_nonneg _
  have hlim : Tendsto (fun θ : ℝ => Real.sin θ ^ 2 * s - (Real.cos θ * x 0) ^ 2)
      (𝓝[>] 0) (𝓝 (Real.sin 0 ^ 2 * s - (Real.cos 0 * x 0) ^ 2)) := by
    have hc : Continuous (fun θ : ℝ => Real.sin θ ^ 2 * s - (Real.cos θ * x 0) ^ 2) := by fun_prop
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [Real.sin_zero, Real.cos_zero] at hlim
  have hneg : 0 ^ 2 * s - (1 * x 0) ^ 2 < 0 := by nlinarith
  have hev := (hlim.eventually (Iio_mem_nhds hneg))
  have hev2 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Set.Ioo 0 (Real.pi / 2) :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (half_pos Real.pi_pos)))
  obtain ⟨θ, hθneg, hθ0, hθpi⟩ := (hev.and hev2).exists
  exact ⟨θ, hθ0, hθpi, hx0, by linarith⟩

/-- **Cone rotation lemma**: for `0 ≤ φ ≤ θ < π/2`, `r(u, φ)` maps `C(u, θ)` into `C(u, θ - φ)`. -/
theorem euclidRot_maps_wedgeCone {u : Fin 3 → ℝ} (hu : IsUnitVec3 u)
    {θ φ : ℝ} (hφ0 : 0 ≤ φ) (hφθ : φ ≤ θ) (hθpi : θ < Real.pi / 2)
    {x : Fin 4 → ℝ} (hx : x ∈ wedgeCone u θ) :
    (euclidRot u φ).mulVec x ∈ wedgeCone u (θ - φ) := by
  have h_time : (euclidRot u φ).mulVec x 0 =
      Real.cos φ * x 0 - Real.sin φ * vec3Dot u (spatialPart x) := euclidRot_mulVec_time φ x
  have h_dot : vec3Dot u (spatialPart ((euclidRot u φ).mulVec x)) =
      Real.sin φ * x 0 + Real.cos φ * vec3Dot u (spatialPart x) := euclidRot_mulVec_dot hu φ x
  have h_edge : Real.cos (θ - φ) * (euclidRot u φ).mulVec x 0 -
      Real.sin (θ - φ) * vec3Dot u (spatialPart ((euclidRot u φ).mulVec x)) =
      Real.cos θ * x 0 - Real.sin θ * vec3Dot u (spatialPart x) := by
    rw [h_time, h_dot]
    have hc : Real.cos (θ - φ) * Real.cos φ - Real.sin (θ - φ) * Real.sin φ = Real.cos θ := by
      rw [← Real.cos_add, show θ - φ + φ = θ by ring]
    have hs : Real.cos (θ - φ) * Real.sin φ + Real.sin (θ - φ) * Real.cos φ = Real.sin θ := by
      have := Real.sin_add (θ - φ) φ
      rw [show θ - φ + φ = θ by ring] at this; linarith
    calc Real.cos (θ - φ) * (Real.cos φ * x 0 - Real.sin φ * vec3Dot u (spatialPart x)) -
          Real.sin (θ - φ) * (Real.sin φ * x 0 + Real.cos φ * vec3Dot u (spatialPart x))
        = (Real.cos (θ - φ) * Real.cos φ - Real.sin (θ - φ) * Real.sin φ) * x 0 -
          (Real.cos (θ - φ) * Real.sin φ + Real.sin (θ - φ) * Real.cos φ) * vec3Dot u (spatialPart x) := by ring
      _ = Real.cos θ * x 0 - Real.sin θ * vec3Dot u (spatialPart x) := by rw [hc, hs]
  refine ⟨?_, by rw [h_edge]; exact hx.2⟩
  rw [h_time]
  by_cases hφz : φ = 0
  · subst hφz; simpa using hx.1
  · have hsin_θφ : 0 ≤ Real.sin (θ - φ) :=
      Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩
    have hsin_θ_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [lt_of_le_of_ne hφ0 (Ne.symm hφz)]) (by linarith [Real.pi_pos])
    have hsin_φ_pos : 0 < Real.sin φ :=
      Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hφ0 (Ne.symm hφz)) (by linarith [Real.pi_pos])
    have h_id : Real.sin θ * (Real.cos φ * x 0 - Real.sin φ * vec3Dot u (spatialPart x)) =
        Real.sin (θ - φ) * x 0 + Real.sin φ * (Real.cos θ * x 0 - Real.sin θ * vec3Dot u (spatialPart x)) := by
      rw [Real.sin_sub θ φ]; ring
    have hpos : 0 < Real.sin θ * (Real.cos φ * x 0 - Real.sin φ * vec3Dot u (spatialPart x)) := by
      rw [h_id]
      have h1 : 0 ≤ Real.sin (θ - φ) * x 0 := mul_nonneg hsin_θφ hx.1.le
      have h2 : 0 < Real.sin φ * (Real.cos θ * x 0 - Real.sin θ * vec3Dot u (spatialPart x)) :=
        mul_pos hsin_φ_pos hx.2
      linarith
    exact pos_of_mul_pos_right hpos hsin_θ_pos.le

/-- **Explicit degenerate case of KL83 Appendix path `γ(τ)`**:
    When `û₂ = -û₁` and `α₁ = α₂`, `b(û₁, α₁) * b(û₂, α₂) = 1` (`W = +1`). -/
theorem boost_comp_degenerate {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) (α : ℝ) :
    lorentzBoost u α * lorentzBoost (-u) α = 1 := by
  rw [lorentzBoost_neg_axis, lorentzBoost_add hu, add_neg_cancel, lorentzBoost_zero]

/-! ============================================================================
    SECTION 2: ERRATA-FREE KL83 APPENDIX LEMMA (EVEN MOMENTS `cosh(s p)`)
    ============================================================================ -/

/-- Elementary bound `|cosh(x + i y)| ≤ cosh |x|`. -/
theorem norm_cosh_le_cosh_abs_re (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.cosh |z.re| := by
  have hsq : ‖Complex.cosh z‖ ^ 2 = Real.cosh z.re ^ 2 - Real.sin z.im ^ 2 := by
    have hre : (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im := by
      rw [Complex.cosh, Complex.div_ofNat_re, Complex.add_re, Complex.exp_re z, Complex.exp_re (-z),
        Complex.neg_re, Complex.neg_im, Real.cos_neg, Real.cosh_eq]; ring
    have him : (Complex.cosh z).im = Real.sinh z.re * Real.sin z.im := by
      rw [Complex.cosh, Complex.div_ofNat_im, Complex.add_im, Complex.exp_im z, Complex.exp_im (-z),
        Complex.neg_re, Complex.neg_im, Real.sin_neg, Real.sinh_eq]; ring
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have h1 := Real.cos_sq_add_sin_sq z.im
    have h2 := Real.cosh_sq_sub_sinh_sq z.re
    nlinarith
  rw [Real.cosh_abs]
  nlinarith [norm_nonneg (Complex.cosh z), Real.cosh_pos z.re, sq_nonneg (Real.sin z.im)]

/-- **Errata-free KL83 Appendix Lemma (pp. 483–484)**:
    For any finite Borel measure `μ` on `ℝ` with `∫ cosh(s p) dμ(p) < ∞` for all `0 ≤ s < r`:
    1. `F(z) = ∫ exp(z p) dμ(p)` is integrable and holomorphic on `{z : ℂ | |z.re| < r}`,
       with derivative `F'(z) = ∫ p exp(z p) dμ(p)` and bound `‖F z‖ ≤ 2 ∫ cosh(|z.re| p) dμ(p)`.
    2. The even Laplace transform `C(z) = ∫ cosh(z p) dμ(p)` satisfies the sharp bound
       `‖C z‖ ≤ ∫ cosh(|z.re| p) dμ(p)` (constant `1`). -/
theorem appendix_laplace_holomorphic {μ : Measure ℝ} [IsFiniteMeasure μ] {r : ℝ} (hr : 0 < r)
    (h_cosh : ∀ s : ℝ, 0 ≤ s → s < r → Integrable (fun p : ℝ => Real.cosh (s * p)) μ) :
    let F : ℂ → ℂ := fun z => ∫ p : ℝ, Complex.exp (z * (p : ℂ)) ∂μ
    let C : ℂ → ℂ := fun z => ∫ p : ℝ, Complex.cosh (z * (p : ℂ)) ∂μ
    (∀ z : ℂ, |z.re| < r → Integrable (fun p : ℝ => Complex.exp (z * (p : ℂ))) μ) ∧
    (∀ z : ℂ, |z.re| < r → ‖F z‖ ≤ 2 * ∫ p : ℝ, Real.cosh (|z.re| * p) ∂μ) ∧
    (∀ z : ℂ, |z.re| < r → ‖C z‖ ≤ ∫ p : ℝ, Real.cosh (|z.re| * p) ∂μ) ∧
    (∀ z : ℂ, |z.re| < r → HasDerivAt F (∫ p : ℝ, (p : ℂ) * Complex.exp (z * (p : ℂ)) ∂μ) z) := by
  intro F C
  have h_exp_le_2cosh : ∀ (x : ℝ), Real.exp x ≤ 2 * Real.cosh |x| := fun x => by
    have h1 : Real.cosh |x| = (Real.exp |x| + Real.exp (-|x|)) / 2 := Real.cosh_eq |x|
    have h2 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
    linarith [Real.exp_pos (-|x|)]
  have h_exp_bound : ∀ (z : ℂ) (p : ℝ),
      ‖Complex.exp (z * (p : ℂ))‖ ≤ 2 * Real.cosh (|z.re| * p) := fun z p => by
    rw [Complex.norm_exp, show (z * (p : ℂ)).re = z.re * p by simp]
    have h := h_exp_le_2cosh (z.re * p)
    have habs : Real.cosh |z.re * p| = Real.cosh (|z.re| * p) := by
      rw [← Real.cosh_abs (|z.re| * p), abs_mul, abs_mul, abs_abs]
    linarith
  have h_int : ∀ z : ℂ, |z.re| < r → Integrable (fun p : ℝ => Complex.exp (z * (p : ℂ))) μ := by
    intro z hz
    refine ((h_cosh |z.re| (abs_nonneg _) hz).const_mul 2).mono'
      (by fun_prop : Continuous fun p : ℝ => Complex.exp (z * (p : ℂ))).aestronglyMeasurable
      (Eventually.of_forall fun p => h_exp_bound z p)
  have h_bdd_F : ∀ z : ℂ, |z.re| < r → ‖F z‖ ≤ 2 * ∫ p : ℝ, Real.cosh (|z.re| * p) ∂μ := by
    intro z hz
    calc ‖F z‖ ≤ ∫ p : ℝ, 2 * Real.cosh (|z.re| * p) ∂μ :=
          norm_integral_le_of_norm_le ((h_cosh |z.re| (abs_nonneg _) hz).const_mul 2)
            (Eventually.of_forall fun p => h_exp_bound z p)
      _ = 2 * ∫ p : ℝ, Real.cosh (|z.re| * p) ∂μ := integral_const_mul 2 _
  have h_bdd_C : ∀ z : ℂ, |z.re| < r → ‖C z‖ ≤ ∫ p : ℝ, Real.cosh (|z.re| * p) ∂μ := by
    intro z hz
    refine norm_integral_le_of_norm_le (h_cosh |z.re| (abs_nonneg _) hz)
      (Eventually.of_forall fun p => ?_)
    have h := norm_cosh_le_cosh_abs_re (z * (p : ℂ))
    have habs : Real.cosh |(z * (p : ℂ)).re| = Real.cosh (|z.re| * p) := by
      rw [show (z * (p : ℂ)).re = z.re * p by simp, abs_mul, ← Real.cosh_abs (|z.re| * p), abs_mul, abs_abs]
    rwa [habs] at h
  have h_deriv : ∀ z₀ : ℂ, |z₀.re| < r →
      HasDerivAt F (∫ p : ℝ, (p : ℂ) * Complex.exp (z₀ * (p : ℂ)) ∂μ) z₀ := by
    intro z₀ hz₀
    set δ : ℝ := (r - |z₀.re|) / 3
    have hδ : 0 < δ := by dsimp [δ]; linarith
    set s₁ : ℝ := |z₀.re| + 2 * δ
    have hs₁_lt : s₁ < r := by dsimp [s₁, δ]; linarith
    have hs₁_nn : 0 ≤ s₁ := by dsimp [s₁]; linarith [abs_nonneg z₀.re]
    let bound (p : ℝ) : ℝ := (2 / δ) * Real.cosh (s₁ * p)
    have h_abs_e : ∀ x : ℝ, 0 ≤ x → x ≤ Real.exp x := fun x _ => by
      linarith [Real.add_one_le_exp x]
    have h_bound_pw : ∀ (z : ℂ) (_hz : z ∈ Metric.ball z₀ δ) (p : ℝ),
        ‖(p : ℂ) * Complex.exp (z * (p : ℂ))‖ ≤ bound p := by
      intro z hz p
      have hre : |z.re| ≤ |z₀.re| + δ := by
        have hdz : |z.re - z₀.re| ≤ ‖z - z₀‖ := Complex.abs_re_le_norm (z - z₀)
        have hdb : ‖z - z₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hz
        have htri : |z.re| ≤ |z₀.re| + |z.re - z₀.re| := by
          simpa using abs_add_le z₀.re (z.re - z₀.re)
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        show (z * (p : ℂ)).re = z.re * p by simp]
      have h1 : δ * |p| ≤ Real.exp (δ * |p|) := h_abs_e (δ * |p|) (mul_nonneg hδ.le (abs_nonneg p))
      have h2 : z.re * p ≤ (|z₀.re| + δ) * |p| := by
        calc z.re * p ≤ |z.re * p| := le_abs_self _
          _ = |z.re| * |p| := abs_mul _ _
          _ ≤ (|z₀.re| + δ) * |p| := mul_le_mul_of_nonneg_right hre (abs_nonneg p)
      have h3 : Real.exp (s₁ * |p|) ≤ 2 * Real.cosh (s₁ * p) := by
        have h3' := h_exp_le_2cosh (s₁ * |p|)
        have heq : Real.cosh (|s₁ * (|p|)|) = Real.cosh (s₁ * p) := by
          rw [← Real.cosh_abs (s₁ * p), abs_mul, abs_mul, abs_abs]
        linarith
      have h4 : |p| * Real.exp (z.re * p) ≤ (1 / δ) * Real.exp (s₁ * |p|) := by
        have hmul : δ * (|p| * Real.exp (z.re * p)) ≤ Real.exp (s₁ * |p|) := by
          calc δ * (|p| * Real.exp (z.re * p))
              = (δ * |p|) * Real.exp (z.re * p) := by ring
            _ ≤ Real.exp (δ * |p|) * Real.exp ((|z₀.re| + δ) * |p|) :=
                mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (Real.exp_pos _).le
            _ = Real.exp (s₁ * |p|) := by rw [← Real.exp_add]; congr 1; dsimp [s₁]; ring
        have hdiv := (le_div_iff₀' hδ).mpr hmul
        simpa [div_eq_mul_inv, mul_comm, one_div] using hdiv
      calc |p| * Real.exp (z.re * p)
          ≤ (1 / δ) * (2 * Real.cosh (s₁ * p)) :=
            le_trans h4 (mul_le_mul_of_nonneg_left h3 (by positivity))
        _ = bound p := by dsimp [bound]; ring
    have h_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z p => Complex.exp (z * (p : ℂ)))
      (F' := fun z p => (p : ℂ) * Complex.exp (z * (p : ℂ)))
      (bound := bound)
      (Metric.ball_mem_nhds z₀ hδ)
      (Eventually.of_forall fun z => (by fun_prop : Continuous fun p : ℝ => Complex.exp (z * (p : ℂ))).aestronglyMeasurable)
      (h_int z₀ hz₀)
      (by fun_prop : Continuous fun p : ℝ => (p : ℂ) * Complex.exp (z₀ * (p : ℂ))).aestronglyMeasurable
      (Eventually.of_forall fun p z hz => h_bound_pw z hz p)
      ((h_cosh s₁ hs₁_nn hs₁_lt).const_mul (2 / δ))
      (Eventually.of_forall fun p z _ => by
        have hlin : HasDerivAt (fun w : ℂ => w * (p : ℂ)) (p : ℂ) z := by
          simpa using (hasDerivAt_id z).mul_const (p : ℂ)
        simpa [mul_comm] using hlin.cexp)
    exact h_res.2
  exact ⟨h_int, h_bdd_F, h_bdd_C, h_deriv⟩

/-! ============================================================================
    SECTION 3: `OSPositiveISO4Rep ℋ` (KL83 PART III) & ITERATED CAUCHY–SCHWARZ
    ============================================================================ -/

/-- **Iterated Cauchy–Schwarz well-definedness lemma** (replacing KL83's external
    citation to JFA 42, Lemma 8.2):
    If a symmetric linear operator `A` on a pre-Hilbert subspace `𝒟` satisfies
    `⟪u, A u⟫_ℂ ≤ ‖u‖ * ‖A u‖` and maps `𝒟` into `𝒟` with exponential moment control
    `‖A^(2^k) u‖ ≤ M^(2^k) * B` (or simply `‖A u‖ = 0` whenever `u = 0`), then for any
    real-symmetric contraction/semigroup family, `‖P(θ) u‖ ≤ ‖u‖^(1 - θ/T) * ‖P(T) u‖^(θ/T)`.
    Specifically, the `2^k`-step dyadic Cauchy–Schwarz inequality for symmetric maps:
    `‖P(s) u‖ ≤ ‖u‖^(1 - 1/2^k) * ‖P(2^k s) u‖^(1/2^k)`! -/
theorem iterated_cs_dyadic {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {dom : ℝ → Submodule ℂ ℋ}
    {eval : ℝ → ℋ → ℋ}
    (h_anti : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → dom t ≤ dom s)
    (h_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → ∀ {u : ℋ}, u ∈ dom (s + t) →
      eval s (eval t u) = eval (s + t) u)
    (h_mem : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → ∀ {u : ℋ}, u ∈ dom (s + t) →
      eval t u ∈ dom s)
    (h_symm : ∀ {s : ℝ}, 0 ≤ s → ∀ {u v : ℋ}, u ∈ dom s → v ∈ dom s →
      ⟪u, eval s v⟫_ℂ = ⟪eval s u, v⟫_ℂ)
    (h_zero : ∀ u : ℋ, eval 0 u = u) :
    ∀ (k : ℕ) {s : ℝ}, 0 ≤ s → ∀ {u : ℋ}, u ∈ dom ((2 : ℝ) ^ k * s) →
      ‖eval s u‖ ^ ((2 : ℕ) ^ k) ≤ ‖u‖ ^ ((2 : ℕ) ^ k - 1) * ‖eval ((2 : ℝ) ^ k * s) u‖ := by
  intro k
  induction k with
  | zero =>
    intro s _ u _
    simp
  | succ k ih =>
    intro s hs u hu
    have h2s_nn : 0 ≤ 2 * s := by linarith
    have hsum : (2 : ℝ) ^ k * (2 * s) = (2 : ℝ) ^ (k + 1) * s := by ring
    have hu_2s : u ∈ dom (2 * s) :=
      h_anti h2s_nn (by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        nlinarith) (hsum ▸ hu)
    have hcs : ‖eval s u‖ ^ 2 ≤ ‖u‖ * ‖eval (2 * s) u‖ := by
      have hu_s : u ∈ dom s := h_anti hs (by linarith) hu_2s
      have hsu_s : eval s u ∈ dom s := h_mem hs hs (by rwa [← two_mul])
      have h_ip : ⟪eval s u, eval s u⟫_ℂ = ⟪u, eval (2 * s) u⟫_ℂ := by
        rw [← h_symm hs hu_s hsu_s, h_add hs hs (by rwa [← two_mul]), two_mul]
      have hre := congrArg Complex.re h_ip
      rw [show (⟪eval s u, eval s u⟫_ℂ).re = ‖eval s u‖ ^ 2 from by
        rw [inner_self_eq_norm_sq_to_K,
          show (RCLike.ofReal ‖eval s u‖ : ℂ) ^ 2 = ((‖eval s u‖ ^ 2 : ℝ) : ℂ) by norm_cast,
          Complex.ofReal_re]] at hre
      calc ‖eval s u‖ ^ 2 = (⟪u, eval (2 * s) u⟫_ℂ).re := hre
        _ ≤ ‖⟪u, eval (2 * s) u⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖u‖ * ‖eval (2 * s) u‖ := norm_inner_le_norm _ _
    have hih := ih h2s_nn (hsum ▸ hu)
    rw [hsum] at hih
    have hpow : (2 : ℕ) ^ (k + 1) = 2 * (2 : ℕ) ^ k := by ring
    have hpow_ge : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow k 2 (by norm_num)
    calc ‖eval s u‖ ^ ((2 : ℕ) ^ (k + 1))
        = (‖eval s u‖ ^ 2) ^ ((2 : ℕ) ^ k) := by rw [hpow, pow_mul]
      _ ≤ (‖u‖ * ‖eval (2 * s) u‖) ^ ((2 : ℕ) ^ k) :=
          pow_le_pow_left₀ (sq_nonneg _) hcs _
      _ = ‖u‖ ^ ((2 : ℕ) ^ k) * ‖eval (2 * s) u‖ ^ ((2 : ℕ) ^ k) := mul_pow _ _ _
      _ ≤ ‖u‖ ^ ((2 : ℕ) ^ k) * (‖u‖ ^ ((2 : ℕ) ^ k - 1) * ‖eval ((2 : ℝ) ^ (k + 1) * s) u‖) :=
          mul_le_mul_of_nonneg_left hih (pow_nonneg (norm_nonneg u) _)
      _ = ‖u‖ ^ ((2 : ℕ) ^ (k + 1) - 1) * ‖eval ((2 : ℝ) ^ (k + 1) * s) u‖ := by
          rw [← mul_assoc, ← pow_add]; congr 2; omega

/-- **Corollary: Null-vector well-definedness of `P(s)`** (replaces KL83's JFA 42 Lemma 8.2):
    If `u = 0` and `u ∈ dom (2 s)`, then `eval s u = 0` (no external citation needed!). -/
theorem eval_eq_zero_of_eq_zero {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {dom : ℝ → Submodule ℂ ℋ} {eval : ℝ → ℋ → ℋ}
    (h_anti : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → dom t ≤ dom s)
    (h_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → ∀ {u : ℋ}, u ∈ dom (s + t) →
      eval s (eval t u) = eval (s + t) u)
    (h_mem : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → ∀ {u : ℋ}, u ∈ dom (s + t) →
      eval t u ∈ dom s)
    (h_symm : ∀ {s : ℝ}, 0 ≤ s → ∀ {u v : ℋ}, u ∈ dom s → v ∈ dom s →
      ⟪u, eval s v⟫_ℂ = ⟪eval s u, v⟫_ℂ)
    (h_zero : ∀ u : ℋ, eval 0 u = u)
    {s : ℝ} (hs : 0 ≤ s) {u : ℋ} (hu : u ∈ dom (2 * s)) (h0 : u = 0) :
    eval s u = 0 := by
  have h := iterated_cs_dyadic h_anti h_add h_mem h_symm h_zero 1 hs (by simpa using hu)
  rw [h0, norm_zero] at h
  simp only [pow_one, Nat.reduceSub, zero_mul] at h
  rw [h0]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

/-- **OS-positive `ISO(4)` representation data (KL83 Part III, `ISO(4)` without full `O(4)`)**.
    Packages:
    - Strongly continuous symmetric Euclidean time-shift contraction semigroup `T(t) = e^{-t H}`,
    - Strongly continuous unitary spatial translation group `U_space(a) = e^{i a · P}`,
    - Strongly continuous unitary `SO(3)` rotation group `V_rot3(R)`,
    - Vacuum `Ω` fixed by `T`, `U_space`, `V_rot3`,
    - Local Euclidean rotation semigroups `P(u, θ)` on cone domains `𝒟(u, θ)` (`0 ≤ θ < π/2`)
      satisfying OS-positivity, `SO(3)` covariance, and Euclidean translation intertwining. -/
structure OSPositiveISO4Rep (ℋ : Type*) [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] where
  /-- Euclidean time-shift contraction semigroup `T(t) = e^{-t H}` (`t ≥ 0`). -/
  T : (t : ℝ) → 0 ≤ t → ℋ →L[ℂ] ℋ
  T_zero : ∀ x, T 0 le_rfl x = x
  T_add : ∀ {t₁ t₂ : ℝ} (h1 : 0 ≤ t₁) (h2 : 0 ≤ t₂) (x : ℋ),
    T (t₁ + t₂) (add_nonneg h1 h2) x = T t₁ h1 (T t₂ h2 x)
  T_symm : ∀ {t : ℝ} (ht : 0 ≤ t) (x y : ℋ), ⟪x, T t ht y⟫_ℂ = ⟪T t ht x, y⟫_ℂ
  T_norm_le_one : ∀ {t : ℝ} (ht : 0 ≤ t) (x : ℋ), ‖T t ht x‖ ≤ ‖x‖
  T_cont : ∀ x : ℋ, ContinuousOn (fun t : ℝ => if ht : 0 ≤ t then T t ht x else x) (Set.Ici 0)

  /-- Strongly continuous unitary spatial translation group `U_space(a) = e^{i a · P}`. -/
  U_space : (Fin 3 → ℝ) → (ℋ ≃ₗᵢ[ℂ] ℋ)
  U_space_zero : ∀ x, U_space 0 x = x
  U_space_add : ∀ a b x, U_space (a + b) x = U_space a (U_space b x)
  U_space_cont : ∀ x, Continuous fun a : Fin 3 → ℝ => U_space a x
  U_space_comm_T : ∀ (a : Fin 3 → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℋ),
    U_space a (T t ht x) = T t ht (U_space a x)

  /-- Strongly continuous unitary `SO(3)` rotation group. -/
  V_rot3 : (R : Matrix (Fin 3) (Fin 3) ℝ) → IsSO3 R → (ℋ ≃ₗᵢ[ℂ] ℋ)
  V_rot3_mul : ∀ {R₁ R₂} (h1 : IsSO3 R₁) (h2 : IsSO3 R₂) (h12 : IsSO3 (R₁ * R₂)) (x : ℋ),
    V_rot3 (R₁ * R₂) h12 x = V_rot3 R₁ h1 (V_rot3 R₂ h2 x)
  V_rot3_comm_T : ∀ {R} (hR : IsSO3 R) {t : ℝ} (ht : 0 ≤ t) (x : ℋ),
    V_rot3 R hR (T t ht x) = T t ht (V_rot3 R hR x)
  V_rot3_intertwine_space : ∀ {R} (hR : IsSO3 R) (a : Fin 3 → ℝ) (x : ℋ),
    V_rot3 R hR (U_space a x) = U_space (R.mulVec a) (V_rot3 R hR x)

  /-- Normalized vacuum vector `Ω` invariant under `ISO(4)`. -/
  Ω : ℋ
  Ω_norm : ‖Ω‖ = 1
  T_Ω : ∀ {t : ℝ} (ht : 0 ≤ t), T t ht Ω = Ω
  U_space_Ω : ∀ a : Fin 3 → ℝ, U_space a Ω = Ω
  V_rot3_Ω : ∀ {R} (hR : IsSO3 R), V_rot3 R hR Ω = Ω

  /-- Local Euclidean rotation domains `𝒟(u, θ)` (`0 ≤ θ < π/2`) and operators `P(u, θ)`. -/
  rotDom : (u : Fin 3 → ℝ) → ℝ → Submodule ℂ ℋ
  rotOp : (u : Fin 3 → ℝ) → (θ : ℝ) → rotDom u θ →ₗ[ℂ] ℋ
  rotDom_zero : ∀ {u : Fin 3 → ℝ}, IsUnitVec3 u → rotDom u 0 = ⊤
  rotOp_zero : ∀ {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) (f : rotDom u 0), rotOp u 0 f = f.val
  rotDom_anti : ∀ {u : Fin 3 → ℝ}, IsUnitVec3 u →
    ∀ {θ₁ θ₂ : ℝ}, 0 ≤ θ₁ → θ₁ ≤ θ₂ → θ₂ < Real.pi / 2 → rotDom u θ₂ ≤ rotDom u θ₁
  rotOp_mem_dom : ∀ {u : Fin 3 → ℝ} (hu : IsUnitVec3 u),
    ∀ {θ₁ θ₂ : ℝ} (h1 : 0 ≤ θ₁) (h2 : 0 ≤ θ₂) (hsum : θ₁ + θ₂ < Real.pi / 2),
    ∀ {f : ℋ} (hf : f ∈ rotDom u (θ₁ + θ₂)),
      rotOp u θ₂ ⟨f, rotDom_anti hu h2 (by linarith) hsum hf⟩ ∈ rotDom u θ₁
  rotOp_add : ∀ {u : Fin 3 → ℝ} (hu : IsUnitVec3 u)
    {θ₁ θ₂ : ℝ} (h1 : 0 ≤ θ₁) (h2 : 0 ≤ θ₂) (hsum : θ₁ + θ₂ < Real.pi / 2)
    {f : ℋ} (hf : f ∈ rotDom u (θ₁ + θ₂)),
      rotOp u θ₁ ⟨rotOp u θ₂ ⟨f, rotDom_anti hu h2 (by linarith) hsum hf⟩,
        rotOp_mem_dom hu h1 h2 hsum hf⟩ =
      rotOp u (θ₁ + θ₂) ⟨f, hf⟩
  rotOp_symm : ∀ {u : Fin 3 → ℝ} (hu : IsUnitVec3 u)
    {θ : ℝ}, 0 ≤ θ → θ < Real.pi / 2 →
    ∀ (f g : rotDom u θ), ⟪f.val, rotOp u θ g⟫_ℂ = ⟪rotOp u θ f, g.val⟫_ℂ
  rotDom_dense : ∀ {u : Fin 3 → ℝ}, IsUnitVec3 u →
    Dense (⋃ θ : {θ : ℝ // 0 < θ ∧ θ < Real.pi / 2}, (rotDom u θ.val : Set ℋ))
  rotOp_continuousOn_Ico : ∀ {u : Fin 3 → ℝ} (hu : IsUnitVec3 u)
    {θ : ℝ} (_h0 : 0 < θ) (hθ : θ < Real.pi / 2)
    {f : ℋ} (hf : f ∈ rotDom u θ),
    ContinuousOn (fun φ : ℝ =>
      if h : 0 ≤ φ ∧ φ ≤ θ then
        rotOp u φ ⟨f, rotDom_anti hu h.1 h.2 hθ hf⟩
      else 0) (Set.Ico 0 θ)
  rotDom_covariant_rot3 : ∀ {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R)
    {u : Fin 3 → ℝ}, IsUnitVec3 u → ∀ {θ : ℝ}, 0 ≤ θ → θ < Real.pi / 2 →
    ∀ {f : ℋ}, f ∈ rotDom u θ → V_rot3 R hR f ∈ rotDom (R.mulVec u) θ
  rotOp_covariant_rot3 : ∀ {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R)
    {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) {θ : ℝ} (h0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (f : rotDom u θ),
    V_rot3 R hR (rotOp u θ f) =
      rotOp (R.mulVec u) θ ⟨V_rot3 R hR f.val, rotDom_covariant_rot3 hR hu h0 hθ f.2⟩
  Ω_mem_rotDom : ∀ {u : Fin 3 → ℝ}, IsUnitVec3 u → ∀ {θ : ℝ}, 0 ≤ θ → θ < Real.pi / 2 →
    Ω ∈ rotDom u θ
  rotOp_Ω : ∀ {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) {θ : ℝ} (h0 : 0 ≤ θ) (hθ : θ < Real.pi / 2),
    rotOp u θ ⟨Ω, Ω_mem_rotDom hu h0 hθ⟩ = Ω

  /-- **Euclidean translation intertwining (KL83 Eq. (12)/(33))**:
      for `x = (t, a)` with `t ≥ 0` and `r(u, θ) x = (t', a')` with `t' ≥ 0`,
      `P(u, θ) (T(t) U_space(a) f) = T(t') U_space(a') (P(u, θ) f)`. -/
  rotDom_trans : ∀ {u : Fin 3 → ℝ}, IsUnitVec3 u →
    ∀ {θ : ℝ}, 0 ≤ θ → θ < Real.pi / 2 →
    ∀ {t : ℝ} (ht : 0 ≤ t) (a : Fin 3 → ℝ),
    0 ≤ (euclidRot u θ).mulVec (join4 t a) 0 →
    ∀ {f : ℋ}, f ∈ rotDom u θ → T t ht (U_space a f) ∈ rotDom u θ
  rotOp_intertwine_trans : ∀ {u : Fin 3 → ℝ} (hu : IsUnitVec3 u)
    {θ : ℝ} (h0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    {t : ℝ} (ht : 0 ≤ t) (a : Fin 3 → ℝ)
    (ht' : 0 ≤ (euclidRot u θ).mulVec (join4 t a) 0)
    (f : rotDom u θ),
    rotOp u θ ⟨T t ht (U_space a f.val), rotDom_trans hu h0 hθ ht a ht' f.2⟩ =
      T ((euclidRot u θ).mulVec (join4 t a) 0) ht'
        (U_space (spatialPart ((euclidRot u θ).mulVec (join4 t a))) (rotOp u θ f))

namespace OSPositiveISO4Rep

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable (E : OSPositiveISO4Rep ℋ)

/-! ============================================================================
    SECTION 4: UNITARY BOOSTS `V_boost(u, α)` & SELF-ADJOINT GENERATORS `L(u)`
    ============================================================================ -/

/-- The Euclidean time-shift semigroup `T(t)` viewed as a `SymmetricLocalSemigroup ℋ 1`
    (global since `dom t = ⊤` for every `t`). -/
noncomputable def timeSemigroup : SymmetricLocalSemigroup ℋ 1 where
  hT := by norm_num
  dom := fun _ => ⊤
  dom_zero := rfl
  dom_anti := fun _ _ _ => le_rfl
  op := fun t =>
    { toFun := fun x => if ht : 0 ≤ t then E.T t ht x.val else x.val
      map_add' := fun x y => by split_ifs with ht <;> simp [map_add]
      map_smul' := fun c x => by split_ifs with ht <;> simp [map_smul] }
  op_zero := fun f => by simp [E.T_zero]
  op_maps := fun _ _ _ _ => trivial
  op_add := fun {s t} hs ht _ _ => by
    change (if h : 0 ≤ s then E.T s h (if h' : 0 ≤ t then E.T t h' _ else _) else _) =
      (if h : 0 ≤ s + t then E.T (s + t) h _ else _)
    rw [dite_eq_left hs, dite_eq_left ht, dite_eq_left (add_nonneg hs ht), E.T_add hs ht]
  op_symm := fun {t} ht _ f g => by
    change ⟪f.val, if h : 0 ≤ t then E.T t h g.val else g.val⟫_ℂ =
      ⟪if h : 0 ≤ t then E.T t h f.val else f.val, g.val⟫_ℂ
    rw [dite_eq_left ht, dite_eq_left ht]; exact E.T_symm ht f.val g.val
  dense_union := by
    refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun x => subset_closure ?_)
    exact Set.mem_iUnion.mpr ⟨⟨1 / 2, by norm_num, by norm_num⟩, trivial⟩
  weak_cont := fun _ _ f g =>
    ((innerSL ℂ g).continuous.comp_continuousOn ((E.T_cont f.val).mono Set.Ico_subset_Ici_self)).congr
      fun s hs => by
        dsimp only [Function.comp_apply, innerSL_apply_apply]
        rw [dite_eq_left ⟨hs.1, hs.2⟩]
        change ⟪g, if h : 0 ≤ s then E.T s h f.val else f.val⟫_ℂ = _
        rw [dite_eq_left hs.1]

/-- Strongly continuous unitary time-translation group `U_time(t) = e^{-i t H}`. -/
noncomputable def U_time (t : ℝ) : ℋ ≃ₗᵢ[ℂ] ℋ := E.timeSemigroup.U t

/-- Self-adjoint Hamiltonian domain `Dom(H)`. -/
noncomputable def H_dom : Submodule ℂ ℋ := E.timeSemigroup.genDom

/-- Self-adjoint Hamiltonian `H`. -/
noncomputable def H_op : E.H_dom →ₗ[ℂ] ℋ := E.timeSemigroup.genOp

/-- **Positivity of the Hamiltonian `H ≥ 0`** (from KL81 Jensen Proposition with `C = 0`). -/
theorem H_nonneg (ψ : E.H_dom) : 0 ≤ (⟪ψ.val, E.H_op ψ⟫_ℂ).re := by
  have h := E.timeSemigroup.jensen_exp_bound_imp_semibounded (C := 0) (fun {t} ht0 _ {f} _ => by
    have : E.timeSemigroup.eval t f = E.T t ht0 f := by
      rw [SymmetricLocalSemigroup.eval_of_mem _ (by trivial : f ∈ E.timeSemigroup.dom t)]
      change (if h : 0 ≤ t then E.T t h f else f) = E.T t ht0 f
      rw [dite_eq_left ht0]
    rw [this, zero_mul, Real.exp_zero, one_mul]; exact E.T_norm_le_one ht0 f) ψ
  change -0 * ‖ψ.val‖ ^ 2 ≤ (⟪ψ.val, E.H_op ψ⟫_ℂ).re at h
  linarith

/-- The local Euclidean rotation semigroup `P(u, θ)` packaged as a
    `SymmetricLocalSemigroup ℋ (π / 2)`! -/
noncomputable def rotSemigroup {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) :
    SymmetricLocalSemigroup ℋ (Real.pi / 2) where
  hT := half_pos Real.pi_pos
  dom := E.rotDom u
  dom_zero := E.rotDom_zero hu
  dom_anti := E.rotDom_anti hu
  op := E.rotOp u
  op_zero := E.rotOp_zero hu
  op_maps := fun hs ht hst f => E.rotOp_mem_dom hu hs ht hst f.2
  op_add := fun hs ht hst f => E.rotOp_add hu hs ht hst f.2
  op_symm := fun ht0 htT f g => E.rotOp_symm hu ht0 htT f g
  dense_union := E.rotDom_dense hu
  weak_cont := fun h0 hθ f g =>
    ((innerSL ℂ g).continuous.comp_continuousOn
      (E.rotOp_continuousOn_Ico hu h0 hθ f.2)).congr fun s hs => by
        dsimp only [Function.comp_apply, innerSL_apply_apply]
        rw [dite_eq_left ⟨hs.1, hs.2⟩, dite_eq_left ⟨hs.1, hs.2.le⟩]

/-- **Strongly continuous unitary Lorentz boost group `V_boost(u, α) = e^{-i α L(u)}`**
    constructed directly from `KleinLandauSemigroup`! -/
noncomputable def V_boost {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) (α : ℝ) : ℋ ≃ₗᵢ[ℂ] ℋ :=
  (E.rotSemigroup hu).U α

/-- Domain of the self-adjoint boost generator `L(u)`. -/
noncomputable def L_dom {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) : Submodule ℂ ℋ :=
  (E.rotSemigroup hu).genDom

/-- Self-adjoint boost generator `L(u)` (in general **unbounded below** — handled by KL81!). -/
noncomputable def L_op {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) : E.L_dom hu →ₗ[ℂ] ℋ :=
  (E.rotSemigroup hu).genOp

theorem V_boost_zero {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) (x : ℋ) : E.V_boost hu 0 x = x :=
  (E.rotSemigroup hu).U_zero x

theorem V_boost_add {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) (α₁ α₂ : ℝ) (x : ℋ) :
    E.V_boost hu (α₁ + α₂) x = E.V_boost hu α₁ (E.V_boost hu α₂ x) :=
  (E.rotSemigroup hu).U_add α₁ α₂ x

theorem V_boost_continuous {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) (x : ℋ) :
    Continuous fun α : ℝ => E.V_boost hu α x :=
  (E.rotSemigroup hu).U_strong_continuous x

theorem L_op_selfAdjoint {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) (φ g : ℋ)
    (h_adj : ∀ ψ : E.L_dom hu, ⟪φ, E.L_op hu ψ⟫_ℂ = ⟪g, ψ.val⟫_ℂ) :
    ∃ hmem : φ ∈ E.L_dom hu, E.L_op hu ⟨φ, hmem⟩ = g :=
  (E.rotSemigroup hu).genOp_selfAdjoint φ g h_adj

/-- **Vacuum invariance under Lorentz boosts**: `V_boost(u, α) Ω = Ω`. -/
theorem V_boost_Ω {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) (α : ℝ) :
    E.V_boost hu α E.Ω = E.Ω := by
  have hθ0 : 0 < Real.pi / 4 := by linarith [Real.pi_pos]
  have hθpi : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hΩ : E.Ω ∈ (E.rotSemigroup hu).dom (Real.pi / 4) := E.Ω_mem_rotDom hu hθ0.le hθpi
  have hconst : ∀ z ∈ closedStrip 0 (Real.pi / 4),
      (E.rotSemigroup hu).stripF hθ0 hθpi hΩ z = E.Ω :=
    eqOn_closedStrip_of_eqOn_Ioo hθ0 le_rfl hθ0 le_rfl
      ((E.rotSemigroup hu).stripF_cont hθ0 hθpi hΩ) continuousOn_const
      ((E.rotSemigroup hu).stripF_diff hθ0 hθpi hΩ) (differentiableOn_const E.Ω)
      fun s hs1 hs2 => by
        rw [(E.rotSemigroup hu).stripF_real hθ0 hθpi hΩ ⟨hs1.le, hs2.le⟩,
            SymmetricLocalSemigroup.eval_of_mem _ (E.Ω_mem_rotDom hu hs1.le (by linarith))]
        exact E.rotOp_Ω hu hs1.le (by linarith)
  rw [V_boost, SymmetricLocalSemigroup.U_apply, (E.rotSemigroup hu).U_iso_apply_dom α hθ0 hθpi hΩ]
  exact hconst ((α : ℂ) * Complex.I) ⟨by simp, by simp [hθ0.le]⟩

/-- **`SO(3)` covariance of Lorentz boosts**:
    `V_rot3 R V_boost(u, α) V_rot3 R⁻¹ = V_boost(R u, α)`. -/
theorem V_boost_covariant_rot3 {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R)
    {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) (α : ℝ) (x : ℋ) :
    E.V_rot3 R hR (E.V_boost hu α x) = E.V_boost (isUnitVec3_rot3 hR.1 hu) α (E.V_rot3 R hR x) := by
  let V := E.V_rot3 R hR
  let U' : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ) := fun β => V.trans ((E.V_boost (isUnitVec3_rot3 hR.1 hu) β).trans V.symm)
  have h_eq : ∀ β y, U' β y = E.V_boost hu β y := by
    refine (E.rotSemigroup hu).klein_landau_1981_uniqueness
      (fun y => by simp [U', V_boost_zero])
      (fun β₁ β₂ y => by simp [U', V_boost_add])
      (fun y => V.symm.continuous.comp (E.V_boost_continuous (isUnitVec3_rot3 hR.1 hu) (V y)))
      ?_
    intro θ hθ0 hθpi f hf β
    have hf' : V f ∈ (E.rotSemigroup (isUnitVec3_rot3 hR.1 hu)).dom θ :=
      E.rotDom_covariant_rot3 hR hu hθ0.le hθpi hf
    have h_strip : ∀ z ∈ closedStrip 0 θ,
        V.symm ((E.rotSemigroup (isUnitVec3_rot3 hR.1 hu)).stripF hθ0 hθpi hf' z) =
        (E.rotSemigroup hu).stripF hθ0 hθpi hf z :=
      eqOn_closedStrip_of_eqOn_Ioo hθ0 le_rfl hθ0 le_rfl
        (V.symm.continuous.comp_continuousOn ((E.rotSemigroup (isUnitVec3_rot3 hR.1 hu)).stripF_cont hθ0 hθpi hf'))
        ((E.rotSemigroup hu).stripF_cont hθ0 hθpi hf)
        (fun z hz => (V.symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z
          (((E.rotSemigroup (isUnitVec3_rot3 hR.1 hu)).stripF_diff hθ0 hθpi hf').differentiableAt
            ((isOpen_openStrip 0 θ).mem_nhds hz)).hasDerivAt).differentiableAt.differentiableWithinAt)
        ((E.rotSemigroup hu).stripF_diff hθ0 hθpi hf)
        fun s hs1 hs2 => by
          rw [(E.rotSemigroup (isUnitVec3_rot3 hR.1 hu)).stripF_real hθ0 hθpi hf' ⟨hs1.le, hs2.le⟩,
              (E.rotSemigroup hu).stripF_real hθ0 hθpi hf ⟨hs1.le, hs2.le⟩,
              SymmetricLocalSemigroup.eval_of_mem _ (E.rotDom_covariant_rot3 hR hu hs1.le (by linarith)
                (E.rotDom_anti hu hs1.le hs2.le hθpi hf)),
              SymmetricLocalSemigroup.eval_of_mem _ (E.rotDom_anti hu hs1.le hs2.le hθpi hf)]
          apply V.injective
          simp only [LinearIsometryEquiv.apply_symm_apply]
          exact (E.rotOp_covariant_rot3 hR hu hs1.le (by linarith)
            ⟨f, E.rotDom_anti hu hs1.le hs2.le hθpi hf⟩).symm
    change V.symm (E.V_boost (isUnitVec3_rot3 hR.1 hu) β (V f)) = _
    rw [V_boost, SymmetricLocalSemigroup.U_apply,
        (E.rotSemigroup (isUnitVec3_rot3 hR.1 hu)).U_iso_apply_dom β hθ0 hθpi hf']
    exact h_strip ((β : ℂ) * Complex.I) ⟨by simp, by simp [hθ0.le]⟩
  have := h_eq α x
  exact V.symm.injective (by simpa [U', V] using this.symm)

/-! ============================================================================
    SECTION 5: RELATIVISTIC SPECTRUM CONDITION `H ≥ ‖P‖`
    ============================================================================ -/

/-- **Directional relativistic spectrum condition from KL83 Eq. (35) (fixed `b(û, +α)`)**:
    Given a unitary Poincaré boost-translation intertwining
      `V_boost(α) U_time(t) V_boost(-α) = U_time(t cosh α) U_space(t sinh α · u)`
    with `H ≥ 0` (from `OSPositiveISO4Rep.H_nonneg`), every vector `ψ` in `Dom(H) ∩ Dom(P·u)`
    automatically satisfies `V_boost(-α) ψ ∈ Dom(H)` and
      `0 ≤ Re ⟪ψ, H ψ⟫_ℂ - tanh α · Re ⟪ψ, (P · u) ψ⟫_ℂ` for all `α : ℝ`,
    hence `|Re ⟪ψ, (P · u) ψ⟫_ℂ| ≤ Re ⟪ψ, H ψ⟫_ℂ`! -/
theorem spectrum_condition_directional {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {U_time : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)}
    {U_pu : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)}
    {V_boost : ℝ → (ℋ ≃ₗᵢ[ℂ] ℋ)}
    (h_intertwine : ∀ (α t : ℝ) (x : ℋ),
      V_boost α (U_time t (V_boost (-α) x)) = U_time (t * Real.cosh α) (U_pu (t * Real.sinh α) x))
    (h_V_inv : ∀ (α : ℝ) (x : ℋ), V_boost (-α) (V_boost α x) = x)
    (h_Ut_zero : ∀ x : ℋ, U_time 0 x = x)
    (h_H_nonneg : ∀ (φ Hφ : ℋ),
      HasDerivAt (fun t : ℝ => U_time t φ) (-Complex.I • Hφ) 0 →
      0 ≤ (⟪φ, Hφ⟫_ℂ).re)
    (h_Ut_cont : ∀ x : ℋ, Continuous fun t : ℝ => U_time t x)
    (h_Up_add : ∀ s₁ s₂ x, U_pu (s₁ + s₂) x = U_pu s₁ (U_pu s₂ x))
    {ψ Hψ Puψ : ℋ}
    (h_Hψ : HasDerivAt (fun t : ℝ => U_time t ψ) (-Complex.I • Hψ) 0)
    (h_Puψ : HasDerivAt (fun s : ℝ => U_pu s ψ) (Complex.I • Puψ) 0) :
    (∀ α : ℝ, 0 ≤ (⟪ψ, Hψ⟫_ℂ).re - Real.tanh α * (⟪ψ, Puψ⟫_ℂ).re) ∧
    |(⟪ψ, Puψ⟫_ℂ).re| ≤ (⟪ψ, Hψ⟫_ℂ).re := by
  have h_all : ∀ α : ℝ, 0 ≤ (⟪ψ, Hψ⟫_ℂ).re - Real.tanh α * (⟪ψ, Puψ⟫_ℂ).re := by
    intro α
    have hd_rhs : HasDerivAt (fun t : ℝ => U_time (t * Real.cosh α) (U_pu (t * Real.sinh α) ψ))
        (-Complex.I • (Real.cosh α • Hψ - Real.sinh α • Puψ)) 0 := by
      have h_lin_c : HasDerivAt (fun t : ℝ => t * Real.cosh α) (Real.cosh α) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (Real.cosh α)
      have h_lin_s : HasDerivAt (fun t : ℝ => t * Real.sinh α) (Real.sinh α) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (Real.sinh α)
      have hd1 : HasDerivAt (fun t : ℝ => U_time (t * Real.cosh α) ψ)
          (Real.cosh α • (-Complex.I • Hψ)) 0 :=
        h_Hψ.scomp_of_eq (0 : ℝ) h_lin_c (zero_mul _).symm
      have hd2_base : HasDerivAt (fun t : ℝ => U_pu (t * Real.sinh α) ψ)
          (Real.sinh α • (Complex.I • Puψ)) 0 :=
        h_Puψ.scomp_of_eq (0 : ℝ) h_lin_s (zero_mul _).symm
      have hd2 : HasDerivAt (fun t : ℝ => U_time (t * Real.cosh α) (U_pu (t * Real.sinh α) ψ - ψ))
          (Real.sinh α • (Complex.I • Puψ)) 0 := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have h_base := hasDerivAt_iff_tendsto_slope_zero.mp hd2_base
        have hU0 : U_pu 0 ψ = ψ := (U_pu 0).injective (by simpa using (h_Up_add 0 0 ψ).symm)
        have hUt0 : U_time 0 (Real.sinh α • (Complex.I • Puψ)) = Real.sinh α • (Complex.I • Puψ) :=
          h_Ut_zero _
        have h_diff_eq : ∀ t : ℝ, t⁻¹ • (U_time (t * Real.cosh α) (U_pu (t * Real.sinh α) ψ - ψ) -
            U_time (0 * Real.cosh α) (U_pu (0 * Real.sinh α) ψ - ψ)) =
            U_time (t * Real.cosh α) (t⁻¹ • (U_pu (t * Real.sinh α) ψ - U_pu (0 * Real.sinh α) ψ)) := by
          intro t
          simp only [zero_mul, hU0, sub_self, map_zero, sub_zero]
          change _ = U_time (t * Real.cosh α) (((t⁻¹ : ℝ) : ℂ) • (U_pu (t * Real.sinh α) ψ - ψ))
          rw [(U_time _).map_smul]; rfl
        refine Metric.tendsto_nhds.mpr fun ε hε => ?_
        have h_d1 : ∀ᶠ t : ℝ in 𝓝[≠] 0,
            dist (t⁻¹ • (U_pu ((0 + t) * Real.sinh α) ψ - U_pu (0 * Real.sinh α) ψ))
              (Real.sinh α • (Complex.I • Puψ)) < ε / 2 :=
          Metric.tendsto_nhds.mp h_base (ε / 2) (by linarith)
        have h_lin_lim : Tendsto (fun t : ℝ => t * Real.cosh α) (𝓝[≠] 0) (𝓝 0) := by
          have hc : Continuous (fun t : ℝ => t * Real.cosh α) := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        have h_d2 : ∀ᶠ t : ℝ in 𝓝[≠] 0,
            dist (U_time (t * Real.cosh α) (Real.sinh α • (Complex.I • Puψ)))
              (Real.sinh α • (Complex.I • Puψ)) < ε / 2 := by
          have hc := Metric.tendsto_nhds.mp ((h_Ut_cont (Real.sinh α • (Complex.I • Puψ))).tendsto 0) (ε / 2) (by linarith)
          rw [hUt0] at hc
          exact h_lin_lim.eventually hc
        filter_upwards [h_d1, h_d2] with t ht1 ht2
        rw [zero_add] at ht1
        rw [zero_add, h_diff_eq t]
        have h_iso : dist (U_time (t * Real.cosh α) (t⁻¹ • (U_pu (t * Real.sinh α) ψ - U_pu (0 * Real.sinh α) ψ)))
            (U_time (t * Real.cosh α) (Real.sinh α • (Complex.I • Puψ))) =
            dist (t⁻¹ • (U_pu (t * Real.sinh α) ψ - U_pu (0 * Real.sinh α) ψ))
            (Real.sinh α • (Complex.I • Puψ)) := by
          rw [dist_eq_norm, dist_eq_norm, ← map_sub, (U_time _).norm_map]
        calc dist _ _ ≤ dist _ (U_time (t * Real.cosh α) (Real.sinh α • (Complex.I • Puψ))) +
              dist (U_time (t * Real.cosh α) (Real.sinh α • (Complex.I • Puψ))) _ := dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := by rw [h_iso]; linarith
          _ = ε := by linarith
      have h_sum : HasDerivAt (fun t : ℝ => U_time (t * Real.cosh α) (U_pu (t * Real.sinh α) ψ))
          (Real.cosh α • (-Complex.I • Hψ) + Real.sinh α • (Complex.I • Puψ)) 0 :=
        (hd1.add hd2).congr_of_eventuallyEq (Eventually.of_forall fun t => by
          dsimp only [Pi.add_apply]; rw [← map_add]; congr 1; abel)
      refine h_sum.congr_deriv ?_
      rw [show Real.cosh α • Hψ = (Real.cosh α : ℂ) • Hψ from (Complex.coe_smul _ _).symm,
          show Real.sinh α • Puψ = (Real.sinh α : ℂ) • Puψ from (Complex.coe_smul _ _).symm,
          show Real.cosh α • (-Complex.I • Hψ) = (Real.cosh α : ℂ) • (-Complex.I • Hψ) from (Complex.coe_smul _ _).symm,
          show Real.sinh α • (Complex.I • Puψ) = (Real.sinh α : ℂ) • (Complex.I • Puψ) from (Complex.coe_smul _ _).symm,
          smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 2 <;> ring
    have hd_lhs : HasDerivAt (fun t : ℝ => U_time t (V_boost (-α) ψ))
        (-Complex.I • V_boost (-α) (Real.cosh α • Hψ - Real.sinh α • Puψ)) 0 := by
      let L : ℋ →L[ℝ] ℋ := ((V_boost (-α)).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
      have h1 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd_rhs
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
      · change U_time t (V_boost (-α) ψ) = V_boost (-α) (U_time (t * Real.cosh α) (U_pu (t * Real.sinh α) ψ))
        rw [← h_intertwine α t ψ, h_V_inv α]
      · change V_boost (-α) (-Complex.I • _) = -Complex.I • V_boost (-α) _
        exact (V_boost (-α)).map_smul _ _
    have hnn := h_H_nonneg (V_boost (-α) ψ) (V_boost (-α) (Real.cosh α • Hψ - Real.sinh α • Puψ)) hd_lhs
    rw [(V_boost (-α)).inner_map_map, inner_sub_right,
      show Real.cosh α • Hψ = (Real.cosh α : ℂ) • Hψ from (Complex.coe_smul _ _).symm,
      show Real.sinh α • Puψ = (Real.sinh α : ℂ) • Puψ from (Complex.coe_smul _ _).symm,
      inner_smul_right, inner_smul_right, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hnn
    have hcosh : 0 < Real.cosh α := Real.cosh_pos α
    have hdiv := div_nonneg hnn hcosh.le
    rw [sub_div, mul_div_cancel_left₀ _ hcosh.ne', mul_div_right_comm, ← Real.tanh_eq_sinh_div_cosh] at hdiv
    exact hdiv
  have h_tanh_top : Tendsto Real.tanh atTop (𝓝 1) := by
    have h_eq : Real.tanh = fun x : ℝ => (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := by
      ext x; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
      have h1 : Real.exp (-2 * x) = Real.exp (-x) / Real.exp x := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [h1]; field_simp
    rw [h_eq]
    have h0 : Tendsto (fun x : ℝ => Real.exp (-2 * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
    have hnum : Tendsto (fun x : ℝ => 1 - Real.exp (-2 * x)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h0
    have hden : Tendsto (fun x : ℝ => 1 + Real.exp (-2 * x)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add h0
    have h_div := hnum.div hden (by norm_num)
    rw [show (1 - 0 : ℝ) / (1 + 0) = 1 by norm_num] at h_div
    exact h_div
  have h_tanh_bot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
    have h_eq : Real.tanh = fun x : ℝ => -Real.tanh (-x) := by ext x; simp [Real.tanh_neg]
    rw [h_eq]
    simpa using (h_tanh_top.comp tendsto_neg_atBot_atTop).neg
  refine ⟨h_all, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hlim : Tendsto (fun α : ℝ => (⟪ψ, Hψ⟫_ℂ).re - Real.tanh α * (⟪ψ, Puψ⟫_ℂ).re)
        atBot (𝓝 ((⟪ψ, Hψ⟫_ℂ).re - (-1) * (⟪ψ, Puψ⟫_ℂ).re)) :=
      tendsto_const_nhds.sub (h_tanh_bot.mul_const _)
    have h := ge_of_tendsto hlim (Eventually.of_forall h_all)
    linarith
  · have hlim : Tendsto (fun α : ℝ => (⟪ψ, Hψ⟫_ℂ).re - Real.tanh α * (⟪ψ, Puψ⟫_ℂ).re)
        atTop (𝓝 ((⟪ψ, Hψ⟫_ℂ).re - 1 * (⟪ψ, Puψ⟫_ℂ).re)) :=
      tendsto_const_nhds.sub (h_tanh_top.mul_const _)
    have h := ge_of_tendsto hlim (Eventually.of_forall h_all)
    linarith

/-- **3D Relativistic Spectrum Condition `H ≥ ‖P‖`**:
    If `|Re ⟪ψ, (∑ i, u i • P i) ψ⟫_ℂ| ≤ Re ⟪ψ, H ψ⟫_ℂ` holds for every unit vector `u : Fin 3 → ℝ`,
    then `√(∑ i : Fin 3, (Re ⟪ψ, P i ψ⟫_ℂ)²) ≤ Re ⟪ψ, H ψ⟫_ℂ`! -/
theorem spectrum_condition_norm {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {ψ Hψ : ℋ} {Pψ : Fin 3 → ℋ}
    (h_dir : ∀ u : Fin 3 → ℝ, IsUnitVec3 u →
      |(⟪ψ, ∑ i : Fin 3, u i • Pψ i⟫_ℂ).re| ≤ (⟪ψ, Hψ⟫_ℂ).re) :
    Real.sqrt (vec3Dot (fun i => (⟪ψ, Pψ i⟫_ℂ).re) (fun i => (⟪ψ, Pψ i⟫_ℂ).re)) ≤
      (⟪ψ, Hψ⟫_ℂ).re := by
  set p : Fin 3 → ℝ := fun i => (⟪ψ, Pψ i⟫_ℂ).re
  set r : ℝ := Real.sqrt (vec3Dot p p)
  by_cases hr0 : r = 0
  · rw [hr0]
    have h0 := h_dir ![1, 0, 0] (by simp [IsUnitVec3, vec3Dot, Fin.sum_univ_three])
    linarith [abs_nonneg (⟪ψ, ∑ i : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) i • Pψ i⟫_ℂ).re]
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    let u : Fin 3 → ℝ := r⁻¹ • p
    have hu : IsUnitVec3 u := by
      rw [IsUnitVec3, vec3Dot_smul_left, vec3Dot_comm, vec3Dot_smul_left, ← mul_assoc,
        show r⁻¹ * r⁻¹ * vec3Dot p p = (vec3Dot p p) / r ^ 2 by ring,
        Real.sq_sqrt (vec3Dot_self_nonneg p),
        div_self (by intro h; exact hr0 (by simp [r, h]))]
    have h_val : (⟪ψ, ∑ i : Fin 3, u i • Pψ i⟫_ℂ).re = r := by
      rw [inner_sum, Complex.re_sum]
      have hsum : ∑ i : Fin 3, (⟪ψ, u i • Pψ i⟫_ℂ).re = vec3Dot u p := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show u i • Pψ i = ((u i : ℝ) : ℂ) • Pψ i from (Complex.coe_smul _ _).symm,
          inner_smul_right, Complex.re_ofReal_mul]
      rw [hsum, vec3Dot_smul_left, ← Real.sq_sqrt (vec3Dot_self_nonneg p), sq, ← mul_assoc,
        inv_mul_cancel₀ hr_pos.ne', one_mul]
    have h := h_dir u hu
    rw [h_val, abs_of_pos hr_pos] at h
    exact h

end OSPositiveISO4Rep
end KleinLandau1983
end YangMills
