import Track3SpatialSeparable
import KleinLandau1983

/-!
# Track 3 Part C: Unitary `SO(3)` Rotations, Angular Momentum Generators,
# Non-Coincident Positive-Time States, and Full `OSPositiveISO4Rep` Instantiation

For any `os : OsterwalderSchraderYangMills G Curv`, this module constructs (zero `sorry`,
zero `opaque`, zero custom axioms, strictly `[propext, Classical.choice, Quot.sound]`):

1. **`SO(3)` geometry & finite continuous representation of `Curv.transform`**:
   - `embedSO3_mem_SO4`, `embedSO3_comm_timeReflect`, `conj_transform_embedSO3`
     (using `Curv.conj_transform_euclid`).
   - `timeReflectMatrix_mul_euclidRot_mul_timeReflectMatrix`: `θ * r(u, φ) * θ = r(u, -φ)`.
   - `exists_poly_transform_rep`: every `P : Curv.Poly` transforms under `SO(4)` as a finite
     sum `∑ j, c j R • Q j` with continuous coefficients `c j` and fixed basis elements `Q j`.

2. **Global strongly continuous unitary `SO(3)` representation `gnsLocalRot3 os R hR`**:
   - Constructed as a `LinearIsometryEquiv` on `GNSLocalHilbert os` from
     `os.os1_euclidean_invariance` and `conj_transform_embedSO3`.
   - Group laws (`one`, `mul`, `transpose`), fixes `Ω`, commutes with `gnsLocalSemigroup os`,
     intertwines `gnsLocalSpatialTrans os`, and is strongly continuous in `R`.

3. **Symmetric angular momentum generators `J₁, J₂, J₃`**:
   - Explicit `rotAxis (k : Fin 3) (θ : ℝ) ∈ SO(3)`.
   - Defined on exact derivative domains via
     `HasDerivAt (fun θ => gnsLocalRot3 os (rotAxis k θ) _ ψ) (-I • J_k ψ) 0`.
   - Proved linear, symmetric, and annihilating `Ω`.

4. **Non-coincident positive-time embedding `gnsLocalNonCoincState`**:
   - Handles the destruction of `StrictlyTimeOrderedPos` by Euclidean wedge rotations `C(u, θ)`.
   - Uses the exact Hermitian-symmetrized OS form `sesqOSHermPair` (requiring zero extra
     Hermiticity axioms beyond `OsterwalderSchraderYangMills`).
   - Approximates any `NonCoincidentPosTime` configuration by finite-avoidance perturbed
     time-ordered configurations via `Tuple.sort`, `os.os3_permutation_symmetry`, and
     `os.schwinger_continuousOn`.
   - Proves exact Gram inner product, permutation invariance, `ℂ`-multilinearity, continuity on
     `NonCoincidentPosTime`, and intertwining with `T(t)`, `U(a)`, and `V_rot3(R)`.

5. **Concrete `OSPositiveISO4Rep (GNSLocalHilbert os)` & Lorentz Boost Reconstruction**:
   - Constructs local Euclidean rotation semigroups `P(u, θ)` on `wedgeCone u θ` states,
     proving angle-sum symmetry, semigroup law, closed-interval continuity on `[0, θ]`,
     well-definedness (dyadic induction on `[0, θ)` + endpoint limit at `θ`),
     `SO(3)` covariance, vacuum invariance, and Euclidean translation intertwining.
   - Assembles `gnsOSPositiveISO4Rep os : OSPositiveISO4Rep (GNSLocalHilbert os)`.
   - Exports unitary Lorentz boosts `gnsLocal_V_boost`, self-adjoint boost generators
     `gnsLocal_L_op_selfAdjoint`, vacuum invariance, `SO(3)` covariance, Hamiltonian
     positivity `gnsLocal_H_nonneg`, and the relativistic spectrum condition `H ≥ ‖P‖`.
-/

set_option autoImplicit false

namespace YangMills.Track3Rotations

open YangMills YangMills.ConstructiveGNS YangMills.OsterwalderSchrader
open YangMills.Track3 YangMills.Track3Spatial YangMills.KleinLandau1983
open Filter Topology
open scoped InnerProductSpace Matrix Classical

/-! ============================================================================
    INTERNAL HELPERS
    ============================================================================ -/

private theorem cont_finset_sum {α β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    {ι : Type*} (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem cont_finset_prod {α β : Type*} [TopologicalSpace α]
    [CommMonoid β] [TopologicalSpace β] [ContinuousMul β]
    {ι : Type*} (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_timeReflect : Continuous (timeReflect : EuclideanSpace4 → EuclideanSpace4) := by
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun μ => ?_)
  fin_cases μ
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.neg
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous

private theorem continuous_safeReflectConcatMixed {n m : ℕ} :
    Continuous (fun p : (Fin n → EuclideanSpace4) × (Fin m → EuclideanSpace4) =>
      safeReflectConcatMixed p.1 p.2) := by
  refine continuous_pi fun k => ?_
  unfold safeReflectConcatMixed; split_ifs with hk
  · exact continuous_timeReflect.comp ((continuous_apply _).comp continuous_fst)
  · exact (continuous_apply _).comp continuous_snd

private theorem isOpen_safeReflectConcat_noncoinc {n m : ℕ} :
    IsOpen {p : (Fin n → EuclideanSpace4) × (Fin m → EuclideanSpace4) |
      ∀ i j : Fin (n + m), i ≠ j →
        safeReflectConcatMixed p.1 p.2 i ≠ safeReflectConcatMixed p.1 p.2 j} := by
  have h_eq : {p : (Fin n → EuclideanSpace4) × (Fin m → EuclideanSpace4) |
      ∀ i j : Fin (n + m), i ≠ j →
        safeReflectConcatMixed p.1 p.2 i ≠ safeReflectConcatMixed p.1 p.2 j} =
      ⋂ (i : Fin (n + m)) (j : Fin (n + m)),
        if i = j then Set.univ
        else {p | safeReflectConcatMixed p.1 p.2 i ≠ safeReflectConcatMixed p.1 p.2 j} := by
    ext p; simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro h i j; by_cases hij : i = j <;> simp [hij, h]
    · intro h i j hij; simpa [hij] using h i j
  rw [h_eq]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i = j
  · simp [hij, isOpen_univ]
  · simp only [hij, ↓reduceIte]
    exact isOpen_ne_fun
      ((continuous_apply i).comp continuous_safeReflectConcatMixed)
      ((continuous_apply j).comp continuous_safeReflectConcatMixed)

private theorem local_time_ordered_eq {G : Type*} [TopologicalSpace G] [Group G]
    [CompactSimpleLieGroup G] {Curv : CurvaturePolynomialAlgebra G}
    (f : PositiveTimeTestData G Curv) (hf : isLocalTestData f) :
    ∃ (P : Fin f.deg → Curv.Poly), f = mkLocalTestData f.deg P f.X f.h_order := by
  have ⟨P, hP⟩ := Classical.axiomOfChoice hf
  refine ⟨P, ?_⟩
  cases f with | mk d ops X hpos hord =>
  dsimp at P hP; unfold mkLocalTestData; congr 1; funext i; exact hP i

/-! ============================================================================
    SECTION 1: `SO(3)` / `SO(4)` GEOMETRY & FINITE CONTINUOUS `Curv.transform` REP
    ============================================================================ -/

theorem embedSO3_one : embedSO3 (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [embedSO3, Matrix.one_apply]

theorem embedSO3_transpose (R : Matrix (Fin 3) (Fin 3) ℝ) :
    (embedSO3 R).transpose = embedSO3 R.transpose := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [embedSO3, Matrix.transpose_apply]

theorem embedSO3_mul (R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    embedSO3 (R₁ * R₂) = embedSO3 R₁ * embedSO3 R₂ := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [embedSO3, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]

theorem embedSO3_orth {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R) :
    (embedSO3 R).transpose * embedSO3 R = 1 := by
  rw [embedSO3_transpose, ← embedSO3_mul, hR.1, embedSO3_one]

theorem embedSO3_det (R : Matrix (Fin 3) (Fin 3) ℝ) :
    (embedSO3 R).det = R.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [embedSO3, Fin.isValue, Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, add_zero]
  have hsub : (embedSO3 R).submatrix Fin.succ (Fin.succAbove 0) = R := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hsub]

theorem embedSO3_mem_SO4 {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R) :
    IsSO4 (embedSO3 R) :=
  ⟨embedSO3_orth hR, by rw [embedSO3_det, hR.2]⟩

theorem timeReflectMatrix_eq_timeReflectMat :
    timeReflectMatrix = timeReflectMat := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [timeReflectMatrix, timeReflectMat, vec4, ofCoords, toCoords, Matrix.diagonal_apply]

theorem embedSO3_comm_timeReflect (R : Matrix (Fin 3) (Fin 3) ℝ) :
    timeReflectMatrix * embedSO3 R * timeReflectMatrix = embedSO3 R := by
  rw [timeReflectMatrix_eq_timeReflectMat]
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [timeReflectMat, embedSO3, Matrix.mul_apply, Matrix.diagonal_apply]

theorem timeReflectMatrix_mul_euclidRot_mul_timeReflectMatrix (u : Fin 3 → ℝ) (θ : ℝ) :
    timeReflectMatrix * euclidRot u θ * timeReflectMatrix = euclidRot u (-θ) := by
  rw [timeReflectMatrix_eq_timeReflectMat]
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [timeReflectMat, euclidRot, Matrix.mul_apply, Matrix.diagonal_apply,
      Real.sin_neg, Real.cos_neg]

theorem euclideanTransform_zero_eq_ofCoords (R : Matrix (Fin 4) (Fin 4) ℝ) (x : EuclideanSpace4) :
    euclideanTransform R 0 x = ofCoords (R.mulVec (toCoords x)) := by
  ext μ
  change 0 + R.mulVec (toCoords x) μ = R.mulVec (toCoords x) μ
  ring

private theorem euclideanTransform_comp (R₁ R₂ : Matrix (Fin 4) (Fin 4) ℝ) (x : EuclideanSpace4) :
    euclideanTransform R₁ 0 (euclideanTransform R₂ 0 x) = euclideanTransform (R₁ * R₂) 0 x := by
  apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
  change toCoords (euclideanTransform R₁ 0 (euclideanTransform R₂ 0 x)) =
    toCoords (euclideanTransform (R₁ * R₂) 0 x)
  rw [euclideanTransform_zero_eq_ofCoords, euclideanTransform_zero_eq_ofCoords,
    euclideanTransform_zero_eq_ofCoords]
  exact Matrix.mulVec_mulVec (toCoords x) R₁ R₂

private theorem euclideanTransform_one (x : EuclideanSpace4) :
    euclideanTransform (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 x = x := by
  apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
  change toCoords (euclideanTransform 1 0 x) = toCoords x
  rw [euclideanTransform_zero_eq_ofCoords]
  exact Matrix.one_mulVec (toCoords x)

theorem toCoords_timeReflect_eq_mulVec (x : EuclideanSpace4) :
    toCoords (timeReflect x) = timeReflectMatrix.mulVec (toCoords x) := by
  ext μ
  fin_cases μ <;>
    simp [timeReflect, timeReflectMatrix, vec4, ofCoords, toCoords,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.diagonal_apply]

theorem timeReflect_euclideanTransform_zero (R : Matrix (Fin 4) (Fin 4) ℝ) (x : EuclideanSpace4) :
    timeReflect (euclideanTransform R 0 x) =
      euclideanTransform (timeReflectMatrix * R * timeReflectMatrix) 0 (timeReflect x) := by
  apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
  change toCoords (timeReflect (euclideanTransform R 0 x)) =
    toCoords (euclideanTransform (timeReflectMatrix * R * timeReflectMatrix) 0 (timeReflect x))
  rw [toCoords_timeReflect_eq_mulVec, euclideanTransform_zero_eq_ofCoords,
    euclideanTransform_zero_eq_ofCoords]
  change timeReflectMatrix.mulVec (R.mulVec (toCoords x)) =
    (timeReflectMatrix * R * timeReflectMatrix).mulVec (toCoords (timeReflect x))
  rw [toCoords_timeReflect_eq_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.mul_assoc, timeReflectMatrix_eq_timeReflectMat,
    timeReflectMat_sq, Matrix.mul_one]

theorem euclideanTransform_embedSO3_time (R : Matrix (Fin 3) (Fin 3) ℝ) (x : EuclideanSpace4) :
    toCoords (euclideanTransform (embedSO3 R) 0 x) 0 = toCoords x 0 := by
  rw [euclideanTransform_zero_eq_ofCoords]
  change (embedSO3 R).mulVec (toCoords x) 0 = toCoords x 0
  simp [embedSO3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem euclideanTransform_embedSO3_spatial (R : Matrix (Fin 3) (Fin 3) ℝ) (x : EuclideanSpace4) :
    spatialPart (toCoords (euclideanTransform (embedSO3 R) 0 x)) =
      R.mulVec (spatialPart (toCoords x)) := by
  rw [euclideanTransform_zero_eq_ofCoords]
  ext i
  fin_cases i <;>
    (simp [spatialPart, embedSO3, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_three, toCoords, ofCoords])

theorem conj_transform_embedSO3
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R) (P : Curv.Poly) :
    Curv.conj (Curv.transform (embedSO3 R) P) =
      Curv.transform (embedSO3 R) (Curv.conj P) := by
  have h := Curv.conj_transform_euclid (embedSO3 R) P (embedSO3_orth hR)
    (by rw [embedSO3_det, hR.2])
  rwa [embedSO3_comm_timeReflect] at h

theorem continuous_wickRotateMatrix_entry (μ ν : Fin 4) :
    Continuous (fun R : Matrix (Fin 4) (Fin 4) ℝ => wickRotateMatrix R μ ν) := by
  unfold wickRotateMatrix
  have h : (fun R : Matrix (Fin 4) (Fin 4) ℝ =>
      (wickMatrix * R.map Complex.ofReal * wickMatrixInv) μ ν) =
      fun R => ∑ α : Fin 4, (∑ β : Fin 4, wickMatrix μ β * (R β α : ℂ)) * wickMatrixInv α ν := by
    ext R; simp [Matrix.mul_apply, Matrix.map_apply]
  rw [h]
  refine cont_finset_sum _ _ fun α _ => (cont_finset_sum _ _ fun β _ => ?_).mul continuous_const
  exact continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply α).comp (continuous_apply β)))

private def ml_cons {α β : Type*}
    [AddCommGroup α] [Module ℂ α] [AddCommGroup β] [Module ℂ β] {m : ℕ}
    (M : MultilinearMap (RingHom.id ℂ) (fun _ : Fin (m + 1) => α) β) (x₀ : α) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin m => α) β where
  toFun w := M (Fin.cons x₀ w)
  map_update_add' w i a b := by
    have hu : ∀ x : α, Fin.cons (α := fun _ => α) x₀ (Function.update w i x) =
        Function.update (Fin.cons (α := fun _ => α) x₀ w) i.succ x := fun x => by
      funext r; refine Fin.cases ?_ (fun t => ?_) r
      · rw [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.cons_zero]
      · rw [Fin.cons_succ]
        by_cases ht : t = i
        · subst ht; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne ht,
            Function.update_of_ne (fun h => ht (Fin.succ_inj.mp h)), Fin.cons_succ]
    rw [hu, hu, hu, M.map_update_add]
  map_update_smul' w i a x := by
    have hu : ∀ y : α, Fin.cons (α := fun _ => α) x₀ (Function.update w i y) =
        Function.update (Fin.cons (α := fun _ => α) x₀ w) i.succ y := fun y => by
      funext r; refine Fin.cases ?_ (fun t => ?_) r
      · rw [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.cons_zero]
      · rw [Fin.cons_succ]
        by_cases ht : t = i
        · subst ht; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne ht,
            Function.update_of_ne (fun h => ht (Fin.succ_inj.mp h)), Fin.cons_succ]
    rw [hu, hu, M.map_update_smul]

/-- Clean induction-on-`m` proof of `ml_sum_pi` (zero `cast`!). -/
private theorem ml_sum_pi {α β : Type*}
    [AddCommGroup α] [Module ℂ α] [AddCommGroup β] [Module ℂ β] :
    ∀ (m : ℕ) (M : MultilinearMap (RingHom.id ℂ) (fun _ : Fin m => α) β)
      {k : Fin m → ℕ}
      (c : (r : Fin m) → Fin (k r) → ℂ)
      (v : (r : Fin m) → Fin (k r) → α),
      M (fun r => ∑ j : Fin (k r), c r j • v r j) =
        ∑ f : (r : Fin m) → Fin (k r),
          (∏ r : Fin m, c r (f r)) • M (fun r => v r (f r)) := by
  intro m
  induction m with
  | zero =>
    intro M k c v
    have h_univ : (Finset.univ : Finset ((r : Fin 0) → Fin (k r))) = {fun r => Fin.elim0 r} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext r; exact Fin.elim0 r
    rw [h_univ, Finset.sum_singleton]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_smul]
    congr 1; funext r; exact Fin.elim0 r
  | succ m ih =>
    intro M k c v
    have h_split : (fun r : Fin (m + 1) => ∑ j : Fin (k r), c r j • v r j) =
        Function.update (fun r : Fin (m + 1) => ∑ j : Fin (k r), c r j • v r j)
          0 (∑ j : Fin (k 0), c 0 j • v 0 j) := by
      funext r; by_cases hr : r = 0
      · subst hr; simp
      · simp [hr]
    rw [h_split, M.map_update_sum]
    have h_each : ∀ j₀ : Fin (k 0),
        M (Function.update (fun r : Fin (m + 1) => ∑ j : Fin (k r), c r j • v r j)
          0 (c 0 j₀ • v 0 j₀)) =
        ∑ g : (r : Fin m) → Fin (k r.succ),
          (c 0 j₀ * ∏ r : Fin m, c r.succ (g r)) •
            M (Fin.cons (v 0 j₀) (fun r => v r.succ (g r))) := by
      intro j₀
      rw [M.map_update_smul]
      have h_eq : Function.update (fun r : Fin (m + 1) => ∑ j : Fin (k r), c r j • v r j) 0 (v 0 j₀) =
          Fin.cons (v 0 j₀) (fun r : Fin m => ∑ j : Fin (k r.succ), c r.succ j • v r.succ j) := by
        funext r; refine Fin.cases (by simp) (fun t => by simp) r
      rw [h_eq]
      change c 0 j₀ • ml_cons M (v 0 j₀) (fun r => ∑ j : Fin (k r.succ), c r.succ j • v r.succ j) = _
      rw [ih (ml_cons M (v 0 j₀)) (fun r => c r.succ) (fun r => v r.succ), Finset.smul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [smul_smul]; rfl
    simp_rw [h_each]
    rw [← Fintype.sum_prod_type']
    let e : (Fin (k 0) × ((r : Fin m) → Fin (k r.succ))) ≃ ((r : Fin (m + 1)) → Fin (k r)) :=
      { toFun := fun p r => Fin.cases p.1 p.2 r
        invFun := fun f => (f 0, fun r => f r.succ)
        left_inv := fun p => rfl
        right_inv := fun f => funext fun r => Fin.cases rfl (fun _ => rfl) r }
    refine Fintype.sum_equiv e _ _ fun p => ?_
    congr 1
    · rw [Fin.prod_univ_succ]; rfl
    · congr 1; funext r; refine Fin.cases rfl (fun _ => rfl) r

/-- A `Curv.LiePoly` element admits a finite continuous `SO(4)` transformation expansion. -/
private def HasLieTransRep
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) (A : Curv.LiePoly) : Prop :=
  ∃ (k : ℕ) (c : Fin k → Matrix (Fin 4) (Fin 4) ℝ → ℂ) (B : Fin k → Curv.LiePoly),
    (∀ j, Continuous (c j)) ∧
    (∀ R : Matrix (Fin 4) (Fin 4) ℝ, R.transpose * R = 1 → Matrix.det R = 1 →
      Curv.transformLie R A = ∑ j : Fin k, c j R • B j)

/-- A `Curv.Poly` element admits a finite continuous `SO(4)` transformation expansion. -/
private def HasPolyTransRep
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) (P : Curv.Poly) : Prop :=
  ∃ (k : ℕ) (c : Fin k → Matrix (Fin 4) (Fin 4) ℝ → ℂ) (Q : Fin k → Curv.Poly),
    (∀ j, Continuous (c j)) ∧
    (∀ R : Matrix (Fin 4) (Fin 4) ℝ, R.transpose * R = 1 → Matrix.det R = 1 →
      Curv.transform R P = ∑ j : Fin k, c j R • Q j)

private theorem liePoly_bracket_props
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) :
    (∀ Z : Curv.LiePoly, ⁅(0 : Curv.LiePoly), Z⁆ = 0) ∧
    (∀ A B Z : Curv.LiePoly, ⁅A + B, Z⁆ = ⁅A, Z⁆ + ⁅B, Z⁆) ∧
    (∀ (c : ℂ) (A Z : Curv.LiePoly), ⁅c • A, Z⁆ = c • ⁅A, Z⁆) ∧
    (∀ Z : Curv.LiePoly, ⁅Z, (0 : Curv.LiePoly)⁆ = 0) ∧
    (∀ Z A B : Curv.LiePoly, ⁅Z, A + B⁆ = ⁅Z, A⁆ + ⁅Z, B⁆) ∧
    (∀ (c : ℂ) (Z A : Curv.LiePoly), ⁅Z, c • A⁆ = c • ⁅Z, A⁆) := by
  obtain ⟨d, B, _, _, _, _, _, hbr, _, _⟩ := Curv.F_and_trace_from_Lie
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z; apply Curv.lie_comp_injective; ext X; rw [hbr, map_zero]; simp [map_zero]
  · intro A B' Z; apply Curv.lie_comp_injective; ext X
    have hL : Curv.lie_comp ⁅A + B', Z⁆ X =
        ∑ i, ∑ j, ((Curv.lie_inner X ⁅B i, B j⁆ : ℝ) : ℂ) •
          ((Curv.lie_comp A (B i) + Curv.lie_comp B' (B i)) * Curv.lie_comp Z (B j)) := by
      rw [hbr]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show Curv.lie_comp (A + B') (B i) = Curv.lie_comp A (B i) + Curv.lie_comp B' (B i) from
        by rw [map_add]; rfl]
    have hR : Curv.lie_comp (⁅A, Z⁆ + ⁅B', Z⁆) X =
        Curv.lie_comp ⁅A, Z⁆ X + Curv.lie_comp ⁅B', Z⁆ X := by rw [map_add]; rfl
    rw [hL, hR, hbr, hbr]
    simp_rw [add_mul, smul_add, Finset.sum_add_distrib]
  · intro c A Z; apply Curv.lie_comp_injective; ext X
    have hL : Curv.lie_comp ⁅c • A, Z⁆ X =
        ∑ i, ∑ j, ((Curv.lie_inner X ⁅B i, B j⁆ : ℝ) : ℂ) •
          ((c • Curv.lie_comp A (B i)) * Curv.lie_comp Z (B j)) := by
      rw [hbr]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show Curv.lie_comp (c • A) (B i) = c • Curv.lie_comp A (B i) from
        by rw [map_smul]; rfl]
    have hR : Curv.lie_comp (c • ⁅A, Z⁆) X = c • Curv.lie_comp ⁅A, Z⁆ X := by rw [map_smul]; rfl
    rw [hL, hR, hbr]
    simp_rw [Algebra.smul_mul_assoc, Finset.smul_sum, smul_comm c]
  · intro Z; apply Curv.lie_comp_injective; ext X; rw [hbr, map_zero]; simp [map_zero]
  · intro Z A B'; apply Curv.lie_comp_injective; ext X
    have hL : Curv.lie_comp ⁅Z, A + B'⁆ X =
        ∑ i, ∑ j, ((Curv.lie_inner X ⁅B i, B j⁆ : ℝ) : ℂ) •
          (Curv.lie_comp Z (B i) * (Curv.lie_comp A (B j) + Curv.lie_comp B' (B j))) := by
      rw [hbr]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show Curv.lie_comp (A + B') (B j) = Curv.lie_comp A (B j) + Curv.lie_comp B' (B j) from
        by rw [map_add]; rfl]
    have hR : Curv.lie_comp (⁅Z, A⁆ + ⁅Z, B'⁆) X =
        Curv.lie_comp ⁅Z, A⁆ X + Curv.lie_comp ⁅Z, B'⁆ X := by rw [map_add]; rfl
    rw [hL, hR, hbr, hbr]
    simp_rw [mul_add, smul_add, Finset.sum_add_distrib]
  · intro c Z A; apply Curv.lie_comp_injective; ext X
    have hL : Curv.lie_comp ⁅Z, c • A⁆ X =
        ∑ i, ∑ j, ((Curv.lie_inner X ⁅B i, B j⁆ : ℝ) : ℂ) •
          (Curv.lie_comp Z (B i) * (c • Curv.lie_comp A (B j))) := by
      rw [hbr]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show Curv.lie_comp (c • A) (B j) = c • Curv.lie_comp A (B j) from
        by rw [map_smul]; rfl]
    have hR : Curv.lie_comp (c • ⁅Z, A⁆) X = c • Curv.lie_comp ⁅Z, A⁆ X := by rw [map_smul]; rfl
    rw [hL, hR, hbr]
    simp_rw [Algebra.mul_smul_comm, Finset.smul_sum, smul_comm c]

private theorem hasLieTransRep_exists
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) (A : Curv.LiePoly) :
    HasLieTransRep Curv A := by
  let S : Submodule ℂ Curv.LiePoly :=
    { carrier := {X | HasLieTransRep Curv X}
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun R _ _ => by simp⟩
      add_mem' := by
        rintro X Y ⟨k1, c1, B1, hc1, hX⟩ ⟨k2, c2, B2, hc2, hY⟩
        refine ⟨k1 + k2, Fin.addCases c1 c2, Fin.addCases B1 B2, ?_, ?_⟩
        · intro j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
          · simpa using hc1 i
          · simpa using hc2 i
        · intro R hR1 hR2
          rw [map_add, hX R hR1 hR2, hY R hR1 hR2, Fin.sum_univ_add]
          simp
      smul_mem' := by
        rintro a X ⟨k, c, B, hc, hX⟩
        refine ⟨k, fun j R => a * c j R, B, fun j => continuous_const.mul (hc j), ?_⟩
        intro R hR1 hR2
        rw [map_smul, hX R hR1 hR2, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => smul_smul a (c j R) (B j) }
  have hS : S = ⊤ := Curv.LiePoly_generated S
    (fun μ ν => by
      let e := Fintype.equivFin (Fin 4 × Fin 4)
      refine ⟨16, fun j R =>
        wickRotateMatrix R (e.symm j).1 μ * wickRotateMatrix R (e.symm j).2 ν,
        fun j => Curv.F (e.symm j).1 (e.symm j).2,
        fun j => (continuous_wickRotateMatrix_entry _ _).mul (continuous_wickRotateMatrix_entry _ _),
        fun R hR1 hR2 => ?_⟩
      rw [Curv.transformLie_euclid_F R μ ν hR1 hR2, ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ fun p => ?_
      change _ = _ • Curv.F (e.symm (e p)).1 (e.symm (e p)).2
      simp only [Equiv.symm_apply_apply])
    (fun μ X hX => by
      rcases hX with ⟨k, c, B, hc, hrep⟩
      let e := Fintype.equivFin (Fin 4 × Fin k)
      refine ⟨Fintype.card (Fin 4 × Fin k),
        fun j R => wickRotateMatrix R (e.symm j).1 μ * c (e.symm j).2 R,
        fun j => Curv.covDeriv (e.symm j).1 (B (e.symm j).2),
        fun j => (continuous_wickRotateMatrix_entry _ _).mul (hc _),
        fun R hR1 hR2 => ?_⟩
      rw [Curv.transformLie_euclid_covDeriv R μ X hR1 hR2, hrep R hR1 hR2]
      have h_inner : ∀ μ' : Fin 4,
          (wickRotateMatrix R μ' μ) • Curv.covDeriv μ' (∑ i : Fin k, c i R • B i) =
          ∑ i : Fin k, (wickRotateMatrix R μ' μ * c i R) • Curv.covDeriv μ' (B i) := by
        intro μ'; rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_smul]
      simp_rw [h_inner]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ fun p => ?_
      change _ = (wickRotateMatrix R (e.symm (e p)).1 μ * c (e.symm (e p)).2 R) •
        Curv.covDeriv (e.symm (e p)).1 (B (e.symm (e p)).2)
      simp only [Equiv.symm_apply_apply])
    (fun X Y hX hY => by
      rcases hX with ⟨k1, c1, B1, hc1, hrep1⟩
      rcases hY with ⟨k2, c2, B2, hc2, hrep2⟩
      let e := Fintype.equivFin (Fin k1 × Fin k2)
      refine ⟨Fintype.card (Fin k1 × Fin k2),
        fun j R => c1 (e.symm j).1 R * c2 (e.symm j).2 R,
        fun j => ⁅B1 (e.symm j).1, B2 (e.symm j).2⁆,
        fun j => (hc1 _).mul (hc2 _),
        fun R hR1 hR2 => ?_⟩
      rw [Curv.transformLie_bracket, hrep1 R hR1 hR2, hrep2 R hR1 hR2]
      obtain ⟨h0l, haddl, hsmull, h0r, haddr, hsmulr⟩ := liePoly_bracket_props Curv
      have h_sl : ∀ (s : Finset (Fin k1)) (g : Fin k1 → Curv.LiePoly) (Z : Curv.LiePoly),
          ⁅∑ i ∈ s, g i, Z⁆ = ∑ i ∈ s, ⁅g i, Z⁆ := fun s g Z => by
        induction s using Finset.cons_induction with
        | empty => rw [Finset.sum_empty, Finset.sum_empty, h0l]
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, haddl, ih]
      have h_sr : ∀ (Z : Curv.LiePoly) (s : Finset (Fin k2)) (g : Fin k2 → Curv.LiePoly),
          ⁅Z, ∑ i ∈ s, g i⁆ = ∑ i ∈ s, ⁅Z, g i⁆ := fun Z s g => by
        induction s using Finset.cons_induction with
        | empty => rw [Finset.sum_empty, Finset.sum_empty, h0r]
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, haddr, ih]
      rw [h_sl]
      simp_rw [h_sr, hsmull, hsmulr, smul_smul]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ fun p => ?_
      change _ = (c1 (e.symm (e p)).1 R * c2 (e.symm (e p)).2 R) •
        ⁅B1 (e.symm (e p)).1, B2 (e.symm (e p)).2⁆
      simp only [Equiv.symm_apply_apply])
  have hmem : A ∈ S := by rw [hS]; trivial
  exact hmem

/-- **Finite continuous `SO(4)` transformation representation on `Curv.Poly`**:
    every local curvature polynomial `P` satisfies `transform R P = ∑ j, c j R • Q j`
    with continuous coefficient functions `c j` and fixed basis elements `Q j`. -/
theorem exists_poly_transform_rep
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) (P : Curv.Poly) :
    ∃ (k : ℕ) (c : Fin k → Matrix (Fin 4) (Fin 4) ℝ → ℂ) (Q : Fin k → Curv.Poly),
      (∀ j, Continuous (c j)) ∧
      (∀ R : Matrix (Fin 4) (Fin 4) ℝ, R.transpose * R = 1 → Matrix.det R = 1 →
        Curv.transform R P = ∑ j : Fin k, c j R • Q j) := by
  let S : Submodule ℂ Curv.Poly :=
    { carrier := {X | HasPolyTransRep Curv X}
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun R _ _ => by simp⟩
      add_mem' := by
        rintro X Y ⟨k1, c1, Q1, hc1, hX⟩ ⟨k2, c2, Q2, hc2, hY⟩
        refine ⟨k1 + k2, Fin.addCases c1 c2, Fin.addCases Q1 Q2, ?_, ?_⟩
        · intro j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
          · simpa using hc1 i
          · simpa using hc2 i
        · intro R hR1 hR2
          rw [map_add, hX R hR1 hR2, hY R hR1 hR2, Fin.sum_univ_add]
          simp
      smul_mem' := by
        rintro a X ⟨k, c, Q, hc, hX⟩
        refine ⟨k, fun j R => a * c j R, Q, fun j => continuous_const.mul (hc j), ?_⟩
        intro R hR1 hR2
        rw [map_smul, hX R hR1 hR2, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => smul_smul a (c j R) (Q j) }
  have hS : S = ⊤ := Curv.Poly_generated_by_inv_contract S
    (⟨1, fun _ _ => 1, fun _ => 1, fun _ => continuous_const, fun R _ _ => by
      simp [Curv.transform_one]⟩)
    (fun X Y => by
      rcases hasLieTransRep_exists Curv X with ⟨k1, c1, B1, hc1, hrep1⟩
      rcases hasLieTransRep_exists Curv Y with ⟨k2, c2, B2, hc2, hrep2⟩
      let e := Fintype.equivFin (Fin k1 × Fin k2)
      refine ⟨Fintype.card (Fin k1 × Fin k2),
        fun j R => c1 (e.symm j).1 R * c2 (e.symm j).2 R,
        fun j => Curv.trace_pair (B1 (e.symm j).1) (B2 (e.symm j).2),
        fun j => (hc1 _).mul (hc2 _),
        fun R hR1 hR2 => ?_⟩
      rw [Curv.transform_trace_pair, hrep1 R hR1 hR2, hrep2 R hR1 hR2]
      have h_sum_l : ∀ (s : Finset (Fin k1)) (g : Fin k1 → Curv.LiePoly) (Z : Curv.LiePoly),
          Curv.trace_pair (∑ i ∈ s, g i) Z = ∑ i ∈ s, Curv.trace_pair (g i) Z := by
        intro s g Z
        induction s using Finset.cons_induction with
        | empty =>
          have := Curv.trace_pair_smul_left 0 0 Z; simpa using this
        | cons a s ha ih =>
          rw [Finset.sum_cons, Curv.trace_pair_add_left, ih, Finset.sum_cons]
      have h_sum_r : ∀ (Z : Curv.LiePoly) (s : Finset (Fin k2)) (g : Fin k2 → Curv.LiePoly),
          Curv.trace_pair Z (∑ i ∈ s, g i) = ∑ i ∈ s, Curv.trace_pair Z (g i) := by
        intro Z s g
        calc Curv.trace_pair Z (∑ i ∈ s, g i)
            = Curv.trace_pair (∑ i ∈ s, g i) Z := Curv.trace_pair_symm _ _
          _ = ∑ i ∈ s, Curv.trace_pair (g i) Z := by
              induction s using Finset.cons_induction with
              | empty => have := Curv.trace_pair_smul_left 0 0 Z; simpa using this
              | cons a s ha ih => rw [Finset.sum_cons, Curv.trace_pair_add_left, ih, Finset.sum_cons]
          _ = ∑ i ∈ s, Curv.trace_pair Z (g i) :=
              Finset.sum_congr rfl fun i _ => Curv.trace_pair_symm _ _
      rw [h_sum_l]
      simp_rw [h_sum_r, Curv.trace_pair_smul_left]
      have h_smul_r : ∀ (a : ℂ) (Z W : Curv.LiePoly),
          Curv.trace_pair Z (a • W) = a • Curv.trace_pair Z W := by
        intro a Z W; rw [Curv.trace_pair_symm, Curv.trace_pair_smul_left, Curv.trace_pair_symm]
      simp_rw [h_smul_r, smul_smul]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ fun p => ?_
      change _ = (c1 (e.symm (e p)).1 R * c2 (e.symm (e p)).2 R) •
        Curv.trace_pair (B1 (e.symm (e p)).1) (B2 (e.symm (e p)).2)
      simp only [Equiv.symm_apply_apply])
    (fun m T hT Φ => by
      have h_all : ∀ r : Fin m, HasLieTransRep Curv (Φ r) := fun r => hasLieTransRep_exists Curv (Φ r)
      choose k c B hc hrep using h_all
      let Idx := (r : Fin m) → Fin (k r)
      let e := Fintype.equivFin Idx
      refine ⟨Fintype.card Idx,
        fun j R => ∏ r : Fin m, c r (e.symm j r) R,
        fun j => Curv.inv_contract m T hT (fun r => B r (e.symm j r)),
        fun j => cont_finset_prod _ _ fun r _ => hc r _,
        fun R hR1 hR2 => ?_⟩
      rw [Curv.transform_inv_contract]
      have hΦ : (fun r => Curv.transformLie R (Φ r)) = fun r => ∑ j : Fin (k r), c r j R • B r j :=
        funext fun r => hrep r R hR1 hR2
      rw [hΦ, ml_sum_pi m (Curv.inv_contract m T hT) (fun r j => c r j R) B]
      refine Fintype.sum_equiv e _ _ fun p => ?_
      change _ = (∏ r : Fin m, c r (e.symm (e p) r) R) •
        Curv.inv_contract m T hT (fun r => B r (e.symm (e p) r))
      simp only [Equiv.symm_apply_apply])
    (fun X Y hX hY => by
      rcases hX with ⟨k1, c1, Q1, hc1, hrep1⟩
      rcases hY with ⟨k2, c2, Q2, hc2, hrep2⟩
      let e := Fintype.equivFin (Fin k1 × Fin k2)
      refine ⟨Fintype.card (Fin k1 × Fin k2),
        fun j R => c1 (e.symm j).1 R * c2 (e.symm j).2 R,
        fun j => Q1 (e.symm j).1 * Q2 (e.symm j).2,
        fun j => (hc1 _).mul (hc2 _),
        fun R hR1 hR2 => ?_⟩
      rw [Curv.transform_prod, hrep1 R hR1 hR2, hrep2 R hR1 hR2, Finset.sum_mul]
      simp_rw [Finset.mul_sum, smul_mul_smul_comm]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ fun p => ?_
      change _ = (c1 (e.symm (e p)).1 R * c2 (e.symm (e p)).2 R) •
        (Q1 (e.symm (e p)).1 * Q2 (e.symm (e p)).2)
      simp only [Equiv.symm_apply_apply])
  have hmem : P ∈ S := by rw [hS]; trivial
  exact hmem

/-! ============================================================================
    SECTION 2: GLOBAL UNITARY `SO(3)` REPRESENTATION `gnsLocalRot3`
    ============================================================================ -/

/-- Action of `R ∈ SO(3)` on a `PositiveTimeTestData` configuration. -/
def rot3TestData
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (R : Matrix (Fin 3) (Fin 3) ℝ) (f : PositiveTimeTestData G Curv) :
    PositiveTimeTestData G Curv where
  deg := f.deg
  ops := fun i => match f.ops i with
    | .localCurv P => .localCurv (Curv.transform (embedSO3 R) P)
    | .wilsonChar chi => .wilsonChar chi
  X := fun i => euclideanTransform (embedSO3 R) 0 (f.X i)
  h_pos := fun i => by rw [euclideanTransform_embedSO3_time]; exact f.h_pos i
  h_order :=
    ⟨fun i => by dsimp only; rw [euclideanTransform_embedSO3_time]; exact f.h_order.1 i,
     fun i j hij => by
       dsimp only; rw [euclideanTransform_embedSO3_time, euclideanTransform_embedSO3_time]
       exact f.h_order.2 hij⟩

theorem rot3TestData_isLocal
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (R : Matrix (Fin 3) (Fin 3) ℝ) {f : PositiveTimeTestData G Curv} (hf : isLocalTestData f) :
    isLocalTestData (rot3TestData R f) := by
  intro i; rcases hf i with ⟨P, hP⟩
  exact ⟨Curv.transform (embedSO3 R) P, by simp [rot3TestData, hP]⟩

theorem rot3TestData_one
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (f : PositiveTimeTestData G Curv) :
    rot3TestData 1 f = f := by
  cases f with | mk deg ops X hpos hord =>
  unfold rot3TestData
  congr 1
  · funext i; dsimp only; cases ops i with
    | localCurv P => simp [embedSO3_one, Curv.transform_id]
    | wilsonChar chi => rfl
  · funext i
    rw [embedSO3_one, euclideanTransform_zero_eq_ofCoords, Matrix.one_mulVec]
    exact (WithLp.equiv 2 (Fin 4 → ℝ)).symm_apply_apply _

theorem rot3TestData_mul
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    {R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ} (h1 : IsSO3 R₁) (h2 : IsSO3 R₂)
    (f : PositiveTimeTestData G Curv) :
    rot3TestData (R₁ * R₂) f = rot3TestData R₁ (rot3TestData R₂ f) := by
  cases f with | mk deg ops X hpos hord =>
  unfold rot3TestData
  congr 1
  · funext i; dsimp only; cases ops i with
    | localCurv P =>
      dsimp only
      rw [embedSO3_mul, Curv.transform_euclid_mul _ _ (embedSO3_orth h1) (embedSO3_orth h2)]
      rfl
    | wilsonChar chi => rfl
  · funext i
    apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
    change toCoords (euclideanTransform (embedSO3 (R₁ * R₂)) 0 (X i)) =
      toCoords (euclideanTransform (embedSO3 R₁) 0 (euclideanTransform (embedSO3 R₂) 0 (X i)))
    rw [embedSO3_mul, euclideanTransform_zero_eq_ofCoords, euclideanTransform_zero_eq_ofCoords,
      euclideanTransform_zero_eq_ofCoords]
    exact (Matrix.mulVec_mulVec (toCoords (X i)) (embedSO3 R₁) (embedSO3 R₂)).symm

theorem rot3TestData_vacuum
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    rot3TestData R (vacuumTestData G Curv) = vacuumTestData G Curv := by
  unfold rot3TestData vacuumTestData; congr 1
  · funext i; exact Fin.elim0 i
  · funext i; exact Fin.elim0 i

private theorem euclideanTransform_embedSO3_shift (R : Matrix (Fin 3) (Fin 3) ℝ)
    (t : ℝ) (x : EuclideanSpace4) :
    euclideanTransform (embedSO3 R) 0 (euclideanShift t 0 (fun _ : Fin 1 => x) 0) =
      euclideanShift t 0 (fun _ : Fin 1 => euclideanTransform (embedSO3 R) 0 x) 0 := by
  have hx : toCoords (euclideanShift t 0 (fun _ : Fin 1 => x) 0) =
      toCoords x + (fun ν : Fin 4 => if ν = 0 then t else 0) := by
    ext ν; fin_cases ν <;> simp [euclideanShift, vec4, ofCoords, toCoords]
  apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
  ext μ
  change toCoords (euclideanTransform (embedSO3 R) 0 (euclideanShift t 0 (fun _ : Fin 1 => x) 0)) μ =
    toCoords (euclideanShift t 0 (fun _ : Fin 1 => euclideanTransform (embedSO3 R) 0 x) 0) μ
  rw [euclideanTransform_zero_eq_ofCoords]
  have hr : toCoords (euclideanShift t 0 (fun _ : Fin 1 => euclideanTransform (embedSO3 R) 0 x) 0) μ =
      (embedSO3 R).mulVec (toCoords x) μ + (if μ = 0 then t else 0) := by
    rw [euclideanTransform_zero_eq_ofCoords]
    fin_cases μ <;> simp [euclideanShift, vec4, ofCoords, toCoords]
  rw [hr]
  change (embedSO3 R).mulVec (toCoords (euclideanShift t 0 (fun _ : Fin 1 => x) 0)) μ = _
  rw [hx, Matrix.mulVec_add]
  change (embedSO3 R).mulVec (toCoords x) μ +
      (embedSO3 R).mulVec (fun ν : Fin 4 => if ν = 0 then t else 0) μ = _
  congr 1
  fin_cases μ <;> simp [embedSO3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem rot3TestData_comm_timeShift
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (R : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (ht : 0 ≤ t) (f : PositiveTimeTestData G Curv) :
    rot3TestData R (shiftPositiveTimeTestData t ht f) =
      shiftPositiveTimeTestData t ht (rot3TestData R f) := by
  cases f; unfold rot3TestData shiftPositiveTimeTestData; congr 1
  funext i; exact euclideanTransform_embedSO3_shift R t _

theorem rot3TestData_intertwine_spatialShift
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (R : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3 → ℝ) (f : PositiveTimeTestData G Curv) :
    rot3TestData R (spatialShiftTestData a f) =
      spatialShiftTestData (R.mulVec a) (rot3TestData R f) := by
  cases f with | mk deg ops X hpos hord =>
  unfold rot3TestData spatialShiftTestData; congr 1
  funext i; ext μ
  change toCoords (euclideanTransform (embedSO3 R) 0 (X i + Track3Spatial.spatialVec a)) μ =
    toCoords (euclideanTransform (embedSO3 R) 0 (X i)) μ +
      toCoords (Track3Spatial.spatialVec (R.mulVec a)) μ
  rw [euclideanTransform_zero_eq_ofCoords, euclideanTransform_zero_eq_ofCoords]
  change (embedSO3 R).mulVec (toCoords (X i + Track3Spatial.spatialVec a)) μ =
    (embedSO3 R).mulVec (toCoords (X i)) μ + toCoords (Track3Spatial.spatialVec (R.mulVec a)) μ
  have hadd : toCoords (X i + Track3Spatial.spatialVec a) =
      toCoords (X i) + toCoords (Track3Spatial.spatialVec a) := rfl
  rw [hadd, Matrix.mulVec_add]
  congr 1
  fin_cases μ <;>
    simp [embedSO3, Track3Spatial.spatialVec, vec4, ofCoords, toCoords,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]

/-- Exact invariance of `sesqOS` under `SO(3)` spatial rotations (from `os1_euclidean_invariance`
    and `Curv.conj_transform_euclid`). -/
theorem sesqOS_rot3
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R) (f g : PositiveTimeTestData G Curv) :
    sesqOS os (rot3TestData R f) (rot3TestData R g) = sesqOS os f g := by
  unfold sesqOS osSesquilinearForm rot3TestData
  dsimp only
  have h_inv := os.os1_euclidean_invariance (f.deg + g.deg)
    (safeReflectConcatLabels f.ops g.ops) (embedSO3 R) 0
    (safeReflectConcatMixed f.X g.X) (embedSO3_orth hR) (by rw [embedSO3_det, hR.2])
    (safeReflectConcatMixed_pairwise_ne f.h_pos g.h_pos
      (strictlyTimeOrderedPos_pairwise_ne f.h_order)
      (strictlyTimeOrderedPos_pairwise_ne g.h_order))
  have h_op :
      (fun k => match safeReflectConcatLabels f.ops g.ops k with
        | .localCurv P => .localCurv (Curv.transform (embedSO3 R) P)
        | .wilsonChar chi => .wilsonChar chi) =
      safeReflectConcatLabels
        (fun i => match f.ops i with
          | .localCurv P => .localCurv (Curv.transform (embedSO3 R) P)
          | .wilsonChar chi => .wilsonChar chi)
        (fun j => match g.ops j with
          | .localCurv P => .localCurv (Curv.transform (embedSO3 R) P)
          | .wilsonChar chi => .wilsonChar chi) := by
    ext k; unfold safeReflectConcatLabels
    split_ifs with hk
    · dsimp only
      cases hcase : f.ops ⟨f.deg - 1 - k.val, by omega⟩ with
      | localCurv P =>
        simp only [ObservableLabel.conj]
        rw [conj_transform_embedSO3 Curv hR P]
      | wilsonChar chi => rfl
    · rfl
  have h_pt : (fun k => euclideanTransform (embedSO3 R) 0 (safeReflectConcatMixed f.X g.X k)) =
      safeReflectConcatMixed
        (fun i => euclideanTransform (embedSO3 R) 0 (f.X i))
        (fun j => euclideanTransform (embedSO3 R) 0 (g.X j)) := by
    ext k; unfold safeReflectConcatMixed
    split_ifs with hk
    · rw [timeReflect_euclideanTransform_zero, embedSO3_comm_timeReflect]
    · rfl
  exact (congrArg₂ (os.schwinger (f.deg + g.deg)) h_op h_pt).symm.trans h_inv

/-- Lift of `SO(3)` rotation to `FormalPosTimeState`. -/
noncomputable def formalRot3
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (R : Matrix (Fin 3) (Fin 3) ℝ) : FormalPosTimeState G Curv →ₗ[ℂ] FormalPosTimeState G Curv :=
  Finsupp.lmapDomain ℂ ℂ (rot3TestData R)

theorem sesqOSLinear_formalRot3
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R) (φ ψ : FormalPosTimeState G Curv) :
    sesqOSLinear os (formalRot3 R φ) (formalRot3 R ψ) = sesqOSLinear os φ ψ := by
  refine Finsupp.induction_linear φ (by simp) (fun x y hx hy => by
    rw [map_add, sesqOSLinear_add_left, sesqOSLinear_add_left, hx, hy]) ?_
  intro f cf
  refine Finsupp.induction_linear ψ (by simp) (fun x y hx hy => by
    rw [map_add, sesqOSLinear_add_right, sesqOSLinear_add_right, hx, hy]) ?_
  intro g cg
  simp only [formalRot3, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    sesqOSLinear_single_single, sesqOS_rot3 os hR]

theorem sesqOSHerm_formalRot3
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R) (φ ψ : FormalPosTimeState G Curv) :
    sesqOSHerm os (formalRot3 R φ) (formalRot3 R ψ) = sesqOSHerm os φ ψ := by
  unfold sesqOSHerm
  rw [sesqOSLinear_formalRot3 os hR, sesqOSLinear_formalRot3 os hR]

/-- `SO(3)` rotation linear isometry on `GNSLinearPreHilbert os`. -/
noncomputable def gnsLinearRot3
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : IsSO3 R) :
    GNSLinearPreHilbert os →ₗᵢ[ℂ] GNSLinearPreHilbert os where
  toLinearMap :=
    Submodule.mapQ (osHermNullSubmodule os) (osHermNullSubmodule os) (formalRot3 R) (by
      intro φ hφ
      change (sesqOSHerm os (formalRot3 R φ) (formalRot3 R φ)).re = 0
      rw [sesqOSHerm_formalRot3 os hR]; exact hφ)
  norm_map' x := by
    refine Submodule.Quotient.induction_on _ x fun φ => ?_
    change Real.sqrt (sesqOSHerm os (formalRot3 R φ) (formalRot3 R φ)).re =
      Real.sqrt (sesqOSHerm os φ φ).re
    rw [sesqOSHerm_formalRot3 os hR]

/-- Bounded `SO(3)` rotation operator on `GNSCompletedHilbert os`. -/
noncomputable def gnsRot3CLM
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : IsSO3 R) :
    GNSCompletedHilbert os →L[ℂ] GNSCompletedHilbert os :=
  ContinuousLinearMap.extend
    ((gnsLinearToCompleted os).toContinuousLinearMap.comp
      (gnsLinearRot3 os R hR).toContinuousLinearMap)
    (gnsLinearToCompleted os).toContinuousLinearMap

theorem gnsRot3CLM_apply_coe
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : IsSO3 R) (x : GNSLinearPreHilbert os) :
    gnsRot3CLM os R hR (gnsLinearToCompleted os x) =
      gnsLinearToCompleted os (gnsLinearRot3 os R hR x) :=
  ContinuousLinearMap.extend_eq _ (gnsLinearToCompleted_denseRange os)
    (gnsLinearToCompleted os).isometry.isUniformInducing x

theorem gnsRot3CLM_unique
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : IsSO3 R)
    (g : GNSCompletedHilbert os →L[ℂ] GNSCompletedHilbert os)
    (hg : g.comp (gnsLinearToCompleted os).toContinuousLinearMap =
      (gnsLinearToCompleted os).toContinuousLinearMap.comp
        (gnsLinearRot3 os R hR).toContinuousLinearMap) :
    gnsRot3CLM os R hR = g :=
  ContinuousLinearMap.extend_unique _ (gnsLinearToCompleted_denseRange os)
    (gnsLinearToCompleted os).isometry.isUniformInducing g hg

theorem gnsRot3CLM_apply_single
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : IsSO3 R) (f : PositiveTimeTestData G Curv) :
    gnsRot3CLM os R hR (gnsSingleState os f) =
      gnsSingleState os (rot3TestData R f) := by
  unfold gnsSingleState
  rw [gnsRot3CLM_apply_coe]
  congr 1; simp [gnsLinearRot3, formalRot3]

theorem gnsRot3CLM_norm_map
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : IsSO3 R) (ψ : GNSCompletedHilbert os) :
    ‖gnsRot3CLM os R hR ψ‖ = ‖ψ‖ := by
  refine (gnsLinearToCompleted_denseRange os).induction_on ψ ?_ ?_
  · exact isClosed_eq (gnsRot3CLM os R hR).continuous.norm continuous_norm
  · intro x
    rw [gnsRot3CLM_apply_coe, (gnsLinearToCompleted os).norm_map,
      (gnsLinearRot3 os R hR).norm_map, (gnsLinearToCompleted os).norm_map]

theorem isSO3_one : IsSO3 (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  ⟨by simp, Matrix.det_one⟩

theorem isSO3_transpose {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R) :
    IsSO3 R.transpose :=
  ⟨by simp [Matrix.transpose_transpose, mul_eq_one_comm.mp hR.1],
   by rw [Matrix.det_transpose, hR.2]⟩

theorem isSO3_mul {R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ} (h1 : IsSO3 R₁) (h2 : IsSO3 R₂) :
    IsSO3 (R₁ * R₂) :=
  ⟨by calc (R₁ * R₂).transpose * (R₁ * R₂)
        = R₂.transpose * (R₁.transpose * R₁) * R₂ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = R₂.transpose * R₂ := by rw [h1.1, Matrix.mul_one]
      _ = 1 := h2.1,
   by rw [Matrix.det_mul, h1.2, h2.2, one_mul]⟩

theorem gnsRot3CLM_one
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    gnsRot3CLM os 1 isSO3_one = ContinuousLinearMap.id ℂ (GNSCompletedHilbert os) := by
  refine gnsRot3CLM_unique os 1 isSO3_one _ ?_
  ext x
  refine Submodule.Quotient.induction_on _ x fun φ => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    LinearIsometry.coe_toContinuousLinearMap, gnsLinearRot3,
    LinearIsometry.coe_mk, Submodule.mapQ_apply]
  congr 1; congr 1
  have h_id : formalRot3 (G := G) (Curv := Curv) 1 = LinearMap.id := by
    apply Finsupp.lhom_ext; intro f c; simp [formalRot3, rot3TestData_one]
  simp [h_id]

theorem gnsRot3CLM_mul
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ} (h1 : IsSO3 R₁) (h2 : IsSO3 R₂) :
    gnsRot3CLM os (R₁ * R₂) (isSO3_mul h1 h2) =
      (gnsRot3CLM os R₁ h1).comp (gnsRot3CLM os R₂ h2) := by
  refine gnsRot3CLM_unique os (R₁ * R₂) (isSO3_mul h1 h2) _ ?_
  ext x
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [gnsRot3CLM_apply_coe, gnsRot3CLM_apply_coe]
  refine Submodule.Quotient.induction_on _ x fun φ => ?_
  congr 1; simp only [gnsLinearRot3, LinearIsometry.coe_mk, Submodule.mapQ_apply]
  congr 1
  have h_comp : formalRot3 (G := G) (Curv := Curv) (R₁ * R₂) =
      (formalRot3 R₁).comp (formalRot3 R₂) := by
    apply Finsupp.lhom_ext; intro f c; simp [formalRot3, rot3TestData_mul h1 h2]
  simp [h_comp]

theorem gnsRot3CLM_maps_local
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : IsSO3 R)
    {ψ : GNSCompletedHilbert os} (hψ : ψ ∈ gnsLocalSubmodule os) :
    gnsRot3CLM os R hR ψ ∈ gnsLocalSubmodule os := by
  let V := gnsRot3CLM os R hR
  have h_pre : ∀ x ∈ gnsLocalPreSubmodule os, V x ∈ gnsLocalSubmodule os := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y ⟨f, hf, rfl⟩
      rw [gnsRot3CLM_apply_single os R hR f]
      exact gnsSingleState_mem_localSubmodule os (rot3TestData_isLocal R hf)
    · simp
    · intro x₁ x₂ _ _ h1 h2; rw [map_add]; exact (gnsLocalSubmodule os).add_mem h1 h2
    · intro c x₁ _ h1; rw [map_smul]; exact (gnsLocalSubmodule os).smul_mem c h1
  exact closure_minimal (show (gnsLocalPreSubmodule os : Set (GNSCompletedHilbert os)) ⊆
    V ⁻¹' (gnsLocalSubmodule os : Set (GNSCompletedHilbert os)) from h_pre)
    ((gnsLocalSubmodule_isClosed os).preimage V.continuous) hψ

/-- **Global unitary `SO(3)` rotation group `V_rot3(R)` on `GNSLocalHilbert os`**. -/
noncomputable def gnsLocalRot3
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : IsSO3 R) :
    GNSLocalHilbert os ≃ₗᵢ[ℂ] GNSLocalHilbert os where
  toFun ψ := ⟨gnsRot3CLM os R hR ψ.1, gnsRot3CLM_maps_local os R hR ψ.2⟩
  invFun ψ := ⟨gnsRot3CLM os R.transpose (isSO3_transpose hR) ψ.1,
    gnsRot3CLM_maps_local os R.transpose (isSO3_transpose hR) ψ.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)
  left_inv ψ := by
    apply Subtype.ext
    change ((gnsRot3CLM os R.transpose (isSO3_transpose hR)).comp (gnsRot3CLM os R hR)) ψ.1 = ψ.1
    rw [← gnsRot3CLM_mul os (isSO3_transpose hR) hR]
    have h1 : gnsRot3CLM os (R.transpose * R) (isSO3_mul (isSO3_transpose hR) hR) =
        gnsRot3CLM os 1 isSO3_one := by congr 1; exact hR.1
    rw [h1, gnsRot3CLM_one]; rfl
  right_inv ψ := by
    apply Subtype.ext
    change ((gnsRot3CLM os R hR).comp (gnsRot3CLM os R.transpose (isSO3_transpose hR))) ψ.1 = ψ.1
    rw [← gnsRot3CLM_mul os hR (isSO3_transpose hR)]
    have h1 : gnsRot3CLM os (R * R.transpose) (isSO3_mul hR (isSO3_transpose hR)) =
        gnsRot3CLM os 1 isSO3_one := by congr 1; exact mul_eq_one_comm.mp hR.1
    rw [h1, gnsRot3CLM_one]; rfl
  norm_map' ψ := gnsRot3CLM_norm_map os R hR ψ.1

theorem gnsLocalRot3_one
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (ψ : GNSLocalHilbert os) :
    gnsLocalRot3 os 1 isSO3_one ψ = ψ :=
  Subtype.ext (congrArg (fun T => T ψ.1) (gnsRot3CLM_one os))

theorem gnsLocalRot3_mul
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ} (h1 : IsSO3 R₁) (h2 : IsSO3 R₂)
    (ψ : GNSLocalHilbert os) :
    gnsLocalRot3 os (R₁ * R₂) (isSO3_mul h1 h2) ψ =
      gnsLocalRot3 os R₁ h1 (gnsLocalRot3 os R₂ h2 ψ) :=
  Subtype.ext (congrArg (fun T => T ψ.1) (gnsRot3CLM_mul os h1 h2))

theorem gnsLocalRot3_adjoint
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R) (φ ψ : GNSLocalHilbert os) :
    inner ℂ (gnsLocalRot3 os R hR φ) ψ =
      inner ℂ φ (gnsLocalRot3 os R.transpose (isSO3_transpose hR) ψ) := by
  have h := (gnsLocalRot3 os R.transpose (isSO3_transpose hR)).inner_map_map
    (gnsLocalRot3 os R hR φ) ψ
  have hcancel : gnsLocalRot3 os R.transpose (isSO3_transpose hR) (gnsLocalRot3 os R hR φ) = φ :=
    (gnsLocalRot3 os R hR).left_inv φ
  rw [hcancel] at h; exact h.symm

theorem gnsLocalRot3_vacuum
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : IsSO3 R) :
    gnsLocalRot3 os R hR (gnsLocalVacuum os) = gnsLocalVacuum os := by
  apply Subtype.ext
  change gnsRot3CLM os R hR (gnsSingleState os (vacuumTestData G Curv)) =
    gnsSingleState os (vacuumTestData G Curv)
  rw [gnsRot3CLM_apply_single, rot3TestData_vacuum]

theorem gnsLocalRot3_comm_semigroup
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R) (t : ℝ) (ht : 0 ≤ t)
    (ψ : GNSLocalHilbert os) :
    gnsLocalRot3 os R hR (gnsLocalSemigroup os t ht ψ) =
      gnsLocalSemigroup os t ht (gnsLocalRot3 os R hR ψ) := by
  apply Subtype.ext
  have h_eq : (gnsRot3CLM os R hR).comp (gnsCompletedSemigroup os t ht) =
      (gnsCompletedSemigroup os t ht).comp (gnsRot3CLM os R hR) := by
    refine ContinuousLinearMap.ext fun y => ?_
    refine (gnsLinearToCompleted_denseRange os).induction_on y ?_ ?_
    · exact isClosed_eq
        ((gnsRot3CLM os R hR).comp (gnsCompletedSemigroup os t ht)).continuous
        ((gnsCompletedSemigroup os t ht).comp (gnsRot3CLM os R hR)).continuous
    · intro x
      refine Submodule.Quotient.induction_on _ x fun φ => ?_
      refine Finsupp.induction_linear φ (by simp) (fun u v hu hv => by
        simp only [Submodule.Quotient.mk_add, map_add] at hu hv ⊢; rw [hu, hv]) ?_
      intro f cf
      have h_smul : (Finsupp.single f cf : FormalPosTimeState G Curv) = cf • Finsupp.single f 1 := by simp
      rw [h_smul, Submodule.Quotient.mk_smul, map_smul, map_smul, map_smul]
      congr 1
      change gnsRot3CLM os R hR (gnsCompletedSemigroup os t ht (gnsSingleState os f)) =
        gnsCompletedSemigroup os t ht (gnsRot3CLM os R hR (gnsSingleState os f))
      rw [gnsCompletedSemigroup_apply_single, gnsRot3CLM_apply_single,
        gnsRot3CLM_apply_single, gnsCompletedSemigroup_apply_single,
        rot3TestData_comm_timeShift]
  exact congrArg (fun T => T ψ.1) h_eq

theorem gnsLocalRot3_intertwine_spatialTrans
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R) (a : Fin 3 → ℝ)
    (ψ : GNSLocalHilbert os) :
    gnsLocalRot3 os R hR (gnsLocalSpatialTrans os a ψ) =
      gnsLocalSpatialTrans os (R.mulVec a) (gnsLocalRot3 os R hR ψ) := by
  apply Subtype.ext
  have h_eq : (gnsRot3CLM os R hR).comp (gnsSpatialTransCLM os a) =
      (gnsSpatialTransCLM os (R.mulVec a)).comp (gnsRot3CLM os R hR) := by
    refine ContinuousLinearMap.ext fun y => ?_
    refine (gnsLinearToCompleted_denseRange os).induction_on y ?_ ?_
    · exact isClosed_eq
        ((gnsRot3CLM os R hR).comp (gnsSpatialTransCLM os a)).continuous
        ((gnsSpatialTransCLM os (R.mulVec a)).comp (gnsRot3CLM os R hR)).continuous
    · intro x
      refine Submodule.Quotient.induction_on _ x fun φ => ?_
      refine Finsupp.induction_linear φ (by simp) (fun u v hu hv => by
        simp only [Submodule.Quotient.mk_add, map_add] at hu hv ⊢; rw [hu, hv]) ?_
      intro f cf
      have h_smul : (Finsupp.single f cf : FormalPosTimeState G Curv) = cf • Finsupp.single f 1 := by simp
      rw [h_smul, Submodule.Quotient.mk_smul, map_smul, map_smul, map_smul]
      congr 1
      change gnsRot3CLM os R hR (gnsSpatialTransCLM os a (gnsSingleState os f)) =
        gnsSpatialTransCLM os (R.mulVec a) (gnsRot3CLM os R hR (gnsSingleState os f))
      rw [gnsSpatialTransCLM_apply_single, gnsRot3CLM_apply_single,
        gnsRot3CLM_apply_single, gnsSpatialTransCLM_apply_single,
        rot3TestData_intertwine_spatialShift]
  exact congrArg (fun T => T ψ.1) h_eq

theorem gnsLocalRot3_apply_single
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R)
    (n : ℕ) (ops : Fin n → Curv.Poly) (X : Fin n → EuclideanSpace4)
    (hX : StrictlyTimeOrderedPos X) :
    gnsLocalRot3 os R hR (gnsLocalSingleState os n ops X hX) =
      gnsLocalSingleState os n (fun i => Curv.transform (embedSO3 R) (ops i))
        (fun i => euclideanTransform (embedSO3 R) 0 (X i))
        (rot3TestData R (mkLocalTestData n ops X hX)).h_order := by
  apply Subtype.ext
  exact gnsRot3CLM_apply_single os R hR (mkLocalTestData n ops X hX)

/-- Generic slot-by-slot finite-sum expansion lemma for any multilinear map on `Fin n → α`. -/
theorem fin_multilinear_sum_expand
    {α β : Type*} [AddCommGroup α] [Module ℂ α] [AddCommGroup β] [Module ℂ β]
    {n : ℕ} (F : (Fin n → α) → β)
    (h_upd : ∀ (ops : Fin n → α) (i : Fin n) (c₁ c₂ : ℂ) (P₁ P₂ : α),
      F (Function.update ops i (c₁ • P₁ + c₂ • P₂)) =
        c₁ • F (Function.update ops i P₁) + c₂ • F (Function.update ops i P₂))
    {k : Fin n → ℕ} (c : (i : Fin n) → Fin (k i) → ℂ) (Q : (i : Fin n) → Fin (k i) → α) :
    F (fun i => ∑ j : Fin (k i), c i j • Q i j) =
      ∑ idx : (i : Fin n) → Fin (k i),
        (∏ i : Fin n, c i (idx i)) • F (fun i => Q i (idx i)) := by
  have h_zero : ∀ (ops : Fin n → α) (i : Fin n), F (Function.update ops i 0) = 0 := fun ops i => by
    have := h_upd ops i 0 0 0 0; simpa using this
  have h_add : ∀ (ops : Fin n → α) (i : Fin n) (P₁ P₂ : α),
      F (Function.update ops i (P₁ + P₂)) =
        F (Function.update ops i P₁) + F (Function.update ops i P₂) := fun ops i P₁ P₂ => by
    have := h_upd ops i 1 1 P₁ P₂; simpa using this
  have h_smul : ∀ (ops : Fin n → α) (i : Fin n) (a : ℂ) (P : α),
      F (Function.update ops i (a • P)) = a • F (Function.update ops i P) := fun ops i a P => by
    have := h_upd ops i a 0 P 0; simpa [h_zero] using this
  let M : MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => α) β :=
    { toFun := F
      map_update_add' := fun ops i P₁ P₂ => by convert h_add ops i P₁ P₂
      map_update_smul' := fun ops i a P => by convert h_smul ops i a P }
  exact ml_sum_pi n M c Q

private theorem gnsLocalSingleState_expand
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {n : ℕ} (k : Fin n → ℕ)
    (c : (i : Fin n) → Fin (k i) → ℂ)
    (Q : (i : Fin n) → Fin (k i) → Curv.Poly)
    (X' : Fin n → EuclideanSpace4) (hX' : StrictlyTimeOrderedPos X') :
    gnsLocalSingleState os n (fun i => ∑ j : Fin (k i), c i j • Q i j) X' hX' =
      ∑ idx : (i : Fin n) → Fin (k i),
        (∏ i : Fin n, c i (idx i)) •
          gnsLocalSingleState os n (fun i => Q i (idx i)) X' hX' :=
  fin_multilinear_sum_expand
    (fun f => gnsLocalSingleState os n f X' hX')
    (fun f i c₁ c₂ P₁ P₂ => gnsLocalSingleState_update_linear os n f i c₁ c₂ P₁ P₂ X' hX')
    c Q

/-- **Strong continuity of `SO(3)` rotations on `GNSLocalHilbert os`**, proved from
    `exists_poly_transform_rep`, `gnsLocalSingleState_update_linear`, and
    `gnsSingleState_local_continuousOn`. -/
theorem gnsLocalRot3_continuous
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : GNSLocalHilbert os) :
    Continuous (fun R : {M : Matrix (Fin 3) (Fin 3) ℝ // IsSO3 M} =>
      gnsLocalRot3 os R.1 R.2 ψ) := by
  have h_single : ∀ (n : ℕ) (ops : Fin n → Curv.Poly) (X : Fin n → EuclideanSpace4)
      (hX : StrictlyTimeOrderedPos X),
      Continuous (fun R : {M : Matrix (Fin 3) (Fin 3) ℝ // IsSO3 M} =>
        gnsLocalRot3 os R.1 R.2 (gnsLocalSingleState os n ops X hX)) := by
    intro n ops X hX
    choose k c Q hc hQ using fun i : Fin n => exists_poly_transform_rep Curv (ops i)
    have h_embed_cont : Continuous (fun R : {M : Matrix (Fin 3) (Fin 3) ℝ // IsSO3 M} =>
        embedSO3 R.1) :=
      continuous_pi fun μ => continuous_pi fun ν => by
        fin_cases μ <;> fin_cases ν <;> dsimp [embedSO3]
        all_goals first | exact continuous_const |
          exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
    let Xrot : {M : Matrix (Fin 3) (Fin 3) ℝ // IsSO3 M} → Fin n → EuclideanSpace4 :=
      fun R i => euclideanTransform (embedSO3 R.1) 0 (X i)
    have h_ord : ∀ (R : {M : Matrix (Fin 3) (Fin 3) ℝ // IsSO3 M}),
        StrictlyTimeOrderedPos (Xrot R) :=
      fun R => (rot3TestData R.1 (mkLocalTestData n ops X hX)).h_order
    have h_eq : (fun R : {M : Matrix (Fin 3) (Fin 3) ℝ // IsSO3 M} =>
        gnsLocalRot3 os R.1 R.2 (gnsLocalSingleState os n ops X hX)) =
        fun R => ∑ idx : (i : Fin n) → Fin (k i),
          (∏ i : Fin n, c i (idx i) (embedSO3 R.1)) •
            gnsLocalSingleState os n (fun i => Q i (idx i)) (Xrot R) (h_ord R) := by
      funext R
      rw [gnsLocalRot3_apply_single]
      have h_opsR : (fun i => Curv.transform (embedSO3 R.1) (ops i)) =
          fun i => ∑ j : Fin (k i), c i j (embedSO3 R.1) • Q i j :=
        funext fun i => hQ i (embedSO3 R.1) (embedSO3_orth R.2) (by rw [embedSO3_det, R.2.2])
      rw [h_opsR]
      exact gnsLocalSingleState_expand os k (fun i j => c i j (embedSO3 R.1)) Q (Xrot R) (h_ord R)
    rw [h_eq]
    refine cont_finset_sum Finset.univ _ fun idx _ => continuous_smul.comp (Continuous.prodMk ?_ ?_)
    · exact cont_finset_prod Finset.univ
        (fun i (R : {M : Matrix (Fin 3) (Fin 3) ℝ // IsSO3 M}) => c i (idx i) (embedSO3 R.1))
        fun i _ => (hc i (idx i)).comp h_embed_cont
    · rw [continuous_iff_continuousAt]; intro R₀
      let shift : {M : Matrix (Fin 3) (Fin 3) ℝ // IsSO3 M} →
          {Z : Fin n → EuclideanSpace4 // StrictlyTimeOrderedPos Z} :=
        fun R => ⟨Xrot R, h_ord R⟩
      have h_shift_cont : Continuous shift := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        have h_coord : Continuous (fun R : {M : Matrix (Fin 3) (Fin 3) ℝ // IsSO3 M} =>
            (embedSO3 R.1).mulVec (toCoords (X i))) :=
          continuous_pi fun μ => cont_finset_sum Finset.univ
            (fun ν (R : {M : Matrix (Fin 3) (Fin 3) ℝ // IsSO3 M}) =>
              embedSO3 R.1 μ ν * toCoords (X i) ν) fun ν _ =>
            ((continuous_apply ν).comp ((continuous_apply μ).comp h_embed_cont)).mul continuous_const
        exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp h_coord).congr fun R => by
          change ofCoords ((embedSO3 R.1).mulVec (toCoords (X i))) =
            euclideanTransform (embedSO3 R.1) 0 (X i)
          rw [euclideanTransform_zero_eq_ofCoords]
      have h_cont : Tendsto
          (fun Y : {Z : Fin n → EuclideanSpace4 // StrictlyTimeOrderedPos Z} =>
            gnsLocalSingleState os n (fun i => Q i (idx i)) Y.1 Y.2)
          (𝓝 (shift R₀))
          (𝓝 (gnsLocalSingleState os n (fun i => Q i (idx i)) (shift R₀).1 (shift R₀).2)) :=
        gnsSingleState_local_continuousOn os n (fun i => Q i (idx i)) (shift R₀).1 (shift R₀).2
      have h_comp : Tendsto
          (fun R : {M : Matrix (Fin 3) (Fin 3) ℝ // IsSO3 M} =>
            gnsLocalSingleState os n (fun i => Q i (idx i)) (shift R).1 (shift R).2)
          (𝓝 R₀)
          (𝓝 (gnsLocalSingleState os n (fun i => Q i (idx i)) (shift R₀).1 (shift R₀).2)) :=
        h_cont.comp h_shift_cont.continuousAt
      exact h_comp
  rw [continuous_iff_continuousAt]; intro R₀
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp ψ.2 (ε / 3) (by linarith)
  let y_loc : GNSLocalHilbert os := ⟨y, Submodule.le_topologicalClosure _ hy_mem⟩
  have hy_cont : Continuous (fun R : {M : Matrix (Fin 3) (Fin 3) ℝ // IsSO3 M} =>
      gnsLocalRot3 os R.1 R.2 y_loc) := by
    refine Submodule.span_induction
      (p := fun z hz => Continuous (fun R : {M : Matrix (Fin 3) (Fin 3) ℝ // IsSO3 M} =>
        gnsLocalRot3 os R.1 R.2 ⟨z, Submodule.le_topologicalClosure _ hz⟩)) ?_ ?_ ?_ ?_ hy_mem
    · rintro z ⟨f, hf, rfl⟩
      obtain ⟨P, hf_eq⟩ := local_time_ordered_eq f hf
      have h_eq : (⟨gnsSingleState os f, Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨f, hf, rfl⟩)⟩ : GNSLocalHilbert os) =
          gnsLocalSingleState os f.deg P f.X f.h_order := by
        apply Subtype.ext; dsimp [gnsLocalSingleState]; rw [← hf_eq]
      exact (h_single f.deg P f.X f.h_order).congr fun R => by congr 1; exact h_eq.symm
    · exact continuous_const.congr fun R => (map_zero _).symm
    · intro x₁ x₂ h₁ h₂ hc₁ hc₂
      exact (hc₁.add hc₂).congr fun R => (map_add _
        (⟨x₁, Submodule.le_topologicalClosure _ h₁⟩ : GNSLocalHilbert os)
        (⟨x₂, Submodule.le_topologicalClosure _ h₂⟩ : GNSLocalHilbert os)).symm
    · intro c x₁ h₁ hc₁
      exact (continuous_const.smul hc₁).congr fun R => (map_smul _ c
        (⟨x₁, Submodule.le_topologicalClosure _ h₁⟩ : GNSLocalHilbert os)).symm
  have h_ev : ∀ᶠ R in 𝓝 R₀,
      dist (gnsLocalRot3 os R.1 R.2 y_loc) (gnsLocalRot3 os R₀.1 R₀.2 y_loc) < ε / 3 :=
    Metric.tendsto_nhds.mp hy_cont.continuousAt (ε / 3) (by linarith)
  refine h_ev.mono fun R hR_y => ?_
  have h_y : ‖gnsLocalRot3 os R.1 R.2 y_loc - gnsLocalRot3 os R₀.1 R₀.2 y_loc‖ < ε / 3 := by
    rwa [← dist_eq_norm]
  have h_norm_sub : ‖ψ - y_loc‖ < ε / 3 := by
    change ‖ψ.1 - y‖ < ε / 3; rwa [← dist_eq_norm]
  calc dist (gnsLocalRot3 os R.1 R.2 ψ) (gnsLocalRot3 os R₀.1 R₀.2 ψ)
      = ‖(gnsLocalRot3 os R.1 R.2 (ψ - y_loc) +
          (gnsLocalRot3 os R.1 R.2 y_loc - gnsLocalRot3 os R₀.1 R₀.2 y_loc)) +
          gnsLocalRot3 os R₀.1 R₀.2 (y_loc - ψ)‖ := by
        rw [dist_eq_norm, map_sub, map_sub]; congr 1; abel
    _ ≤ ‖gnsLocalRot3 os R.1 R.2 (ψ - y_loc)‖ +
        ‖gnsLocalRot3 os R.1 R.2 y_loc - gnsLocalRot3 os R₀.1 R₀.2 y_loc‖ +
        ‖gnsLocalRot3 os R₀.1 R₀.2 (y_loc - ψ)‖ := by
      linarith [norm_add_le (gnsLocalRot3 os R.1 R.2 (ψ - y_loc) +
          (gnsLocalRot3 os R.1 R.2 y_loc - gnsLocalRot3 os R₀.1 R₀.2 y_loc))
          (gnsLocalRot3 os R₀.1 R₀.2 (y_loc - ψ)),
        norm_add_le (gnsLocalRot3 os R.1 R.2 (ψ - y_loc))
          (gnsLocalRot3 os R.1 R.2 y_loc - gnsLocalRot3 os R₀.1 R₀.2 y_loc)]
    _ = ‖ψ - y_loc‖ + ‖gnsLocalRot3 os R.1 R.2 y_loc - gnsLocalRot3 os R₀.1 R₀.2 y_loc‖ +
        ‖ψ - y_loc‖ := by
      rw [(gnsLocalRot3 os R.1 R.2).norm_map, (gnsLocalRot3 os R₀.1 R₀.2).norm_map, norm_sub_rev]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-! ============================================================================
    SECTION 3: SYMMETRIC ANGULAR MOMENTUM GENERATORS `J₁, J₂, J₃`
    ============================================================================ -/

/-- Counter-clockwise rotation in `SO(3)` around coordinate axis `k : Fin 3` by angle `θ`. -/
noncomputable def rotAxis (k : Fin 3) (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  match k with
  | ⟨0, _⟩ => ![![1, 0, 0], ![0, Real.cos θ, -Real.sin θ], ![0, Real.sin θ, Real.cos θ]]
  | ⟨1, _⟩ => ![![Real.cos θ, 0, Real.sin θ], ![0, 1, 0], ![-Real.sin θ, 0, Real.cos θ]]
  | ⟨2, _⟩ => ![![Real.cos θ, -Real.sin θ, 0], ![Real.sin θ, Real.cos θ, 0], ![0, 0, 1]]

theorem rotAxis_zero (k : Fin 3) : rotAxis k 0 = 1 := by
  fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [rotAxis])

theorem rotAxis_add (k : Fin 3) (θ₁ θ₂ : ℝ) :
    rotAxis k (θ₁ + θ₂) = rotAxis k θ₁ * rotAxis k θ₂ := by
  fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_three];
     dsimp [rotAxis];
     simp only [Real.cos_add, Real.sin_add, Fin.isValue, Matrix.cons_val_zero,
       Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons];
     ring))

theorem rotAxis_transpose (k : Fin 3) (θ : ℝ) :
    (rotAxis k θ).transpose = rotAxis k (-θ) := by
  ext i j
  change rotAxis k θ j i = rotAxis k (-θ) i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [rotAxis, Real.cos_neg, Real.sin_neg]

theorem rotAxis_mem_SO3 (k : Fin 3) (θ : ℝ) : IsSO3 (rotAxis k θ) := by
  refine ⟨by rw [rotAxis_transpose, ← rotAxis_add, neg_add_cancel, rotAxis_zero], ?_⟩
  fin_cases k
  · rw [Matrix.det_fin_three]; dsimp [rotAxis]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      one_mul, zero_mul, sub_zero, add_zero, neg_mul, sub_neg_eq_add]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  · rw [Matrix.det_fin_three]; dsimp [rotAxis]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      one_mul, mul_one, zero_mul, mul_zero, sub_zero, add_zero, neg_mul, mul_neg, sub_neg_eq_add]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  · rw [Matrix.det_fin_three]; dsimp [rotAxis]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      one_mul, mul_one, zero_mul, mul_zero, sub_zero, add_zero, neg_mul, mul_neg, sub_neg_eq_add]
    nlinarith [Real.sin_sq_add_cos_sq θ]

/-- 1-parameter rotation curve `θ ↦ V_rot3 (rotAxis k θ) ψ`. -/
noncomputable def gnsAngularMomCurve
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (k : Fin 3) (ψ : GNSLocalHilbert os) (θ : ℝ) : GNSLocalHilbert os :=
  gnsLocalRot3 os (rotAxis k θ) (rotAxis_mem_SO3 k θ) ψ

private theorem continuous_rotAxis (k : Fin 3) :
    Continuous (fun θ : ℝ => (⟨rotAxis k θ, rotAxis_mem_SO3 k θ⟩ :
      {M : Matrix (Fin 3) (Fin 3) ℝ // IsSO3 M})) :=
  Continuous.subtype_mk
    (continuous_pi fun i => continuous_pi fun j => by
      fin_cases k <;> fin_cases i <;> fin_cases j <;> dsimp [rotAxis]
      all_goals first | exact continuous_const | exact Real.continuous_cos |
        exact Real.continuous_sin | exact Real.continuous_sin.neg)
    (fun θ => rotAxis_mem_SO3 k θ)

theorem gnsAngularMomCurve_continuous
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (k : Fin 3) (ψ : GNSLocalHilbert os) :
    Continuous (gnsAngularMomCurve os k ψ) := by
  have h1 := gnsLocalRot3_continuous os ψ
  have h2 := continuous_rotAxis k
  exact continuous_def.mpr fun s hs => h2.isOpen_preimage _ (h1.isOpen_preimage s hs)

/-- Domain `Dom(J_k)` of the `k`-th angular momentum generator `d/dθ|_{0} V_rot3(rotAxis k θ) ψ = -i J_k ψ`. -/
def gnsAngularMomDom
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (k : Fin 3) : Submodule ℂ (GNSLocalHilbert os) where
  carrier := {ψ | ∃ Jψ : GNSLocalHilbert os,
    HasDerivAt (gnsAngularMomCurve os k ψ) (-Complex.I • Jψ) 0}
  zero_mem' := ⟨0, by
    have h : gnsAngularMomCurve os k 0 = fun _ => 0 := by ext θ; simp [gnsAngularMomCurve]
    rw [h, smul_zero]; exact hasDerivAt_const 0 0⟩
  add_mem' := by
    rintro φ ψ ⟨Jφ, hφ⟩ ⟨Jψ, hψ⟩
    refine ⟨Jφ + Jψ, ?_⟩
    have h : gnsAngularMomCurve os k (φ + ψ) =
        fun θ => gnsAngularMomCurve os k φ θ + gnsAngularMomCurve os k ψ θ := by
      ext θ; simp [gnsAngularMomCurve, map_add]
    rw [h, smul_add]; exact hφ.add hψ
  smul_mem' := by
    rintro c ψ ⟨Jψ, hψ⟩
    refine ⟨c • Jψ, ?_⟩
    have h : gnsAngularMomCurve os k (c • ψ) =
        fun θ => c • gnsAngularMomCurve os k ψ θ := by
      ext θ; simp [gnsAngularMomCurve, map_smul]
    rw [h, smul_comm]; exact hψ.const_smul c

theorem gnsAngularMom_deriv_unique
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {k : Fin 3} {ψ J₁ J₂ : GNSLocalHilbert os}
    (h₁ : HasDerivAt (gnsAngularMomCurve os k ψ) (-Complex.I • J₁) 0)
    (h₂ : HasDerivAt (gnsAngularMomCurve os k ψ) (-Complex.I • J₂) 0) :
    J₁ = J₂ := by
  have h := congrArg (fun v => Complex.I • v) (h₁.unique h₂)
  simpa [smul_smul, Complex.I_mul_I] using h

/-- The `k`-th angular momentum generator `J_k : Dom(J_k) →ₗ[ℂ] GNSLocalHilbert os`. -/
noncomputable def gnsAngularMom
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3) :
    gnsAngularMomDom os k →ₗ[ℂ] GNSLocalHilbert os where
  toFun ψ := Classical.choose ψ.2
  map_add' φ ψ := by
    have h : HasDerivAt (gnsAngularMomCurve os k (φ.1 + ψ.1))
        (-Complex.I • (Classical.choose φ.2 + Classical.choose ψ.2)) 0 := by
      have he : gnsAngularMomCurve os k (φ.1 + ψ.1) =
          fun θ => gnsAngularMomCurve os k φ.1 θ + gnsAngularMomCurve os k ψ.1 θ := by
        ext θ; simp [gnsAngularMomCurve, map_add]
      rw [he, smul_add]; exact (Classical.choose_spec φ.2).add (Classical.choose_spec ψ.2)
    exact gnsAngularMom_deriv_unique os (Classical.choose_spec (φ + ψ).2) h
  map_smul' c ψ := by
    have h : HasDerivAt (gnsAngularMomCurve os k (c • ψ.1))
        (-Complex.I • (c • Classical.choose ψ.2)) 0 := by
      have he : gnsAngularMomCurve os k (c • ψ.1) =
          fun θ => c • gnsAngularMomCurve os k ψ.1 θ := by
        ext θ; simp [gnsAngularMomCurve, map_smul]
      rw [he, smul_comm]; exact (Classical.choose_spec ψ.2).const_smul c
    exact gnsAngularMom_deriv_unique os (Classical.choose_spec (c • ψ).2) h

theorem gnsAngularMom_hasDerivAt
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3) (ψ : gnsAngularMomDom os k) :
    HasDerivAt (gnsAngularMomCurve os k ψ.1) (-Complex.I • gnsAngularMom os k ψ) 0 :=
  Classical.choose_spec ψ.2

theorem gnsLocalVacuum_mem_angularMomDom
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3) :
    gnsLocalVacuum os ∈ gnsAngularMomDom os k :=
  ⟨0, by
    have h : gnsAngularMomCurve os k (gnsLocalVacuum os) = fun _ => gnsLocalVacuum os := by
      ext θ; exact congrArg Subtype.val (gnsLocalRot3_vacuum os _ _)
    rw [h, smul_zero]; exact hasDerivAt_const 0 _⟩

theorem gnsAngularMom_vacuum
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3) :
    gnsAngularMom os k ⟨gnsLocalVacuum os, gnsLocalVacuum_mem_angularMomDom os k⟩ = 0 := by
  refine gnsAngularMom_deriv_unique os (gnsAngularMom_hasDerivAt os k _) ?_
  have h : gnsAngularMomCurve os k (gnsLocalVacuum os) = fun _ => gnsLocalVacuum os := by
    ext θ; exact congrArg Subtype.val (gnsLocalRot3_vacuum os _ _)
  rw [h, smul_zero]; exact hasDerivAt_const 0 _

/-- **Symmetry of `gnsAngularMom os k` on `Dom(J_k)`**: `⟪J_k φ, ψ⟫ = ⟪φ, J_k ψ⟫`. -/
private theorem gnsLocalRot3_congr
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ} (h : R₁ = R₂) (h1 : IsSO3 R₁) (h2 : IsSO3 R₂)
    (ψ : GNSLocalHilbert os) :
    gnsLocalRot3 os R₁ h1 ψ = gnsLocalRot3 os R₂ h2 ψ := by
  subst h; rfl

theorem gnsAngularMom_symmetric
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3)
    (φ ψ : gnsAngularMomDom os k) :
    inner ℂ (gnsAngularMom os k φ) ψ.1 = inner ℂ φ.1 (gnsAngularMom os k ψ) := by
  have hφ := gnsAngularMom_hasDerivAt os k φ
  have hψ := gnsAngularMom_hasDerivAt os k ψ
  let Lψ : GNSLocalHilbert os →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ ψ.1).restrictScalars ℝ)
  let Lφ : GNSLocalHilbert os →L[ℝ] ℂ := (innerSL ℂ φ.1).restrictScalars ℝ
  have h_lhs : HasDerivAt (fun θ : ℝ => Lψ (gnsAngularMomCurve os k φ.1 θ))
      (Lψ (-Complex.I • gnsAngularMom os k φ)) 0 :=
    Lψ.hasFDerivAt.comp_hasDerivAt 0 hφ
  have h_rhs : HasDerivAt (fun θ : ℝ => Lφ (gnsAngularMomCurve os k ψ.1 θ))
      (Lφ (-Complex.I • gnsAngularMom os k ψ)) 0 :=
    Lφ.hasFDerivAt.comp_hasDerivAt 0 hψ
  have h_neg : HasDerivAt (fun θ : ℝ => Lψ (gnsAngularMomCurve os k φ.1 (-θ)))
      (-Lψ (-Complex.I • gnsAngularMom os k φ)) 0 := by
    have h_l0 : HasDerivAt (fun θ : ℝ => Lψ (gnsAngularMomCurve os k φ.1 θ))
        (Lψ (-Complex.I • gnsAngularMom os k φ)) (-(0 : ℝ)) := by simpa using h_lhs
    have h := h_l0.scomp 0 (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using h
  have h_eq_fun : (fun θ : ℝ => Lφ (gnsAngularMomCurve os k ψ.1 θ)) =
      fun θ : ℝ => Lψ (gnsAngularMomCurve os k φ.1 (-θ)) := by
    funext θ
    change inner ℂ φ.1.1 (gnsLocalRot3 os (rotAxis k θ) (rotAxis_mem_SO3 k θ) ψ.1).1 =
      starRingEnd ℂ (inner ℂ ψ.1.1 (gnsLocalRot3 os (rotAxis k (-θ)) (rotAxis_mem_SO3 k (-θ)) φ.1).1)
    rw [inner_conj_symm]
    change inner ℂ φ.1 (gnsLocalRot3 os (rotAxis k θ) (rotAxis_mem_SO3 k θ) ψ.1) =
      inner ℂ (gnsLocalRot3 os (rotAxis k (-θ)) (rotAxis_mem_SO3 k (-θ)) φ.1) ψ.1
    rw [gnsLocalRot3_adjoint os (rotAxis_mem_SO3 k (-θ))]
    have htr : (rotAxis k (-θ)).transpose = rotAxis k θ := by rw [rotAxis_transpose, neg_neg]
    exact congrArg (inner ℂ φ.1)
      (gnsLocalRot3_congr os htr.symm (rotAxis_mem_SO3 k θ)
        (isSO3_transpose (rotAxis_mem_SO3 k (-θ))) ψ.1)
  rw [h_eq_fun] at h_rhs
  have heq := h_rhs.unique h_neg
  change inner ℂ φ.1.1 (-Complex.I • (gnsAngularMom os k ψ).1) =
    -(starRingEnd ℂ (inner ℂ ψ.1.1 (-Complex.I • (gnsAngularMom os k φ).1))) at heq
  rw [inner_smul_right, inner_smul_right, map_mul, map_neg, Complex.conj_I,
    neg_neg, inner_conj_symm] at heq
  have heq' : (-Complex.I) * inner ℂ φ.1.1 (gnsAngularMom os k ψ).1 =
      (-Complex.I) * inner ℂ (gnsAngularMom os k φ).1 ψ.1.1 := by
    simpa [neg_mul] using heq
  exact (mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) heq').symm

/-! ============================================================================
    SECTION 4: NON-COINCIDENT POSITIVE-TIME EMBEDDING `gnsLocalNonCoincState`
    ============================================================================ -/

/-- Non-coincident positive-time Euclidean configuration:
    `∀ i, 0 < X_i^0` and pairwise distinct points (allowing equal time slices,
    fixing the `StrictlyTimeOrderedPos` destruction by Euclidean wedge rotations!). -/
abbrev NonCoincidentPosTime {n : ℕ} (X : Fin n → EuclideanSpace4) : Prop :=
  (∀ i : Fin n, 0 < toCoords (X i) 0) ∧ (∀ i j : Fin n, i ≠ j → X i ≠ X j)

/-- Exact Hermitian-symmetrized OS pairing on `.localCurv` configurations, matching
    `sesqOSHerm os (single f 1) (single g 1)` identically! -/
noncomputable def sesqOSHermPair
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {n m : ℕ} (ops₁ : Fin n → Curv.Poly) (ops₂ : Fin m → Curv.Poly)
    (X : Fin n → EuclideanSpace4) (Y : Fin m → EuclideanSpace4) : ℂ :=
  (1 / 2 : ℂ) *
    (os.schwinger (n + m)
      (safeReflectConcatLabels (fun i => .localCurv (ops₁ i)) (fun j => .localCurv (ops₂ j)))
      (safeReflectConcatMixed X Y) +
     starRingEnd ℂ (os.schwinger (m + n)
      (safeReflectConcatLabels (fun j => .localCurv (ops₂ j)) (fun i => .localCurv (ops₁ i)))
      (safeReflectConcatMixed Y X)))

theorem sesqOSHermPair_self_re
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {n : ℕ} (ops : Fin n → Curv.Poly) (X : Fin n → EuclideanSpace4) :
    (sesqOSHermPair os ops ops X X).re =
      (os.schwinger (n + n)
        (safeReflectConcatLabels (fun i => .localCurv (ops i)) (fun j => .localCurv (ops j)))
        (safeReflectConcatMixed X X)).re := by
  unfold sesqOSHermPair
  have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [h12, Complex.re_ofReal_mul, Complex.add_re, Complex.conj_re]; ring

theorem safeReflectConcatMixed_noncoinc
    {n m : ℕ} {X : Fin n → EuclideanSpace4} {Y : Fin m → EuclideanSpace4}
    (hX : NonCoincidentPosTime X) (hY : NonCoincidentPosTime Y) :
    ∀ i j : Fin (n + m), i ≠ j →
      safeReflectConcatMixed X Y i ≠ safeReflectConcatMixed X Y j := by
  intro i j hij heq
  unfold safeReflectConcatMixed at heq
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp only [dite_eq_left hi, dite_eq_left hj] at heq
    have h_eq : X ⟨n - 1 - i.val, by omega⟩ = X ⟨n - 1 - j.val, by omega⟩ := by
      have := congrArg timeReflect heq
      have h_inv : ∀ x : EuclideanSpace4, timeReflect (timeReflect x) = x := fun x => by
        ext μ; fin_cases μ <;> simp [timeReflect, vec4, ofCoords, toCoords]
      rwa [h_inv, h_inv] at this
    have h_ne : (⟨n - 1 - i.val, by omega⟩ : Fin n) ≠ ⟨n - 1 - j.val, by omega⟩ := by
      intro h; apply hij; ext; have := congrArg Fin.val h; dsimp at this; omega
    exact hX.2 _ _ h_ne h_eq
  · simp only [dite_eq_left hi, dite_eq_right hj] at heq
    have ht := congrArg (fun v => toCoords v 0) heq
    have htr : toCoords (timeReflect (X ⟨n - 1 - i.val, by omega⟩)) 0 =
        -toCoords (X ⟨n - 1 - i.val, by omega⟩) 0 := rfl
    rw [htr] at ht
    linarith [hX.1 ⟨n - 1 - i.val, by omega⟩, hY.1 ⟨j.val - n, by omega⟩]
  · simp only [dite_eq_right hi, dite_eq_left hj] at heq
    have ht := congrArg (fun v => toCoords v 0) heq
    have htr : toCoords (timeReflect (X ⟨n - 1 - j.val, by omega⟩)) 0 =
        -toCoords (X ⟨n - 1 - j.val, by omega⟩) 0 := rfl
    rw [htr] at ht
    linarith [hY.1 ⟨i.val - n, by omega⟩, hX.1 ⟨n - 1 - j.val, by omega⟩]
  · simp only [dite_eq_right hi, dite_eq_right hj] at heq
    have h_ne : (⟨i.val - n, by omega⟩ : Fin m) ≠ ⟨j.val - n, by omega⟩ := by
      intro h; apply hij; ext; have := congrArg Fin.val h; dsimp at this; omega
    exact hY.2 _ _ h_ne heq

private def revFin {n : ℕ} (i : Fin n) : Fin n :=
  ⟨n - 1 - i.val, by have := i.isLt; omega⟩

@[simp] private theorem revFin_revFin {n : ℕ} (i : Fin n) : revFin (revFin i) = i :=
  Fin.ext (by dsimp [revFin]; have := i.isLt; omega)

private def osBlockPerm {n m : ℕ} (σ₁ : Equiv.Perm (Fin n)) (σ₂ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (n + m)) where
  toFun k :=
    if h : k.val < n then
      Fin.castAdd m (revFin (σ₁ (revFin ⟨k.val, h⟩)))
    else
      Fin.natAdd n (σ₂ ⟨k.val - n, by have := k.isLt; omega⟩)
  invFun k :=
    if h : k.val < n then
      Fin.castAdd m (revFin (σ₁.symm (revFin ⟨k.val, h⟩)))
    else
      Fin.natAdd n (σ₂.symm ⟨k.val - n, by have := k.isLt; omega⟩)
  left_inv k := by
    by_cases h : k.val < n
    · simp only [dite_eq_left h, Fin.val_castAdd, Fin.is_lt, dite_true, Fin.eta,
        revFin_revFin, Equiv.symm_apply_apply]
      ext; simp [Fin.val_castAdd]
    · have hk : ¬ n + (σ₂ ⟨k.val - n, by have := k.isLt; omega⟩).val < n := by omega
      simp only [dite_eq_right h, Fin.val_natAdd, dite_eq_right hk]
      ext; simp only [Fin.val_natAdd, Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
      omega
  right_inv k := by
    by_cases h : k.val < n
    · simp only [dite_eq_left h, Fin.val_castAdd, Fin.is_lt, dite_true, Fin.eta,
        revFin_revFin, Equiv.apply_symm_apply]
      ext; simp [Fin.val_castAdd]
    · have hk : ¬ n + (σ₂.symm ⟨k.val - n, by have := k.isLt; omega⟩).val < n := by omega
      simp only [dite_eq_right h, Fin.val_natAdd, dite_eq_right hk]
      ext; simp only [Fin.val_natAdd, Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
      omega

theorem schwinger_safeReflectConcat_perm
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {n m : ℕ}
    (ops₁ : Fin n → Curv.Poly) (ops₂ : Fin m → Curv.Poly)
    (Y₁ : Fin n → EuclideanSpace4) (Y₂ : Fin m → EuclideanSpace4)
    (hY₁ : NonCoincidentPosTime Y₁) (hY₂ : NonCoincidentPosTime Y₂)
    (σ₁ : Equiv.Perm (Fin n)) (σ₂ : Equiv.Perm (Fin m)) :
    os.schwinger (n + m)
      (safeReflectConcatLabels (fun i => .localCurv (ops₁ (σ₁ i))) (fun j => .localCurv (ops₂ (σ₂ j))))
      (safeReflectConcatMixed Y₁ Y₂) =
    os.schwinger (n + m)
      (safeReflectConcatLabels (fun i => .localCurv (ops₁ i)) (fun j => .localCurv (ops₂ j)))
      (safeReflectConcatMixed (Y₁ ∘ σ₁.symm) (Y₂ ∘ σ₂.symm)) := by
  let τ := osBlockPerm σ₁.symm σ₂.symm
  have h_ops : safeReflectConcatLabels (fun i => .localCurv (ops₁ (σ₁ i))) (fun j => .localCurv (ops₂ (σ₂ j))) ∘ τ =
      safeReflectConcatLabels (fun i => .localCurv (ops₁ i)) (fun j => .localCurv (ops₂ j)) := by
    ext k; dsimp only [Function.comp_def, τ, osBlockPerm, Equiv.coe_fn_mk, safeReflectConcatLabels]
    by_cases h : k.val < n
    · simp only [dite_eq_left h, Fin.val_castAdd, Fin.is_lt, dite_true]
      have hidx : (⟨n - 1 - (revFin (σ₁.symm (revFin ⟨k.val, h⟩))).val, by
          have := (revFin (σ₁.symm (revFin ⟨k.val, h⟩))).isLt; omega⟩ : Fin n) =
          σ₁.symm (revFin ⟨k.val, h⟩) := revFin_revFin _
      rw [hidx, Equiv.apply_symm_apply]; rfl
    · have hk : ¬ n + (σ₂.symm ⟨k.val - n, by have := k.isLt; omega⟩).val < n := by omega
      simp only [dite_eq_right h, Fin.val_natAdd, dite_eq_right hk,
        Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
  have h_pts : safeReflectConcatMixed Y₁ Y₂ ∘ τ =
      safeReflectConcatMixed (Y₁ ∘ σ₁.symm) (Y₂ ∘ σ₂.symm) := by
    ext k; dsimp only [Function.comp_def, τ, osBlockPerm, Equiv.coe_fn_mk, safeReflectConcatMixed]
    by_cases h : k.val < n
    · simp only [dite_eq_left h, Fin.val_castAdd, Fin.is_lt, dite_true]
      have hidx : (⟨n - 1 - (revFin (σ₁.symm (revFin ⟨k.val, h⟩))).val, by
          have := (revFin (σ₁.symm (revFin ⟨k.val, h⟩))).isLt; omega⟩ : Fin n) =
          σ₁.symm (revFin ⟨k.val, h⟩) := revFin_revFin _
      rw [hidx]; rfl
    · have hk : ¬ n + (σ₂.symm ⟨k.val - n, by have := k.isLt; omega⟩).val < n := by omega
      simp only [dite_eq_right h, Fin.val_natAdd, dite_eq_right hk,
        Nat.add_sub_cancel_left, Fin.eta]
  rw [← h_ops, ← h_pts]
  exact (os.os3_permutation_symmetry (n + m) τ _ _
    (safeReflectConcatMixed_pairwise_ne hY₁.1 hY₂.1 hY₁.2 hY₂.2)).symm

theorem sesqOSHermPair_perm
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {n m : ℕ} (ops₁ : Fin n → Curv.Poly) (ops₂ : Fin m → Curv.Poly)
    (Y₁ : Fin n → EuclideanSpace4) (Y₂ : Fin m → EuclideanSpace4)
    (hY₁ : NonCoincidentPosTime Y₁) (hY₂ : NonCoincidentPosTime Y₂)
    (σ₁ : Equiv.Perm (Fin n)) (σ₂ : Equiv.Perm (Fin m)) :
    sesqOSHermPair os (ops₁ ∘ σ₁) (ops₂ ∘ σ₂) Y₁ Y₂ =
      sesqOSHermPair os ops₁ ops₂ (Y₁ ∘ σ₁.symm) (Y₂ ∘ σ₂.symm) := by
  unfold sesqOSHermPair
  change (1 / 2 : ℂ) * (os.schwinger (n + m)
      (safeReflectConcatLabels (fun i => .localCurv (ops₁ (σ₁ i))) (fun j => .localCurv (ops₂ (σ₂ j))))
      (safeReflectConcatMixed Y₁ Y₂) +
    starRingEnd ℂ (os.schwinger (m + n)
      (safeReflectConcatLabels (fun j => .localCurv (ops₂ (σ₂ j))) (fun i => .localCurv (ops₁ (σ₁ i))))
      (safeReflectConcatMixed Y₂ Y₁))) = _
  rw [schwinger_safeReflectConcat_perm os ops₁ ops₂ Y₁ Y₂ hY₁ hY₂ σ₁ σ₂,
      schwinger_safeReflectConcat_perm os ops₂ ops₁ Y₂ Y₁ hY₂ hY₁ σ₂ σ₁]

theorem inner_gnsLocalSingleState_eq
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {n m : ℕ} (ops₁ : Fin n → Curv.Poly) (ops₂ : Fin m → Curv.Poly)
    (X : Fin n → EuclideanSpace4) (Y : Fin m → EuclideanSpace4)
    (hX : StrictlyTimeOrderedPos X) (hY : StrictlyTimeOrderedPos Y) :
    inner ℂ (gnsLocalSingleState os n ops₁ X hX) (gnsLocalSingleState os m ops₂ Y hY) =
      sesqOSHermPair os ops₁ ops₂ X Y := by
  change inner ℂ (gnsSingleState os (mkLocalTestData n ops₁ X hX))
    (gnsSingleState os (mkLocalTestData m ops₂ Y hY)) = _
  unfold gnsSingleState
  rw [(gnsLinearToCompleted os).inner_map_map]
  change sesqOSHerm os (Finsupp.single _ 1) (Finsupp.single _ 1) = _
  unfold sesqOSHerm
  rw [sesqOSLinear_single_single, sesqOSLinear_single_single]
  simp [sesqOSHermPair, sesqOS, osSesquilinearForm, mkLocalTestData]

theorem inner_gnsLocalSingleState_perm
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {n m : ℕ} (ops₁ : Fin n → Curv.Poly) (ops₂ : Fin m → Curv.Poly)
    (Y₁ : Fin n → EuclideanSpace4) (Y₂ : Fin m → EuclideanSpace4)
    (hY₁ : StrictlyTimeOrderedPos Y₁) (hY₂ : StrictlyTimeOrderedPos Y₂)
    (σ₁ : Equiv.Perm (Fin n)) (σ₂ : Equiv.Perm (Fin m)) :
    inner ℂ (gnsLocalSingleState os n (ops₁ ∘ σ₁) Y₁ hY₁)
      (gnsLocalSingleState os m (ops₂ ∘ σ₂) Y₂ hY₂) =
      sesqOSHermPair os ops₁ ops₂ (Y₁ ∘ σ₁.symm) (Y₂ ∘ σ₂.symm) := by
  rw [inner_gnsLocalSingleState_eq,
    sesqOSHermPair_perm os ops₁ ops₂ Y₁ Y₂
      ⟨hY₁.1, strictlyTimeOrderedPos_pairwise_ne hY₁⟩
      ⟨hY₂.1, strictlyTimeOrderedPos_pairwise_ne hY₂⟩]

private theorem sesqOSHermPair_continuousWithinAt
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {n m : ℕ} (ops₁ : Fin n → Curv.Poly) (ops₂ : Fin m → Curv.Poly)
    {X : Fin n → EuclideanSpace4} {Y : Fin m → EuclideanSpace4}
    (hX : NonCoincidentPosTime X) (hY : NonCoincidentPosTime Y) :
    Tendsto (fun p : (Fin n → EuclideanSpace4) × (Fin m → EuclideanSpace4) =>
      sesqOSHermPair os ops₁ ops₂ p.1 p.2)
      (𝓝 (X, Y)) (𝓝 (sesqOSHermPair os ops₁ ops₂ X Y)) := by
  let ops₁₂ := safeReflectConcatLabels
    (fun i : Fin n => (ObservableLabel.localCurv (ops₁ i) : ObservableLabel G Curv))
    (fun j : Fin m => .localCurv (ops₂ j))
  let ops₂₁ := safeReflectConcatLabels
    (fun j : Fin m => (ObservableLabel.localCurv (ops₂ j) : ObservableLabel G Curv))
    (fun i : Fin n => .localCurv (ops₁ i))
  have h1 : Tendsto (fun p : (Fin n → EuclideanSpace4) × (Fin m → EuclideanSpace4) =>
      os.schwinger (n + m) ops₁₂ (safeReflectConcatMixed p.1 p.2))
      (𝓝 (X, Y)) (𝓝 (os.schwinger (n + m) ops₁₂ (safeReflectConcatMixed X Y))) :=
    (os.schwinger_continuousOn (n + m) ops₁₂ _ (safeReflectConcatMixed_noncoinc hX hY)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_safeReflectConcatMixed.tendsto (X, Y))
        (isOpen_safeReflectConcat_noncoinc.mem_nhds (safeReflectConcatMixed_noncoinc hX hY)))
  have hswap : Tendsto (Prod.swap : (Fin n → EuclideanSpace4) × (Fin m → EuclideanSpace4) →
      (Fin m → EuclideanSpace4) × (Fin n → EuclideanSpace4)) (𝓝 (X, Y)) (𝓝 (Y, X)) :=
    continuous_swap.tendsto (X, Y)
  have h2_base : Tendsto (fun q : (Fin m → EuclideanSpace4) × (Fin n → EuclideanSpace4) =>
      os.schwinger (m + n) ops₂₁ (safeReflectConcatMixed q.1 q.2))
      (𝓝 (Y, X)) (𝓝 (os.schwinger (m + n) ops₂₁ (safeReflectConcatMixed Y X))) :=
    (os.schwinger_continuousOn (m + n) ops₂₁ _ (safeReflectConcatMixed_noncoinc hY hX)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_safeReflectConcatMixed.tendsto (Y, X))
        (isOpen_safeReflectConcat_noncoinc.mem_nhds (safeReflectConcatMixed_noncoinc hY hX)))
  have h2 := (Complex.continuous_conj.tendsto _).comp (h2_base.comp hswap)
  exact tendsto_const_nhds.mul (h1.add h2)

/-- Finite-avoidance time perturbation: for any `X` with positive times and any `δ > 0`,
    there exist `σ` and a `StrictlyTimeOrderedPos` configuration `Y` with `‖Y (σ⁻¹ i) - X i‖ ≤ δ`. -/
theorem exists_time_ordered_approx {n : ℕ} (X : Fin n → EuclideanSpace4)
    (hpos : ∀ i : Fin n, 0 < toCoords (X i) 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (σ : Equiv.Perm (Fin n)) (Y : Fin n → EuclideanSpace4),
      StrictlyTimeOrderedPos Y ∧
      ∀ i : Fin n, ‖Y (σ.symm i) - X i‖ ≤ δ := by
  let bad : Finset ℝ :=
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2).image
      fun p => (toCoords (X p.2) 0 - toCoords (X p.1) 0) / ((p.1.val : ℝ) - p.2.val)
  let r : ℝ := δ / (n + 1 : ℝ)
  have hr : 0 < r := div_pos hδ (by positivity)
  obtain ⟨ε, hε_mem, hε_not_bad⟩ := ((Set.Ioo_infinite hr).diff bad.finite_toSet).nonempty
  have hε_pos : 0 < ε := hε_mem.1
  have hε_lt : ε < r := hε_mem.2
  let e0 : EuclideanSpace4 := vec4 1 0 0 0
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [e0, vec4, ofCoords, Fin.sum_univ_four]
  let Z : Fin n → EuclideanSpace4 := fun i => X i + ((i.val : ℝ) * ε) • e0
  have hZ_time : ∀ i : Fin n, toCoords (Z i) 0 = toCoords (X i) 0 + (i.val : ℝ) * ε := fun i => by
    change toCoords (X i) 0 + (i.val : ℝ) * ε * 1 = _; ring
  have hZ_pos : ∀ i : Fin n, 0 < toCoords (Z i) 0 := fun i => by
    rw [hZ_time i]; linarith [hpos i, mul_nonneg (Nat.cast_nonneg i.val) hε_pos.le]
  have hZ_inj : Function.Injective (fun i : Fin n => toCoords (Z i) 0) := by
    intro i j hij; dsimp only at hij; by_contra hne
    rw [hZ_time i, hZ_time j] at hij
    have hdiff_ne : (i.val : ℝ) - j.val ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast fun h => hne (Fin.ext h))
    have hε_eq : ε = (toCoords (X j) 0 - toCoords (X i) 0) / ((i.val : ℝ) - j.val) := by
      field_simp [hdiff_ne]; linarith
    apply hε_not_bad
    simp only [Finset.mem_coe, bad, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(i, j), hne, hε_eq.symm⟩
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n => toCoords (Z i) 0)
  have h_smono : StrictMono (fun i : Fin n => toCoords (Z (σ i)) 0) :=
    (Tuple.monotone_sort _).strictMono_of_injective (hZ_inj.comp σ.injective)
  refine ⟨σ, fun i => Z (σ i), ⟨fun i => hZ_pos (σ i), h_smono⟩, fun i => ?_⟩
  change ‖Z (σ (σ.symm i)) - X i‖ ≤ δ
  rw [Equiv.apply_symm_apply]
  change ‖(X i + ((i.val : ℝ) * ε) • e0) - X i‖ ≤ δ
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he0_norm, mul_one,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg i.val) hε_pos.le)]
  have hi_le : (i.val : ℝ) ≤ (n + 1 : ℝ) := by
    have : i.val < n := i.isLt; exact_mod_cast (by omega : i.val ≤ n + 1)
  calc (i.val : ℝ) * ε ≤ (n + 1 : ℝ) * r :=
        mul_le_mul hi_le hε_lt.le hε_pos.le (by positivity)
    _ = δ := by dsimp [r]; field_simp

private theorem nonCoinc_approx_cauchy
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {n : ℕ} (ops : Fin n → Curv.Poly) (X : Fin n → EuclideanSpace4)
    (hX : NonCoincidentPosTime X)
    (σ : ℕ → Equiv.Perm (Fin n)) (Y : ℕ → Fin n → EuclideanSpace4)
    (hY : ∀ k, StrictlyTimeOrderedPos (Y k))
    (hZ_lim : Tendsto (fun k => Y k ∘ (σ k).symm) atTop (𝓝 X)) :
    CauchySeq (fun k => gnsLocalSingleState os n (ops ∘ σ k) (Y k) (hY k)) := by
  let u : ℕ → GNSLocalHilbert os := fun k => gnsLocalSingleState os n (ops ∘ σ k) (Y k) (hY k)
  let Z : ℕ → Fin n → EuclideanSpace4 := fun k => Y k ∘ (σ k).symm
  let L := (sesqOSHermPair os ops ops X X).re
  have h_re_lim : Tendsto (fun p : (Fin n → EuclideanSpace4) × (Fin n → EuclideanSpace4) =>
      (sesqOSHermPair os ops ops p.1 p.2).re) (𝓝 (X, X)) (𝓝 L) :=
    (Complex.continuous_re.tendsto _).comp (sesqOSHermPair_continuousWithinAt os ops ops hX hX)
  rw [Metric.cauchySeq_iff]; intro ε hε
  have h_nbhd : ∀ᶠ p : (Fin n → EuclideanSpace4) × (Fin n → EuclideanSpace4) in 𝓝 (X, X),
      |(sesqOSHermPair os ops ops p.1 p.2).re - L| < ε ^ 2 / 4 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp h_re_lim (ε ^ 2 / 4) (by positivity)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at h_nbhd
  obtain ⟨pa, hpa, pb, hpb, hprod⟩ := h_nbhd
  obtain ⟨N₁, hN₁⟩ := (hZ_lim.eventually hpa).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := (hZ_lim.eventually hpb).exists_forall_of_atTop
  refine ⟨max N₁ N₂, fun a ha b hb => ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖u a - u b‖ ^ 2 < ε ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right,
      inner_sub_right]
    have h_aa : inner ℂ (u a) (u a) = sesqOSHermPair os ops ops (Z a) (Z a) :=
      inner_gnsLocalSingleState_perm os ops ops (Y a) (Y a) (hY a) (hY a) (σ a) (σ a)
    have h_ab : inner ℂ (u a) (u b) = sesqOSHermPair os ops ops (Z a) (Z b) :=
      inner_gnsLocalSingleState_perm os ops ops (Y a) (Y b) (hY a) (hY b) (σ a) (σ b)
    have h_ba : inner ℂ (u b) (u a) = sesqOSHermPair os ops ops (Z b) (Z a) :=
      inner_gnsLocalSingleState_perm os ops ops (Y b) (Y a) (hY b) (hY a) (σ b) (σ a)
    have h_bb : inner ℂ (u b) (u b) = sesqOSHermPair os ops ops (Z b) (Z b) :=
      inner_gnsLocalSingleState_perm os ops ops (Y b) (Y b) (hY b) (hY b) (σ b) (σ b)
    rw [h_aa, h_ab, h_ba, h_bb]
    change ((sesqOSHermPair os ops ops (Z a) (Z a) - sesqOSHermPair os ops ops (Z a) (Z b)) -
      (sesqOSHermPair os ops ops (Z b) (Z a) - sesqOSHermPair os ops ops (Z b) (Z b))).re < ε ^ 2
    simp only [Complex.sub_re]
    have h1 := abs_lt.mp (hprod (hN₁ a (le_trans (le_max_left _ _) ha)) (hN₂ a (le_trans (le_max_right _ _) ha)))
    have h2 := abs_lt.mp (hprod (hN₁ a (le_trans (le_max_left _ _) ha)) (hN₂ b (le_trans (le_max_right _ _) hb)))
    have h3 := abs_lt.mp (hprod (hN₁ b (le_trans (le_max_left _ _) hb)) (hN₂ a (le_trans (le_max_right _ _) ha)))
    have h4 := abs_lt.mp (hprod (hN₁ b (le_trans (le_max_left _ _) hb)) (hN₂ b (le_trans (le_max_right _ _) hb)))
    linarith
  nlinarith [norm_nonneg (u a - u b)]

private theorem tendsto_inner_left_completed
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u : ℕ → H} {ψ v : H} (hu : Tendsto u atTop (𝓝 ψ)) :
    Tendsto (fun k => inner ℂ (u k) v) atTop (𝓝 (inner ℂ ψ v)) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  by_cases hv0 : ‖v‖ = 0
  · refine ⟨0, fun k _ => ?_⟩
    simp [norm_eq_zero.mp hv0, hε]
  · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    obtain ⟨N, hN⟩ := hu (ε / ‖v‖) (div_pos hε hvpos)
    refine ⟨N, fun k hk => ?_⟩
    rw [Complex.dist_eq, ← inner_sub_left]
    calc ‖inner ℂ (u k - ψ) v‖
        ≤ ‖u k - ψ‖ * ‖v‖ := norm_inner_le_norm _ _
      _ = dist (u k) ψ * ‖v‖ := by rw [dist_eq_norm]
      _ < (ε / ‖v‖) * ‖v‖ := mul_lt_mul_of_pos_right (hN k hk) hvpos
      _ = ε := div_mul_cancel₀ ε hv0

private theorem tendsto_subtype_val_metric
    {α : Type*} [PseudoMetricSpace α] {p : α → Prop}
    {u : ℕ → Subtype p} {ψ : Subtype p}
    (hu : Tendsto u atTop (𝓝 ψ)) :
    Tendsto (fun k => (u k).val) atTop (𝓝 ψ.val) :=
  (continuous_subtype_val.tendsto ψ).comp hu

private theorem nonCoinc_approx_rhs
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {n m : ℕ} (ops₁ : Fin n → Curv.Poly) (ops₂ : Fin m → Curv.Poly)
    (X : Fin n → EuclideanSpace4) (hX : NonCoincidentPosTime X)
    (Y₂ : Fin m → EuclideanSpace4) (hY₂ : StrictlyTimeOrderedPos Y₂)
    (Z : ℕ → Fin n → EuclideanSpace4) (hZ_lim : Tendsto Z atTop (𝓝 X)) :
    Tendsto (fun k => sesqOSHermPair os ops₁ ops₂ (Z k) Y₂)
      atTop (𝓝 (sesqOSHermPair os ops₁ ops₂ X Y₂)) := by
  have hY₂_nc : NonCoincidentPosTime Y₂ :=
    ⟨hY₂.1, fun i j hij heq => hij (hY₂.2.injective (congrArg (fun v => toCoords v 0) heq))⟩
  have hc := sesqOSHermPair_continuousWithinAt os ops₁ ops₂ hX hY₂_nc
  rw [Metric.tendsto_atTop]; intro ε hε
  have h_nbhd : ∀ᶠ p : (Fin n → EuclideanSpace4) × (Fin m → EuclideanSpace4) in 𝓝 (X, Y₂),
      dist (sesqOSHermPair os ops₁ ops₂ p.1 p.2) (sesqOSHermPair os ops₁ ops₂ X Y₂) < ε :=
    Metric.tendsto_nhds.mp hc ε hε
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at h_nbhd
  obtain ⟨pa, hpa, pb, hpb, hprod⟩ := h_nbhd
  obtain ⟨N, hN⟩ := (hZ_lim.eventually hpa).exists_forall_of_atTop
  exact ⟨N, fun k hk => hprod (hN k hk) (mem_of_mem_nhds hpb)⟩

private theorem nonCoinc_approx_limit_inner
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {n m : ℕ} (ops₁ : Fin n → Curv.Poly) (ops₂ : Fin m → Curv.Poly)
    (X : Fin n → EuclideanSpace4) (hX : NonCoincidentPosTime X)
    (Y₂ : Fin m → EuclideanSpace4) (hY₂ : StrictlyTimeOrderedPos Y₂)
    (σ : ℕ → Equiv.Perm (Fin n)) (Y : ℕ → Fin n → EuclideanSpace4)
    (hY : ∀ k, StrictlyTimeOrderedPos (Y k))
    (hZ_lim : Tendsto (fun k => Y k ∘ (σ k).symm) atTop (𝓝 X))
    (ψ : GNSLocalHilbert os)
    (hψ : Tendsto (fun k => gnsLocalSingleState os n (ops₁ ∘ σ k) (Y k) (hY k)) atTop (𝓝 ψ)) :
    inner ℂ ψ (gnsLocalSingleState os m ops₂ Y₂ hY₂) =
      sesqOSHermPair os ops₁ ops₂ X Y₂ := by
  have h_lhs := tendsto_inner_left_completed (v := gnsLocalSingleState os m ops₂ Y₂ hY₂) hψ
  have h_rhs := nonCoinc_approx_rhs os ops₁ ops₂ X hX Y₂ hY₂ (fun k => Y k ∘ (σ k).symm) hZ_lim
  have h_eq : ∀ k,
      inner ℂ (gnsLocalSingleState os n (ops₁ ∘ σ k) (Y k) (hY k))
        (gnsLocalSingleState os m ops₂ Y₂ hY₂) =
      sesqOSHermPair os ops₁ ops₂ (Y k ∘ (σ k).symm) Y₂ :=
    fun k => inner_gnsLocalSingleState_perm os ops₁ ops₂ (Y k) Y₂ (hY k) hY₂ (σ k) 1
  exact tendsto_nhds_unique (h_lhs.congr h_eq) h_rhs

private theorem exists_approx_seq_tendsto
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {n : ℕ} (ops : Fin n → Curv.Poly) (X : Fin n → EuclideanSpace4)
    (hX : NonCoincidentPosTime X) :
    ∃ (u : ℕ → GNSLocalHilbert os) (Z : ℕ → Fin n → EuclideanSpace4) (ψ : GNSLocalHilbert os),
      Tendsto Z atTop (𝓝 X) ∧
      Tendsto u atTop (𝓝 ψ) ∧
      (∀ (m : ℕ) (ops₂ : Fin m → Curv.Poly) (Y : Fin m → EuclideanSpace4)
         (hY : StrictlyTimeOrderedPos Y),
         inner ℂ ψ (gnsLocalSingleState os m ops₂ Y hY) =
           sesqOSHermPair os ops ops₂ X Y) := by
  have h_ex : ∀ k : ℕ, ∃ (σ : Equiv.Perm (Fin n)) (Y : Fin n → EuclideanSpace4),
      StrictlyTimeOrderedPos Y ∧ ∀ i, ‖Y (σ.symm i) - X i‖ ≤ 1 / (k + 1 : ℝ) :=
    fun k => exists_time_ordered_approx X hX.1 (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ))
  let σ : ℕ → Equiv.Perm (Fin n) := fun k => (h_ex k).choose
  let Y : ℕ → Fin n → EuclideanSpace4 := fun k => (h_ex k).choose_spec.choose
  have hY : ∀ k, StrictlyTimeOrderedPos (Y k) := fun k => (h_ex k).choose_spec.choose_spec.1
  have hdist : ∀ k i, ‖Y k ((σ k).symm i) - X i‖ ≤ 1 / (k + 1 : ℝ) :=
    fun k => (h_ex k).choose_spec.choose_spec.2
  have hZ_lim : Tendsto (fun k => Y k ∘ (σ k).symm) atTop (𝓝 X) := by
    rw [tendsto_pi_nhds]; intro i; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm]
    have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have h1 : 1 / (k + 1 : ℝ) < ε := by
      have hlt : 1 / ε < (k + 1 : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ k + 1))
      exact (div_lt_iff₀ hk_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hlt)
    exact lt_of_le_of_lt (hdist k i) h1
  have h_cauchy := nonCoinc_approx_cauchy os ops X hX σ Y hY hZ_lim
  obtain ⟨ψ, hψ⟩ := cauchySeq_tendsto_of_complete h_cauchy
  exact ⟨fun k => gnsLocalSingleState os n (ops ∘ σ k) (Y k) (hY k),
    fun k => Y k ∘ (σ k).symm, ψ, hZ_lim, hψ,
    fun m ops₂ Y₂ hY₂ =>
      nonCoinc_approx_limit_inner os ops ops₂ X hX Y₂ hY₂ σ Y hY hZ_lim ψ hψ⟩

/-- Canonical embedding of any `NonCoincidentPosTime` `.localCurv` configuration into
    `GNSLocalHilbert os` (independent of time ordering!). -/
noncomputable def gnsLocalNonCoincState
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (n : ℕ) (ops : Fin n → Curv.Poly) (X : Fin n → EuclideanSpace4)
    (hX : NonCoincidentPosTime X) : GNSLocalHilbert os :=
  (exists_approx_seq_tendsto os ops X hX).choose_spec.choose_spec.choose

theorem inner_gnsLocalNonCoincState_single
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {n m : ℕ} (ops₁ : Fin n → Curv.Poly) (ops₂ : Fin m → Curv.Poly)
    (X : Fin n → EuclideanSpace4) (Y : Fin m → EuclideanSpace4)
    (hX : NonCoincidentPosTime X) (hY : StrictlyTimeOrderedPos Y) :
    inner ℂ (gnsLocalNonCoincState os n ops₁ X hX) (gnsLocalSingleState os m ops₂ Y hY) =
      sesqOSHermPair os ops₁ ops₂ X Y :=
  (exists_approx_seq_tendsto os ops₁ X hX).choose_spec.choose_spec.choose_spec.2.2 m ops₂ Y hY

theorem gnsLocalHilbert_ext_single
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {φ ψ : GNSLocalHilbert os}
    (h : ∀ (m : ℕ) (ops : Fin m → Curv.Poly) (Y : Fin m → EuclideanSpace4)
      (hY : StrictlyTimeOrderedPos Y),
      inner ℂ φ (gnsLocalSingleState os m ops Y hY) =
      inner ℂ ψ (gnsLocalSingleState os m ops Y hY)) :
    φ = ψ := by
  suffices hz : inner ℂ (φ - ψ) (φ - ψ) = 0 by
    exact sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℂ).mp hz)
  have h_pre : (gnsLocalPreSubmodule os : Set (GNSCompletedHilbert os)) ⊆
      {x | inner ℂ (φ - ψ).1 x = 0} := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y ⟨f, hf, rfl⟩
      obtain ⟨P, hf_eq⟩ := local_time_ordered_eq f hf
      have h_eq : gnsSingleState os f = (gnsLocalSingleState os f.deg P f.X f.h_order).1 := by
        dsimp [gnsLocalSingleState]; rw [← hf_eq]
      rw [h_eq]
      change inner ℂ (φ - ψ) (gnsLocalSingleState os f.deg P f.X f.h_order) = 0
      rw [inner_sub_left, h f.deg P f.X f.h_order, sub_self]
    · exact inner_zero_right _
    · intro x₁ x₂ _ _ h1 h2; change inner ℂ (φ - ψ).1 (x₁ + x₂) = 0; rw [inner_add_right, h1, h2, add_zero]
    · intro c x₁ _ h1; change inner ℂ (φ - ψ).1 (c • x₁) = 0; rw [inner_smul_right, h1, mul_zero]
  exact closure_minimal h_pre (isClosed_eq ((innerSL ℂ (φ - ψ).1).continuous) continuous_const) (φ - ψ).2

theorem gnsLocalNonCoincState_eq_single
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {n : ℕ} (ops : Fin n → Curv.Poly) (X : Fin n → EuclideanSpace4)
    (hX : StrictlyTimeOrderedPos X) :
    gnsLocalNonCoincState os n ops X
      ⟨hX.1, fun i j hij heq => hij (hX.2.injective (congrArg (fun v => toCoords v 0) heq))⟩ =
    gnsLocalSingleState os n ops X hX := by
  refine gnsLocalHilbert_ext_single os fun m ops₂ Y hY => ?_
  rw [inner_gnsLocalNonCoincState_single, inner_gnsLocalSingleState_eq]

/-- **Exact Hermitian-symmetrized OS Gram inner product between arbitrary `NonCoincidentPosTime` states**. -/
theorem inner_gnsLocalNonCoincState_eq'
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {n m : ℕ} (ops₁ : Fin n → Curv.Poly) (ops₂ : Fin m → Curv.Poly)
    (X : Fin n → EuclideanSpace4) (Y : Fin m → EuclideanSpace4)
    (hX : NonCoincidentPosTime X) (hY : NonCoincidentPosTime Y) :
    inner ℂ (gnsLocalNonCoincState os n ops₁ X hX) (gnsLocalNonCoincState os m ops₂ Y hY) =
      sesqOSHermPair os ops₁ ops₂ X Y := by
  choose σ₁ Xk hXk hdist₁ using fun k : ℕ =>
    exists_time_ordered_approx X hX.1 (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ))
  choose σ₂ Yk hYk hdist₂ using fun k : ℕ =>
    exists_time_ordered_approx Y hY.1 (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ))
  let u₁ : ℕ → GNSLocalHilbert os := fun k => gnsLocalSingleState os n (ops₁ ∘ σ₁ k) (Xk k) (hXk k)
  let u₂ : ℕ → GNSLocalHilbert os := fun k => gnsLocalSingleState os m (ops₂ ∘ σ₂ k) (Yk k) (hYk k)
  let Z₁ : ℕ → Fin n → EuclideanSpace4 := fun k => Xk k ∘ (σ₁ k).symm
  let Z₂ : ℕ → Fin m → EuclideanSpace4 := fun k => Yk k ∘ (σ₂ k).symm
  have hlim_aux : ∀ {d : ℕ} (A : Fin d → EuclideanSpace4) (B : ℕ → Fin d → EuclideanSpace4),
      (∀ k i, ‖B k i - A i‖ ≤ 1 / (k + 1 : ℝ)) → Tendsto B atTop (𝓝 A) := by
    intro d A B hB; rw [tendsto_pi_nhds]; intro i; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm]
    have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have h1 : 1 / (k + 1 : ℝ) < ε := by
      have hlt : 1 / ε < (k + 1 : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ k + 1))
      exact (div_lt_iff₀ hk_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hlt)
    exact lt_of_le_of_lt (hB k i) h1
  have hZ₁ : Tendsto Z₁ atTop (𝓝 X) := hlim_aux X Z₁ hdist₁
  have hZ₂ : Tendsto Z₂ atTop (𝓝 Y) := hlim_aux Y Z₂ hdist₂
  have h_cauchy : ∀ {d : ℕ} (ops : Fin d → Curv.Poly) (A : Fin d → EuclideanSpace4)
      (hA : NonCoincidentPosTime A) (u : ℕ → GNSLocalHilbert os) (Z : ℕ → Fin d → EuclideanSpace4),
      Tendsto Z atTop (𝓝 A) →
      (∀ a b, inner ℂ (u a) (u b) = sesqOSHermPair os ops ops (Z a) (Z b)) →
      CauchySeq u := by
    intro d ops A hA u Z hZ h_ip
    rw [Metric.cauchySeq_iff]; intro ε hε
    let L := (sesqOSHermPair os ops ops A A).re
    have h_re_lim := (Complex.continuous_re.tendsto _).comp
      (sesqOSHermPair_continuousWithinAt os ops ops hA hA)
    have h_nbhd : ∀ᶠ p : (Fin d → EuclideanSpace4) × (Fin d → EuclideanSpace4) in 𝓝 (A, A),
        |(sesqOSHermPair os ops ops p.1 p.2).re - L| < ε ^ 2 / 4 := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp h_re_lim (ε ^ 2 / 4) (by positivity)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at h_nbhd
    obtain ⟨pa, hpa, pb, hpb, hprod⟩ := h_nbhd
    obtain ⟨N₁, hN₁⟩ := (hZ.eventually hpa).exists_forall_of_atTop
    obtain ⟨N₂, hN₂⟩ := (hZ.eventually hpb).exists_forall_of_atTop
    refine ⟨max N₁ N₂, fun a ha b hb => ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖u a - u b‖ ^ 2 < ε ^ 2 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right,
        inner_sub_right, h_ip, h_ip, h_ip, h_ip]
      change ((sesqOSHermPair os ops ops (Z a) (Z a) - sesqOSHermPair os ops ops (Z a) (Z b)) -
        (sesqOSHermPair os ops ops (Z b) (Z a) - sesqOSHermPair os ops ops (Z b) (Z b))).re < ε ^ 2
      simp only [Complex.sub_re]
      have h1 := abs_lt.mp (hprod (hN₁ a (le_trans (le_max_left _ _) ha)) (hN₂ a (le_trans (le_max_right _ _) ha)))
      have h2 := abs_lt.mp (hprod (hN₁ a (le_trans (le_max_left _ _) ha)) (hN₂ b (le_trans (le_max_right _ _) hb)))
      have h3 := abs_lt.mp (hprod (hN₁ b (le_trans (le_max_left _ _) hb)) (hN₂ a (le_trans (le_max_right _ _) ha)))
      have h4 := abs_lt.mp (hprod (hN₁ b (le_trans (le_max_left _ _) hb)) (hN₂ b (le_trans (le_max_right _ _) hb)))
      linarith
    nlinarith [norm_nonneg (u a - u b)]
  obtain ⟨w₁, hw₁⟩ := cauchySeq_tendsto_of_complete
    (h_cauchy ops₁ X hX u₁ Z₁ hZ₁ fun a b => inner_gnsLocalSingleState_perm os ops₁ ops₁ (Xk a) (Xk b) (hXk a) (hXk b) (σ₁ a) (σ₁ b))
  obtain ⟨w₂, hw₂⟩ := cauchySeq_tendsto_of_complete
    (h_cauchy ops₂ Y hY u₂ Z₂ hZ₂ fun a b => inner_gnsLocalSingleState_perm os ops₂ ops₂ (Yk a) (Yk b) (hYk a) (hYk b) (σ₂ a) (σ₂ b))
  have hw₁_eq : w₁ = gnsLocalNonCoincState os n ops₁ X hX := by
    refine gnsLocalHilbert_ext_single os fun l ops₃ W hW => ?_
    have hW_nc : NonCoincidentPosTime W :=
      ⟨hW.1, fun i j hij heq => hij (hW.2.injective (congrArg (fun v => toCoords v 0) heq))⟩
    have hl := Tendsto.inner (𝕜 := ℂ) hw₁ (tendsto_const_nhds (x := gnsLocalSingleState os l ops₃ W hW))
    have hr := (sesqOSHermPair_continuousWithinAt os ops₁ ops₃ hX hW_nc).comp
      (hZ₁.prodMk_nhds tendsto_const_nhds)
    have heq : (fun k => inner ℂ (u₁ k) (gnsLocalSingleState os l ops₃ W hW)) =
        fun k => sesqOSHermPair os ops₁ ops₃ (Z₁ k) W := funext fun k => by
      have h := inner_gnsLocalSingleState_perm os ops₁ ops₃ (Xk k) W (hXk k) hW (σ₁ k) 1
      exact h
    rw [heq] at hl
    rw [tendsto_nhds_unique hl hr, inner_gnsLocalNonCoincState_single]
  have hw₂_eq : w₂ = gnsLocalNonCoincState os m ops₂ Y hY := by
    refine gnsLocalHilbert_ext_single os fun l ops₃ W hW => ?_
    have hW_nc : NonCoincidentPosTime W :=
      ⟨hW.1, fun i j hij heq => hij (hW.2.injective (congrArg (fun v => toCoords v 0) heq))⟩
    have hl := Tendsto.inner (𝕜 := ℂ) hw₂ (tendsto_const_nhds (x := gnsLocalSingleState os l ops₃ W hW))
    have hr := (sesqOSHermPair_continuousWithinAt os ops₂ ops₃ hY hW_nc).comp
      (hZ₂.prodMk_nhds tendsto_const_nhds)
    have heq : (fun k => inner ℂ (u₂ k) (gnsLocalSingleState os l ops₃ W hW)) =
        fun k => sesqOSHermPair os ops₂ ops₃ (Z₂ k) W := funext fun k => by
      have h := inner_gnsLocalSingleState_perm os ops₂ ops₃ (Yk k) W (hYk k) hW (σ₂ k) 1
      exact h
    rw [heq] at hl
    rw [tendsto_nhds_unique hl hr, inner_gnsLocalNonCoincState_single]
  rw [← hw₁_eq, ← hw₂_eq]
  have hl := Tendsto.inner (𝕜 := ℂ) hw₁ hw₂
  have hr := (sesqOSHermPair_continuousWithinAt os ops₁ ops₂ hX hY).comp (hZ₁.prodMk_nhds hZ₂)
  have heq : (fun k => inner ℂ (u₁ k) (u₂ k)) = fun k => sesqOSHermPair os ops₁ ops₂ (Z₁ k) (Z₂ k) :=
    funext fun k => inner_gnsLocalSingleState_perm os ops₁ ops₂ (Xk k) (Yk k) (hXk k) (hYk k) (σ₁ k) (σ₂ k)
  rw [heq] at hl
  exact tendsto_nhds_unique hl hr

/-- Permutation invariance of `gnsLocalNonCoincState`. -/
theorem gnsLocalNonCoincState_perm
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {n : ℕ} (ops : Fin n → Curv.Poly) (X : Fin n → EuclideanSpace4)
    (hX : NonCoincidentPosTime X) (σ : Equiv.Perm (Fin n)) :
    gnsLocalNonCoincState os n (ops ∘ σ) (X ∘ σ)
      ⟨fun i => hX.1 (σ i), fun i j hij heq => hX.2 (σ i) (σ j) (fun h => hij (σ.injective h)) heq⟩ =
    gnsLocalNonCoincState os n ops X hX := by
  refine gnsLocalHilbert_ext_single os fun m ops₂ Y hY => ?_
  rw [inner_gnsLocalNonCoincState_single, inner_gnsLocalNonCoincState_single]
  have h := sesqOSHermPair_perm os ops ops₂ (X ∘ σ) Y
    ⟨fun i => hX.1 (σ i), fun i j hij heq => hX.2 (σ i) (σ j) (fun h => hij (σ.injective h)) heq⟩
    ⟨hY.1, strictlyTimeOrderedPos_pairwise_ne hY⟩ σ 1
  have h_cancel : (X ∘ σ) ∘ σ.symm = X := by ext i; simp
  have h_cancel2 : Y ∘ (1 : Equiv.Perm (Fin m)).symm = Y := rfl
  simpa [h_cancel, h_cancel2] using h

/-- `ℂ`-multilinearity of `gnsLocalNonCoincState` in every `.localCurv` slot. -/
theorem gnsLocalNonCoincState_update_linear
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (n : ℕ) (ops : Fin n → Curv.Poly) (i : Fin n)
    (c₁ c₂ : ℂ) (P₁ P₂ : Curv.Poly)
    (X : Fin n → EuclideanSpace4) (hX : NonCoincidentPosTime X) :
    gnsLocalNonCoincState os n (Function.update ops i (c₁ • P₁ + c₂ • P₂)) X hX =
      c₁ • gnsLocalNonCoincState os n (Function.update ops i P₁) X hX +
      c₂ • gnsLocalNonCoincState os n (Function.update ops i P₂) X hX := by
  refine gnsLocalHilbert_ext_single os fun m ops₂ Y hY => ?_
  have h_sl_loc : ∀ (c : ℂ) (x y : GNSLocalHilbert os),
      inner ℂ (c • x) y = starRingEnd ℂ c * inner ℂ x y := fun c x y => inner_smul_left x.1 y.1 c
  rw [inner_add_left, h_sl_loc, h_sl_loc,
    inner_gnsLocalNonCoincState_single, inner_gnsLocalNonCoincState_single,
    inner_gnsLocalNonCoincState_single]
  unfold sesqOSHermPair
  -- Term 1: left slot `k₁ = n - 1 - i`
  let k₁ : Fin (n + m) := ⟨n - 1 - i.val, by omega⟩
  let base₁ : Fin (n + m) → ObservableLabel G Curv :=
    safeReflectConcatLabels (fun j => .localCurv (ops j)) (fun j => .localCurv (ops₂ j))
  have h_upd₁ : ∀ Q : Curv.Poly,
      safeReflectConcatLabels (fun j => .localCurv (Function.update ops i Q j))
        (fun j => .localCurv (ops₂ j)) =
      Function.update base₁ k₁ (.localCurv (Curv.conj Q)) := by
    intro Q; ext l; by_cases hl : l.val < n
    · by_cases hlk : l = k₁
      · subst hlk
        have hidx : (⟨n - 1 - k₁.val, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [k₁]; omega)
        simp [safeReflectConcatLabels, hl, hidx, ObservableLabel.conj]
      · have hidx_ne : (⟨n - 1 - l.val, by omega⟩ : Fin n) ≠ i := by
          intro h; apply hlk; ext; have := congrArg Fin.val h; dsimp [k₁] at *; omega
        simp [safeReflectConcatLabels, base₁, hl, hlk, hidx_ne]
    · have hlk : l ≠ k₁ := by intro h; have := congrArg Fin.val h; dsimp [k₁] at this; omega
      simp [safeReflectConcatLabels, base₁, hl, hlk]
  have h_t1 : os.schwinger (n + m)
      (safeReflectConcatLabels (fun j => .localCurv (Function.update ops i (c₁ • P₁ + c₂ • P₂) j))
        (fun j => .localCurv (ops₂ j))) (safeReflectConcatMixed X Y) =
      starRingEnd ℂ c₁ * os.schwinger (n + m)
        (safeReflectConcatLabels (fun j => .localCurv (Function.update ops i P₁ j))
          (fun j => .localCurv (ops₂ j))) (safeReflectConcatMixed X Y) +
      starRingEnd ℂ c₂ * os.schwinger (n + m)
        (safeReflectConcatLabels (fun j => .localCurv (Function.update ops i P₂ j))
          (fun j => .localCurv (ops₂ j))) (safeReflectConcatMixed X Y) := by
    rw [h_upd₁ (c₁ • P₁ + c₂ • P₂), h_upd₁ P₁, h_upd₁ P₂,
      Curv.conj_add, Curv.conj_smul, Curv.conj_smul]
    exact os.schwinger_local_linear (n + m) base₁ k₁ (starRingEnd ℂ c₁) (starRingEnd ℂ c₂)
      (Curv.conj P₁) (Curv.conj P₂) (safeReflectConcatMixed X Y)
      (safeReflectConcatMixed_pairwise_ne hX.1 hY.1 hX.2
        (strictlyTimeOrderedPos_pairwise_ne hY))
  -- Term 2: right slot `k₂ = m + i`
  let k₂ : Fin (m + n) := ⟨m + i.val, by omega⟩
  let base₂ : Fin (m + n) → ObservableLabel G Curv :=
    safeReflectConcatLabels (fun j => .localCurv (ops₂ j)) (fun j => .localCurv (ops j))
  have h_upd₂ : ∀ Q : Curv.Poly,
      safeReflectConcatLabels (fun j => .localCurv (ops₂ j))
        (fun j => .localCurv (Function.update ops i Q j)) =
      Function.update base₂ k₂ (.localCurv Q) := by
    intro Q; ext l; by_cases hl : l.val < m
    · have hlk : l ≠ k₂ := by intro h; have := congrArg Fin.val h; dsimp [k₂] at this; omega
      simp [safeReflectConcatLabels, base₂, hl, hlk]
    · by_cases hlk : l = k₂
      · subst hlk
        have hidx : (⟨k₂.val - m, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [k₂]; omega)
        simp [safeReflectConcatLabels, hl, hidx]
      · have hidx_ne : (⟨l.val - m, by omega⟩ : Fin n) ≠ i := by
          intro h; apply hlk; ext; have := congrArg Fin.val h; dsimp [k₂] at *; omega
        simp [safeReflectConcatLabels, base₂, hl, hlk, hidx_ne]
  have h_t2 : os.schwinger (m + n)
      (safeReflectConcatLabels (fun j => .localCurv (ops₂ j))
        (fun j => .localCurv (Function.update ops i (c₁ • P₁ + c₂ • P₂) j))) (safeReflectConcatMixed Y X) =
      c₁ * os.schwinger (m + n)
        (safeReflectConcatLabels (fun j => .localCurv (ops₂ j))
          (fun j => .localCurv (Function.update ops i P₁ j))) (safeReflectConcatMixed Y X) +
      c₂ * os.schwinger (m + n)
        (safeReflectConcatLabels (fun j => .localCurv (ops₂ j))
          (fun j => .localCurv (Function.update ops i P₂ j))) (safeReflectConcatMixed Y X) := by
    rw [h_upd₂ (c₁ • P₁ + c₂ • P₂), h_upd₂ P₁, h_upd₂ P₂]
    exact os.schwinger_local_linear (m + n) base₂ k₂ c₁ c₂ P₁ P₂ (safeReflectConcatMixed Y X)
      (safeReflectConcatMixed_pairwise_ne hY.1 hX.1
        (strictlyTimeOrderedPos_pairwise_ne hY) hX.2)
  rw [h_t1, h_t2, map_add, map_mul, map_mul]
  ring

/-- Continuity of `X ↦ gnsLocalNonCoincState os n ops X` on `NonCoincidentPosTime`. -/
theorem gnsLocalNonCoincState_continuousOn
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (n : ℕ) (ops : Fin n → Curv.Poly) :
    ∀ X (hX : NonCoincidentPosTime X),
      Tendsto (fun Y : {Z : Fin n → EuclideanSpace4 // NonCoincidentPosTime Z} =>
        gnsLocalNonCoincState os n ops Y.1 Y.2)
        (𝓝 ⟨X, hX⟩)
        (𝓝 (gnsLocalNonCoincState os n ops X hX)) := by
  intro X hX
  have h_re := (Complex.continuous_re.tendsto _).comp
    (sesqOSHermPair_continuousWithinAt os ops ops hX hX)
  have h_pair : ∀ (g : {Z : Fin n → EuclideanSpace4 // NonCoincidentPosTime Z} →
      (Fin n → EuclideanSpace4) × (Fin n → EuclideanSpace4)),
      Continuous g → g ⟨X, hX⟩ = (X, X) →
      Tendsto (fun Y => (sesqOSHermPair os ops ops (g Y).1 (g Y).2).re)
        (𝓝 ⟨X, hX⟩) (𝓝 (sesqOSHermPair os ops ops X X).re) := fun g hg hg0 =>
    h_re.comp (by simpa [hg0] using hg.tendsto ⟨X, hX⟩)
  have h1 := h_pair (fun Y => (Y.1, Y.1)) (continuous_subtype_val.prodMk continuous_subtype_val) rfl
  have h2 := h_pair (fun Y => (Y.1, X)) (continuous_subtype_val.prodMk continuous_const) rfl
  have h3 := h_pair (fun Y => (X, Y.1)) (continuous_const.prodMk continuous_subtype_val) rfl
  have h_sq : Tendsto (fun Y : {Z : Fin n → EuclideanSpace4 // NonCoincidentPosTime Z} =>
      ‖gnsLocalNonCoincState os n ops Y.1 Y.2 - gnsLocalNonCoincState os n ops X hX‖ ^ 2)
      (𝓝 ⟨X, hX⟩) (𝓝 0) := by
    have h_eq : (fun Y : {Z : Fin n → EuclideanSpace4 // NonCoincidentPosTime Z} =>
        ‖gnsLocalNonCoincState os n ops Y.1 Y.2 - gnsLocalNonCoincState os n ops X hX‖ ^ 2) =
        fun Y =>
          ((sesqOSHermPair os ops ops Y.1 Y.1).re - (sesqOSHermPair os ops ops Y.1 X).re) -
          ((sesqOSHermPair os ops ops X Y.1).re - (sesqOSHermPair os ops ops X X).re) := by
      funext Y
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right,
        inner_sub_right, inner_gnsLocalNonCoincState_eq', inner_gnsLocalNonCoincState_eq',
        inner_gnsLocalNonCoincState_eq', inner_gnsLocalNonCoincState_eq']
      change ((sesqOSHermPair os ops ops Y.1 Y.1 - sesqOSHermPair os ops ops Y.1 X) -
        (sesqOSHermPair os ops ops X Y.1 - sesqOSHermPair os ops ops X X)).re = _
      simp only [Complex.sub_re]
    rw [h_eq]
    have h_lim := (h1.sub h2).sub (h3.sub (tendsto_const_nhds (x := (sesqOSHermPair os ops ops X X).re)))
    simpa only [sub_self] using h_lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_sqrt := (Real.continuous_sqrt.tendsto 0).comp h_sq
  rw [Real.sqrt_zero] at h_sqrt
  exact h_sqrt.congr fun Y => Real.sqrt_sq (norm_nonneg _)

/-- Helper: `sesqOSHermPair` invariance under a pair of `SO(4)` + translation transforms. -/
private theorem sesqOSHermPair_euclid_eq
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {n m : ℕ} (ops₁ ops₁' : Fin n → Curv.Poly) (ops₂ ops₂' : Fin m → Curv.Poly)
    (X X' : Fin n → EuclideanSpace4) (Y Y' : Fin m → EuclideanSpace4)
    (h1 : os.schwinger (n + m)
      (safeReflectConcatLabels (fun i => .localCurv (ops₁ i)) (fun j => .localCurv (ops₂ j)))
      (safeReflectConcatMixed X Y) =
      os.schwinger (n + m)
      (safeReflectConcatLabels (fun i => .localCurv (ops₁' i)) (fun j => .localCurv (ops₂' j)))
      (safeReflectConcatMixed X' Y'))
    (h2 : os.schwinger (m + n)
      (safeReflectConcatLabels (fun j => .localCurv (ops₂ j)) (fun i => .localCurv (ops₁ i)))
      (safeReflectConcatMixed Y X) =
      os.schwinger (m + n)
      (safeReflectConcatLabels (fun j => .localCurv (ops₂' j)) (fun i => .localCurv (ops₁' i)))
      (safeReflectConcatMixed Y' X')) :
    sesqOSHermPair os ops₁ ops₂ X Y = sesqOSHermPair os ops₁' ops₂' X' Y' := by
  unfold sesqOSHermPair; rw [h1, h2]

private theorem schwinger_timeShift_eq
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (t : ℝ) {n m : ℕ} (ops₁ : Fin n → Curv.Poly) (ops₂ : Fin m → Curv.Poly)
    (X : Fin n → EuclideanSpace4) (Y : Fin m → EuclideanSpace4)
    (hX : NonCoincidentPosTime (euclideanShift t 0 X)) (hY : NonCoincidentPosTime Y) :
    os.schwinger (n + m)
      (safeReflectConcatLabels (fun i => .localCurv (ops₁ i)) (fun j => .localCurv (ops₂ j)))
      (safeReflectConcatMixed X (euclideanShift t 0 Y)) =
    os.schwinger (n + m)
      (safeReflectConcatLabels (fun i => .localCurv (ops₁ i)) (fun j => .localCurv (ops₂ j)))
      (safeReflectConcatMixed (euclideanShift t 0 X) Y) := by
  have h_inv := os.os1_euclidean_invariance (n + m)
    (safeReflectConcatLabels (fun i => .localCurv (ops₁ i)) (fun j => .localCurv (ops₂ j)))
    1 (vec4 t 0 0 0) (safeReflectConcatMixed (euclideanShift t 0 X) Y)
    (by simp) Matrix.det_one
    (safeReflectConcatMixed_pairwise_ne hX.1 hY.1 hX.2 hY.2)
  have h_op :
      (fun k => match safeReflectConcatLabels (fun i => .localCurv (ops₁ i)) (fun j => .localCurv (ops₂ j)) k with
        | .localCurv P => .localCurv (Curv.transform 1 P)
        | .wilsonChar chi => .wilsonChar chi) =
      safeReflectConcatLabels (fun i => .localCurv (ops₁ i)) (fun j => .localCurv (ops₂ j)) := by
    funext k
    cases safeReflectConcatLabels (fun i => .localCurv (ops₁ i)) (fun j => .localCurv (ops₂ j)) k with
    | localCurv P => simp [Curv.transform_id]
    | wilsonChar chi => rfl
  have h_pt : (fun k => euclideanTransform 1 (vec4 t 0 0 0)
      (safeReflectConcatMixed (euclideanShift t 0 X) Y k)) =
      safeReflectConcatMixed X (euclideanShift t 0 Y) := by
    funext k; apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective; funext μ
    unfold safeReflectConcatMixed; split_ifs with hk
    · fin_cases μ <;>
        (simp [euclideanTransform, Matrix.one_mulVec, timeReflect, euclideanShift,
          vec4, ofCoords, toCoords]; try ring)
    · fin_cases μ <;>
        (simp [euclideanTransform, Matrix.one_mulVec, euclideanShift,
          vec4, ofCoords, toCoords]; try ring)
  exact (congrArg₂ (os.schwinger (n + m)) h_op.symm h_pt.symm).trans h_inv

/-- `gnsLocalSemigroup` acting on any `NonCoincidentPosTime` state. -/
theorem gnsLocalSemigroup_apply_nonCoinc
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (t : ℝ) (ht : 0 ≤ t) {n : ℕ} (ops : Fin n → Curv.Poly)
    (X : Fin n → EuclideanSpace4) (hX : NonCoincidentPosTime X) :
    gnsLocalSemigroup os t ht (gnsLocalNonCoincState os n ops X hX) =
      gnsLocalNonCoincState os n ops (euclideanShift t 0 X)
        ⟨fun i => by change 0 < toCoords (X i) 0 + t; linarith [hX.1 i],
         fun i j hij heq => hX.2 i j hij (by
           apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective; funext μ
           have hμ : toCoords (euclideanShift t 0 X i) μ = toCoords (euclideanShift t 0 X j) μ :=
             congrArg (fun v => toCoords v μ) heq
           have h0 := congrArg (fun v => toCoords v 0) heq
           have h1 := congrArg (fun v => toCoords v 1) heq
           have h2 := congrArg (fun v => toCoords v 2) heq
           have h3 := congrArg (fun v => toCoords v 3) heq
           clear hμ
           fin_cases μ
           · change (X i).ofLp 0 = (X j).ofLp 0
             simp only [euclideanShift, vec4, ofCoords, toCoords] at h0; exact add_right_cancel h0
           · change (X i).ofLp 1 = (X j).ofLp 1
             simp only [euclideanShift, vec4, ofCoords, toCoords] at h1; exact add_right_cancel h1
           · change (X i).ofLp 2 = (X j).ofLp 2
             simp only [euclideanShift, vec4, ofCoords, toCoords] at h2; exact add_right_cancel h2
           · change (X i).ofLp 3 = (X j).ofLp 3
             simp only [euclideanShift, vec4, ofCoords, toCoords] at h3; exact add_right_cancel h3)⟩ := by
  refine gnsLocalHilbert_ext_single os fun m ops₂ Y hY => ?_
  rw [gnsLocalSemigroup_inner_symm os t ht]
  have h_sh : gnsLocalSemigroup os t ht (gnsLocalSingleState os m ops₂ Y hY) =
      gnsLocalSingleState os m ops₂ (euclideanShift t 0 Y)
        (shiftPositiveTimeTestData t ht (mkLocalTestData m ops₂ Y hY)).h_order :=
    Subtype.ext (gnsCompletedSemigroup_apply_single os t ht _)
  rw [h_sh]
  erw [inner_gnsLocalNonCoincState_single, inner_gnsLocalNonCoincState_single]
  exact sesqOSHermPair_euclid_eq os ops ops ops₂ ops₂ X (euclideanShift t 0 X)
    (euclideanShift t 0 Y) Y
    (schwinger_timeShift_eq os t ops ops₂ X Y
      ⟨fun i => by change 0 < toCoords (X i) 0 + t; linarith [hX.1 i],
       fun i j hij heq => hX.2 i j hij (by
         apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective; funext μ
         have hμ := congrArg (fun v => toCoords v μ) heq
         fin_cases μ
         · change (X i).ofLp 0 = (X j).ofLp 0
           simp only [euclideanShift, vec4, ofCoords, toCoords] at hμ; exact add_right_cancel hμ
         · change (X i).ofLp 1 = (X j).ofLp 1
           simp only [euclideanShift, vec4, ofCoords, toCoords] at hμ; exact add_right_cancel hμ
         · change (X i).ofLp 2 = (X j).ofLp 2
           simp only [euclideanShift, vec4, ofCoords, toCoords] at hμ; exact add_right_cancel hμ
         · change (X i).ofLp 3 = (X j).ofLp 3
           simp only [euclideanShift, vec4, ofCoords, toCoords] at hμ; exact add_right_cancel hμ)⟩
      ⟨hY.1, strictlyTimeOrderedPos_pairwise_ne hY⟩)
    (schwinger_timeShift_eq os t ops₂ ops Y X
      ⟨fun j => by change 0 < toCoords (Y j) 0 + t; linarith [hY.1 j],
       fun i j hij heq => strictlyTimeOrderedPos_pairwise_ne hY i j hij (by
         apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective; funext μ
         have hμ := congrArg (fun v => toCoords v μ) heq
         fin_cases μ
         · change (Y i).ofLp 0 = (Y j).ofLp 0
           simp only [euclideanShift, vec4, ofCoords, toCoords] at hμ; exact add_right_cancel hμ
         · change (Y i).ofLp 1 = (Y j).ofLp 1
           simp only [euclideanShift, vec4, ofCoords, toCoords] at hμ; exact add_right_cancel hμ
         · change (Y i).ofLp 2 = (Y j).ofLp 2
           simp only [euclideanShift, vec4, ofCoords, toCoords] at hμ; exact add_right_cancel hμ
         · change (Y i).ofLp 3 = (Y j).ofLp 3
           simp only [euclideanShift, vec4, ofCoords, toCoords] at hμ; exact add_right_cancel hμ)⟩
      hX).symm

private theorem schwinger_spatialShift_eq
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (a : Fin 3 → ℝ) {n m : ℕ} (ops₁ : Fin n → Curv.Poly) (ops₂ : Fin m → Curv.Poly)
    (X : Fin n → EuclideanSpace4) (Y : Fin m → EuclideanSpace4)
    (hX : NonCoincidentPosTime (fun i => X i + Track3Spatial.spatialVec a))
    (hY : NonCoincidentPosTime Y) :
    os.schwinger (n + m)
      (safeReflectConcatLabels (fun i => .localCurv (ops₁ i)) (fun j => .localCurv (ops₂ j)))
      (safeReflectConcatMixed X (fun j => Y j + Track3Spatial.spatialVec (-a))) =
    os.schwinger (n + m)
      (safeReflectConcatLabels (fun i => .localCurv (ops₁ i)) (fun j => .localCurv (ops₂ j)))
      (safeReflectConcatMixed (fun i => X i + Track3Spatial.spatialVec a) Y) := by
  have h_inv := os.os1_euclidean_invariance (n + m)
    (safeReflectConcatLabels (fun i => .localCurv (ops₁ i)) (fun j => .localCurv (ops₂ j)))
    1 (Track3Spatial.spatialVec (-a)) (safeReflectConcatMixed (fun i => X i + Track3Spatial.spatialVec a) Y)
    (by simp) Matrix.det_one
    (safeReflectConcatMixed_pairwise_ne hX.1 hY.1 hX.2 hY.2)
  have h_op :
      (fun k => match safeReflectConcatLabels (fun i => .localCurv (ops₁ i)) (fun j => .localCurv (ops₂ j)) k with
        | .localCurv P => .localCurv (Curv.transform 1 P)
        | .wilsonChar chi => .wilsonChar chi) =
      safeReflectConcatLabels (fun i => .localCurv (ops₁ i)) (fun j => .localCurv (ops₂ j)) := by
    funext k
    cases safeReflectConcatLabels (fun i => .localCurv (ops₁ i)) (fun j => .localCurv (ops₂ j)) k with
    | localCurv P => simp [Curv.transform_id]
    | wilsonChar chi => rfl
  have h_pt : (fun k => euclideanTransform 1 (Track3Spatial.spatialVec (-a))
      (safeReflectConcatMixed (fun i => X i + Track3Spatial.spatialVec a) Y k)) =
      safeReflectConcatMixed X (fun j => Y j + Track3Spatial.spatialVec (-a)) := by
    funext k; apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective; funext μ
    unfold safeReflectConcatMixed; split_ifs with hk
    · fin_cases μ <;>
        (simp [euclideanTransform, Matrix.one_mulVec, timeReflect, Track3Spatial.spatialVec,
          vec4, ofCoords, toCoords]; try ring)
    · fin_cases μ <;>
        (simp [euclideanTransform, Matrix.one_mulVec, Track3Spatial.spatialVec,
          vec4, ofCoords, toCoords]; try ring)
  exact (congrArg₂ (os.schwinger (n + m)) h_op.symm h_pt.symm).trans h_inv

/-- `gnsLocalSpatialTrans` acting on any `NonCoincidentPosTime` state. -/
theorem gnsLocalSpatialTrans_apply_nonCoinc
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (a : Fin 3 → ℝ) {n : ℕ} (ops : Fin n → Curv.Poly)
    (X : Fin n → EuclideanSpace4) (hX : NonCoincidentPosTime X) :
    gnsLocalSpatialTrans os a (gnsLocalNonCoincState os n ops X hX) =
      gnsLocalNonCoincState os n ops (fun i => X i + Track3Spatial.spatialVec a)
        ⟨fun i => by change 0 < toCoords (X i) 0 + 0; rw [add_zero]; exact hX.1 i,
         fun i j hij heq => hX.2 i j hij (add_right_cancel heq)⟩ := by
  refine gnsLocalHilbert_ext_single os fun m ops₂ Y hY => ?_
  rw [gnsLocalSpatialTrans_adjoint, gnsLocalSpatialTrans_apply_single]
  erw [inner_gnsLocalNonCoincState_single, inner_gnsLocalNonCoincState_single]
  refine sesqOSHermPair_euclid_eq os ops ops ops₂ ops₂ X (fun i => X i + Track3Spatial.spatialVec a)
    (fun j => Y j + Track3Spatial.spatialVec (-a)) Y
    (schwinger_spatialShift_eq os a ops ops₂ X Y
      ⟨fun i => by change 0 < toCoords (X i) 0 + 0; rw [add_zero]; exact hX.1 i,
       fun i j hij heq => hX.2 i j hij (add_right_cancel heq)⟩
      ⟨hY.1, strictlyTimeOrderedPos_pairwise_ne hY⟩) ?_
  have h_invY : (fun j => (Y j + Track3Spatial.spatialVec (-a)) + Track3Spatial.spatialVec a) = Y := by
    funext j; apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective; funext μ
    fin_cases μ <;> simp [Track3Spatial.spatialVec, vec4, ofCoords, toCoords]
  have h_invX : (fun i => (X i + Track3Spatial.spatialVec a) + Track3Spatial.spatialVec (-a)) = X := by
    funext i; apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective; funext μ
    fin_cases μ <;> simp [Track3Spatial.spatialVec, vec4, ofCoords, toCoords]
  have h3 := schwinger_spatialShift_eq os a ops₂ ops
    (fun j => Y j + Track3Spatial.spatialVec (-a))
    (fun i => X i + Track3Spatial.spatialVec a)
    (by rw [h_invY]; exact ⟨hY.1, strictlyTimeOrderedPos_pairwise_ne hY⟩)
    ⟨fun i => by change 0 < toCoords (X i) 0 + 0; rw [add_zero]; exact hX.1 i,
     fun i j hij heq => hX.2 i j hij (add_right_cancel heq)⟩
  rw [h_invX, h_invY] at h3
  exact h3

private theorem schwinger_rot3_eq
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R)
    {n m : ℕ} (ops₁ : Fin n → Curv.Poly) (ops₂ : Fin m → Curv.Poly)
    (X : Fin n → EuclideanSpace4) (Y : Fin m → EuclideanSpace4)
    (hX : NonCoincidentPosTime (fun i => euclideanTransform (embedSO3 R) 0 (X i)))
    (hY : NonCoincidentPosTime Y) :
    os.schwinger (n + m)
      (safeReflectConcatLabels (fun i => .localCurv (ops₁ i))
        (fun j => .localCurv (Curv.transform (embedSO3 R.transpose) (ops₂ j))))
      (safeReflectConcatMixed X (fun j => euclideanTransform (embedSO3 R.transpose) 0 (Y j))) =
    os.schwinger (n + m)
      (safeReflectConcatLabels (fun i => .localCurv (Curv.transform (embedSO3 R) (ops₁ i)))
        (fun j => .localCurv (ops₂ j)))
      (safeReflectConcatMixed (fun i => euclideanTransform (embedSO3 R) 0 (X i)) Y) := by
  have hRt := isSO3_transpose hR
  have h_inv := os.os1_euclidean_invariance (n + m)
    (safeReflectConcatLabels
      (fun i => .localCurv (Curv.transform (embedSO3 R) (ops₁ i)))
      (fun j => .localCurv (ops₂ j)))
    (embedSO3 R.transpose) 0
    (safeReflectConcatMixed (fun i => euclideanTransform (embedSO3 R) 0 (X i)) Y)
    (embedSO3_orth hRt) (by rw [embedSO3_det, hRt.2])
    (safeReflectConcatMixed_pairwise_ne hX.1 hY.1 hX.2 hY.2)
  have h_op :
      (fun k => match safeReflectConcatLabels
          (fun i => .localCurv (Curv.transform (embedSO3 R) (ops₁ i)))
          (fun j => .localCurv (ops₂ j)) k with
        | .localCurv P => .localCurv (Curv.transform (embedSO3 R.transpose) P)
        | .wilsonChar chi => .wilsonChar chi) =
      safeReflectConcatLabels
        (fun i => .localCurv (ops₁ i))
        (fun j => .localCurv (Curv.transform (embedSO3 R.transpose) (ops₂ j))) := by
    ext k; unfold safeReflectConcatLabels; split_ifs with hk
    · change ObservableLabel.localCurv
        (Curv.transform (embedSO3 R.transpose) (Curv.conj (Curv.transform (embedSO3 R) _))) =
        ObservableLabel.localCurv (Curv.conj _)
      rw [conj_transform_embedSO3 Curv hR,
        ← LinearMap.comp_apply,
        ← Curv.transform_euclid_mul _ _ (embedSO3_orth hRt) (embedSO3_orth hR),
        ← embedSO3_mul, hR.1, embedSO3_one, Curv.transform_id, LinearMap.id_apply]
    · rfl
  have h_pt : (fun k => euclideanTransform (embedSO3 R.transpose) 0
      (safeReflectConcatMixed (fun i => euclideanTransform (embedSO3 R) 0 (X i)) Y k)) =
      safeReflectConcatMixed X (fun j => euclideanTransform (embedSO3 R.transpose) 0 (Y j)) := by
    funext k; unfold safeReflectConcatMixed; split_ifs with hk
    · rw [timeReflect_euclideanTransform_zero, embedSO3_comm_timeReflect,
        euclideanTransform_comp, ← embedSO3_mul, hR.1, embedSO3_one, euclideanTransform_one]
    · rfl
  exact (congrArg₂ (os.schwinger (n + m)) h_op.symm h_pt.symm).trans h_inv

/-- `gnsLocalRot3` acting on any `NonCoincidentPosTime` state. -/
theorem gnsLocalRot3_apply_nonCoinc
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R)
    {n : ℕ} (ops : Fin n → Curv.Poly)
    (X : Fin n → EuclideanSpace4) (hX : NonCoincidentPosTime X) :
    gnsLocalRot3 os R hR (gnsLocalNonCoincState os n ops X hX) =
      gnsLocalNonCoincState os n (fun i => Curv.transform (embedSO3 R) (ops i))
        (fun i => euclideanTransform (embedSO3 R) 0 (X i))
        ⟨fun i => by rw [euclideanTransform_embedSO3_time]; exact hX.1 i,
         fun i j hij heq => hX.2 i j hij (by
           have h := congrArg (fun v => (embedSO3 R).transpose.mulVec (toCoords v)) heq
           dsimp only at h
           rw [euclideanTransform_zero_eq_ofCoords, euclideanTransform_zero_eq_ofCoords] at h
           change (embedSO3 R).transpose.mulVec ((embedSO3 R).mulVec (toCoords (X i))) =
             (embedSO3 R).transpose.mulVec ((embedSO3 R).mulVec (toCoords (X j))) at h
           rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, embedSO3_orth hR,
             Matrix.one_mulVec, Matrix.one_mulVec] at h
           exact (WithLp.equiv 2 (Fin 4 → ℝ)).injective h)⟩ := by
  refine gnsLocalHilbert_ext_single os fun m ops₂ Y hY => ?_
  rw [gnsLocalRot3_adjoint, gnsLocalRot3_apply_single]
  erw [inner_gnsLocalNonCoincState_single, inner_gnsLocalNonCoincState_single]
  refine sesqOSHermPair_euclid_eq os ops (fun i => Curv.transform (embedSO3 R) (ops i))
    (fun j => Curv.transform (embedSO3 R.transpose) (ops₂ j)) ops₂
    X (fun i => euclideanTransform (embedSO3 R) 0 (X i))
    (fun j => euclideanTransform (embedSO3 R.transpose) 0 (Y j)) Y
    (schwinger_rot3_eq os hR ops ops₂ X Y
      ⟨fun i => by rw [euclideanTransform_embedSO3_time]; exact hX.1 i,
       fun i j hij heq => hX.2 i j hij (by
         have h := congrArg (fun v => (embedSO3 R).transpose.mulVec (toCoords v)) heq
         dsimp only at h
         rw [euclideanTransform_zero_eq_ofCoords, euclideanTransform_zero_eq_ofCoords] at h
         change (embedSO3 R).transpose.mulVec ((embedSO3 R).mulVec (toCoords (X i))) =
           (embedSO3 R).transpose.mulVec ((embedSO3 R).mulVec (toCoords (X j))) at h
         rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, embedSO3_orth hR,
           Matrix.one_mulVec, Matrix.one_mulVec] at h
         exact (WithLp.equiv 2 (Fin 4 → ℝ)).injective h)⟩
      ⟨hY.1, strictlyTimeOrderedPos_pairwise_ne hY⟩) ?_
  have h2 := schwinger_rot3_eq os (isSO3_transpose hR) ops₂ ops Y X
    ⟨fun j => by rw [euclideanTransform_embedSO3_time]; exact hY.1 j,
     fun i j hij heq => strictlyTimeOrderedPos_pairwise_ne hY i j hij (by
       have h := congrArg (fun v => (embedSO3 R.transpose).transpose.mulVec (toCoords v)) heq
       dsimp only at h
       rw [euclideanTransform_zero_eq_ofCoords, euclideanTransform_zero_eq_ofCoords] at h
       change (embedSO3 R.transpose).transpose.mulVec ((embedSO3 R.transpose).mulVec (toCoords (Y i))) =
         (embedSO3 R.transpose).transpose.mulVec ((embedSO3 R.transpose).mulVec (toCoords (Y j))) at h
       rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, embedSO3_orth (isSO3_transpose hR),
         Matrix.one_mulVec, Matrix.one_mulVec] at h
       exact (WithLp.equiv 2 (Fin 4 → ℝ)).injective h)⟩
    hX
  simpa only [Matrix.transpose_transpose] using h2.symm

/-! ============================================================================
    SECTION 5: LOCAL EUCLIDEAN ROTATION SEMIGROUP & `OSPositiveISO4Rep`
    ============================================================================ -/

/-- A `NonCoincidentPosTime` configuration supported inside the directional wedge cone `C(u, θ)`. -/
abbrev inWedgeCone (u : Fin 3 → ℝ) (θ : ℝ) {n : ℕ} (X : Fin n → EuclideanSpace4) : Prop :=
  NonCoincidentPosTime X ∧ ∀ i : Fin n, toCoords (X i) ∈ wedgeCone u θ

theorem inWedgeCone_euclidRot {u : Fin 3 → ℝ} (hu : IsUnitVec3 u)
    {θ φ : ℝ} (hφ0 : 0 ≤ φ) (hφθ : φ ≤ θ) (hθpi : θ < Real.pi / 2)
    {n : ℕ} {X : Fin n → EuclideanSpace4} (hX : inWedgeCone u θ X) :
    inWedgeCone u (θ - φ) (fun i => euclideanTransform (euclidRot u φ) 0 (X i)) := by
  have hmem : ∀ i, toCoords (euclideanTransform (euclidRot u φ) 0 (X i)) ∈ wedgeCone u (θ - φ) := by
    intro i; rw [euclideanTransform_zero_eq_ofCoords]
    exact euclidRot_maps_wedgeCone hu hφ0 hφθ hθpi (hX.2 i)
  refine ⟨⟨fun i => (hmem i).1, fun i j hij heq => hX.1.2 i j hij ?_⟩, hmem⟩
  have h := congrArg (fun v => (euclidRot u φ).transpose.mulVec (toCoords v)) heq
  dsimp only at h
  rw [euclideanTransform_zero_eq_ofCoords, euclideanTransform_zero_eq_ofCoords] at h
  change (euclidRot u φ).transpose.mulVec ((euclidRot u φ).mulVec (toCoords (X i))) =
    (euclidRot u φ).transpose.mulVec ((euclidRot u φ).mulVec (toCoords (X j))) at h
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, euclidRot_orth hu φ,
    Matrix.one_mulVec, Matrix.one_mulVec] at h
  exact (WithLp.equiv 2 (Fin 4 → ℝ)).injective h

/-- Generator datum for a local `.localCurv` state supported in `wedgeCone u θ`. -/
structure ConeTestData
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) (u : Fin 3 → ℝ) (θ : ℝ) where
  deg : ℕ
  ops : Fin deg → Curv.Poly
  X : Fin deg → EuclideanSpace4
  hCone : inWedgeCone u θ X

/-- Formal finite `ℂ`-linear combinations of cone test data. -/
abbrev FormalConeState
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) (u : Fin 3 → ℝ) (θ : ℝ) :=
  ConeTestData Curv u θ →₀ ℂ

/-- Action of `euclidRot u φ` on a single `ConeTestData Curv u θ` (`0 ≤ φ ≤ θ < π/2`). -/
noncomputable def coneTestDataRot
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) {θ φ : ℝ}
    (hφ0 : 0 ≤ φ) (hφθ : φ ≤ θ) (hθpi : θ < Real.pi / 2)
    (d : ConeTestData Curv u θ) : ConeTestData Curv u (θ - φ) where
  deg := d.deg
  ops := fun i => Curv.transform (euclidRot u φ) (d.ops i)
  X := fun i => euclideanTransform (euclidRot u φ) 0 (d.X i)
  hCone := inWedgeCone_euclidRot hu hφ0 hφθ hθpi d.hCone

/-- Evaluation map `FormalConeState Curv u θ →ₗ[ℂ] GNSLocalHilbert os`. -/
noncomputable def coneEval
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (u : Fin 3 → ℝ) (θ : ℝ) :
    FormalConeState Curv u θ →ₗ[ℂ] GNSLocalHilbert os :=
  Finsupp.linearCombination ℂ fun d =>
    gnsLocalNonCoincState os d.deg d.ops d.X d.hCone.1

/-- Raw rotated evaluation `φ ↦ P_raw(u, φ) ψ` on `FormalConeState Curv u θ` (`0 ≤ φ ≤ θ < π/2`). -/
noncomputable def coneRotRaw
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) {θ φ : ℝ}
    (hφ0 : 0 ≤ φ) (hφθ : φ ≤ θ) (hθpi : θ < Real.pi / 2) :
    FormalConeState Curv u θ →ₗ[ℂ] GNSLocalHilbert os :=
  Finsupp.linearCombination ℂ fun d =>
    let d' := coneTestDataRot hu hφ0 hφθ hθpi d
    gnsLocalNonCoincState os d'.deg d'.ops d'.X d'.hCone.1

private theorem wedgeCone_mono {u : Fin 3 → ℝ} {θ₁ θ₂ : ℝ}
    (h12 : θ₁ ≤ θ₂) (hθ1 : 0 ≤ θ₁) (hθ2 : θ₂ < Real.pi / 2)
    {x : Fin 4 → ℝ} (hx : x ∈ wedgeCone u θ₂) : x ∈ wedgeCone u θ₁ := by
  refine ⟨hx.1, ?_⟩
  have hcos1 : 0 < Real.cos θ₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos2 : 0 < Real.cos θ₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ2⟩
  have hsin_sub : 0 ≤ Real.sin (θ₂ - θ₁) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at hsin_sub
  -- `sin θ₁ * cos θ₂ ≤ cos θ₁ * sin θ₂` directly from `sin (θ₂ - θ₁) ≥ 0`!
  have h_mul : Real.sin θ₁ * Real.cos θ₂ ≤ Real.cos θ₁ * Real.sin θ₂ := by linarith
  have h_sin2_nn : 0 ≤ Real.sin θ₂ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  by_cases hs1 : Real.sin θ₁ = 0
  · rw [hs1]; simpa using mul_pos hcos1 hx.1
  · have hs1pos : 0 < Real.sin θ₁ := lt_of_le_of_ne
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ1 (by linarith)) (Ne.symm hs1)
    have hs2pos : 0 < Real.sin θ₂ := lt_of_lt_of_le hs1pos
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ2.le h12)
    have h_ineq : Real.sin θ₂ * vec3Dot u (spatialPart x) < Real.cos θ₂ * x 0 := by linarith [hx.2]
    have h_chain : Real.sin θ₂ * (Real.sin θ₁ * vec3Dot u (spatialPart x)) <
        Real.sin θ₂ * (Real.cos θ₁ * x 0) :=
      calc Real.sin θ₂ * (Real.sin θ₁ * vec3Dot u (spatialPart x))
          = Real.sin θ₁ * (Real.sin θ₂ * vec3Dot u (spatialPart x)) := by ring
        _ < Real.sin θ₁ * (Real.cos θ₂ * x 0) := mul_lt_mul_of_pos_left h_ineq hs1pos
        _ = (Real.sin θ₁ * Real.cos θ₂) * x 0 := by ring
        _ ≤ (Real.cos θ₁ * Real.sin θ₂) * x 0 := mul_le_mul_of_nonneg_right h_mul hx.1.le
        _ = Real.sin θ₂ * (Real.cos θ₁ * x 0) := by ring
    linarith [lt_of_mul_lt_mul_left h_chain hs2pos.le]

/-- Formal inclusion `FormalConeState Curv u θ₂ →ₗ[ℂ] FormalConeState Curv u θ₁` (`θ₁ ≤ θ₂`). -/
noncomputable def coneFormalMono
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    {u : Fin 3 → ℝ} {θ₁ θ₂ : ℝ} (h12 : θ₁ ≤ θ₂) (hθ1 : 0 ≤ θ₁) (hθ2 : θ₂ < Real.pi / 2) :
    FormalConeState Curv u θ₂ →ₗ[ℂ] FormalConeState Curv u θ₁ :=
  Finsupp.lmapDomain ℂ ℂ fun d =>
    { deg := d.deg, ops := d.ops, X := d.X
      hCone := ⟨d.hCone.1, fun i => wedgeCone_mono h12 hθ1 hθ2 (d.hCone.2 i)⟩ }

/-- Formal rotation `FormalConeState Curv u θ →ₗ[ℂ] FormalConeState Curv u (θ - φ)`. -/
noncomputable def coneFormalRot
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) {θ φ : ℝ}
    (hφ0 : 0 ≤ φ) (hφθ : φ ≤ θ) (hθpi : θ < Real.pi / 2) :
    FormalConeState Curv u θ →ₗ[ℂ] FormalConeState Curv u (θ - φ) :=
  Finsupp.lmapDomain ℂ ℂ (coneTestDataRot hu hφ0 hφθ hθpi)

theorem coneEval_coneFormalRot
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) {θ φ : ℝ}
    (hφ0 : 0 ≤ φ) (hφθ : φ ≤ θ) (hθpi : θ < Real.pi / 2)
    (ψ : FormalConeState Curv u θ) :
    coneEval os u (θ - φ) (coneFormalRot hu hφ0 hφθ hθpi ψ) =
      coneRotRaw os hu hφ0 hφθ hθpi ψ := by
  refine Finsupp.induction_linear ψ (by simp) (fun a b ha hb => by simp [map_add, ha, hb]) ?_
  intro d c
  simp [coneEval, coneFormalRot, coneRotRaw, Finsupp.linearCombination_single]

theorem coneEval_coneFormalMono
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {u : Fin 3 → ℝ} {θ₁ θ₂ : ℝ} (h12 : θ₁ ≤ θ₂) (hθ1 : 0 ≤ θ₁) (hθ2 : θ₂ < Real.pi / 2)
    (ψ : FormalConeState Curv u θ₂) :
    coneEval os u θ₁ (coneFormalMono h12 hθ1 hθ2 ψ) = coneEval os u θ₂ ψ := by
  refine Finsupp.induction_linear ψ (by simp) (fun a b ha hb => by simp [map_add, ha, hb]) ?_
  intro d c
  simp [coneEval, coneFormalMono, Finsupp.linearCombination_single]

theorem coneRotRaw_zero
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi / 2)
    (ψ : FormalConeState Curv u θ) :
    coneRotRaw os hu le_rfl hθ0 hθpi ψ = coneEval os u θ ψ := by
  refine Finsupp.induction_linear ψ (by simp) (fun a b ha hb => by simp [map_add, ha, hb]) ?_
  intro d c
  simp only [coneRotRaw, coneEval, Finsupp.linearCombination_single]
  congr 1
  dsimp [coneTestDataRot]
  have h_ops : (fun i => Curv.transform (euclidRot u 0) (d.ops i)) = d.ops := by
    ext i; rw [euclidRot_zero, Curv.transform_id]; rfl
  have h_X : (fun i => euclideanTransform (euclidRot u 0) 0 (d.X i)) = d.X := by
    ext i μ
    change toCoords (euclideanTransform (euclidRot u 0) 0 (d.X i)) μ = toCoords (d.X i) μ
    rw [euclideanTransform_zero_eq_ofCoords, euclidRot_zero]
    change (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec (toCoords (d.X i)) μ = toCoords (d.X i) μ
    rw [Matrix.one_mulVec]
  refine gnsLocalHilbert_ext_single os fun m ops₂ Y hY => ?_
  erw [inner_gnsLocalNonCoincState_single, inner_gnsLocalNonCoincState_single]
  rw [h_ops, h_X]

private theorem schwinger_euclidRot_shift
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {u : Fin 3 → ℝ} (hu : IsUnitVec3 u)
    {n m : ℕ} (ops₁ : Fin n → Curv.Poly) (ops₂ : Fin m → Curv.Poly)
    (X : Fin n → EuclideanSpace4) (Y : Fin m → EuclideanSpace4)
    (s₁ s₂ t₁ t₂ : ℝ) (hsum : s₁ + s₂ = t₁ + t₂)
    (hXs : NonCoincidentPosTime (fun i => euclideanTransform (euclidRot u s₁) 0 (X i)))
    (hYs : NonCoincidentPosTime (fun j => euclideanTransform (euclidRot u s₂) 0 (Y j))) :
    os.schwinger (n + m)
      (safeReflectConcatLabels
        (fun i => .localCurv (Curv.transform (euclidRot u s₁) (ops₁ i)))
        (fun j => .localCurv (Curv.transform (euclidRot u s₂) (ops₂ j))))
      (safeReflectConcatMixed
        (fun i => euclideanTransform (euclidRot u s₁) 0 (X i))
        (fun j => euclideanTransform (euclidRot u s₂) 0 (Y j))) =
    os.schwinger (n + m)
      (safeReflectConcatLabels
        (fun i => .localCurv (Curv.transform (euclidRot u t₁) (ops₁ i)))
        (fun j => .localCurv (Curv.transform (euclidRot u t₂) (ops₂ j))))
      (safeReflectConcatMixed
        (fun i => euclideanTransform (euclidRot u t₁) 0 (X i))
        (fun j => euclideanTransform (euclidRot u t₂) 0 (Y j))) := by
  set δ : ℝ := t₁ - s₁
  have h_inv := os.os1_euclidean_invariance (n + m)
    (safeReflectConcatLabels
      (fun i => .localCurv (Curv.transform (euclidRot u s₁) (ops₁ i)))
      (fun j => .localCurv (Curv.transform (euclidRot u s₂) (ops₂ j))))
    (euclidRot u (-δ)) 0
    (safeReflectConcatMixed
      (fun i => euclideanTransform (euclidRot u s₁) 0 (X i))
      (fun j => euclideanTransform (euclidRot u s₂) 0 (Y j)))
    (euclidRot_orth hu (-δ)) (euclidRot_det hu (-δ))
    (safeReflectConcatMixed_pairwise_ne hXs.1 hYs.1 hXs.2 hYs.2)
  have h_op :
      (fun k => match safeReflectConcatLabels
          (fun i => .localCurv (Curv.transform (euclidRot u s₁) (ops₁ i)))
          (fun j => .localCurv (Curv.transform (euclidRot u s₂) (ops₂ j))) k with
        | .localCurv P => .localCurv (Curv.transform (euclidRot u (-δ)) P)
        | .wilsonChar chi => .wilsonChar chi) =
      safeReflectConcatLabels
        (fun i => .localCurv (Curv.transform (euclidRot u t₁) (ops₁ i)))
        (fun j => .localCurv (Curv.transform (euclidRot u t₂) (ops₂ j))) := by
    ext k; unfold safeReflectConcatLabels; split_ifs with hk
    · change ObservableLabel.localCurv
        (Curv.transform (euclidRot u (-δ)) (Curv.conj (Curv.transform (euclidRot u s₁) _))) =
        ObservableLabel.localCurv (Curv.conj (Curv.transform (euclidRot u t₁) _))
      rw [Curv.conj_transform_euclid (euclidRot u s₁) _ (euclidRot_orth hu s₁) (euclidRot_det hu s₁),
        timeReflectMatrix_mul_euclidRot_mul_timeReflectMatrix,
        ← LinearMap.comp_apply,
        ← Curv.transform_euclid_mul _ _ (euclidRot_orth hu (-δ)) (euclidRot_orth hu (-s₁)),
        euclidRot_add hu, show -δ + -s₁ = -t₁ by dsimp [δ]; linarith,
        Curv.conj_transform_euclid (euclidRot u t₁) _ (euclidRot_orth hu t₁) (euclidRot_det hu t₁),
        timeReflectMatrix_mul_euclidRot_mul_timeReflectMatrix]
    · change ObservableLabel.localCurv
        (Curv.transform (euclidRot u (-δ)) (Curv.transform (euclidRot u s₂) _)) =
        ObservableLabel.localCurv (Curv.transform (euclidRot u t₂) _)
      rw [← LinearMap.comp_apply,
        ← Curv.transform_euclid_mul _ _ (euclidRot_orth hu (-δ)) (euclidRot_orth hu s₂),
        euclidRot_add hu, show -δ + s₂ = t₂ by dsimp [δ]; linarith]
  have h_pt : (fun k => euclideanTransform (euclidRot u (-δ)) 0
      (safeReflectConcatMixed
        (fun i => euclideanTransform (euclidRot u s₁) 0 (X i))
        (fun j => euclideanTransform (euclidRot u s₂) 0 (Y j)) k)) =
      safeReflectConcatMixed
        (fun i => euclideanTransform (euclidRot u t₁) 0 (X i))
        (fun j => euclideanTransform (euclidRot u t₂) 0 (Y j)) := by
    funext k; unfold safeReflectConcatMixed; split_ifs with hk
    · rw [timeReflect_euclideanTransform_zero,
        timeReflectMatrix_mul_euclidRot_mul_timeReflectMatrix,
        euclideanTransform_comp, euclidRot_add hu,
        timeReflect_euclideanTransform_zero,
        timeReflectMatrix_mul_euclidRot_mul_timeReflectMatrix,
        show -δ + -s₁ = -t₁ by dsimp [δ]; linarith]
    · rw [euclideanTransform_comp, euclidRot_add hu,
        show -δ + s₂ = t₂ by dsimp [δ]; linarith]
  exact ((congrArg₂ (os.schwinger (n + m)) h_op.symm h_pt.symm).trans h_inv).symm

/-- **General angle-sum invariance of `coneRotRaw` inner products**:
    whenever `s₁ + s₂ = t₁ + t₂`, `⟪P(s₁) f, P(s₂) g⟫ = ⟪P(t₁) f, P(t₂) g⟫`! -/
theorem inner_coneRotRaw_eq
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) {θ : ℝ} (hθpi : θ < Real.pi / 2)
    {s₁ s₂ t₁ t₂ : ℝ}
    (hs10 : 0 ≤ s₁) (hs1θ : s₁ ≤ θ) (hs20 : 0 ≤ s₂) (hs2θ : s₂ ≤ θ)
    (ht10 : 0 ≤ t₁) (ht1θ : t₁ ≤ θ) (ht20 : 0 ≤ t₂) (ht2θ : t₂ ≤ θ)
    (hsum : s₁ + s₂ = t₁ + t₂)
    (f g : FormalConeState Curv u θ) :
    inner ℂ (coneRotRaw os hu hs10 hs1θ hθpi f) (coneRotRaw os hu hs20 hs2θ hθpi g) =
      inner ℂ (coneRotRaw os hu ht10 ht1θ hθpi f) (coneRotRaw os hu ht20 ht2θ hθpi g) := by
  refine Finsupp.induction_linear f (by simp) (fun a b ha hb => by
    simp only [map_add, inner_add_left, ha, hb]) ?_
  intro df cf
  refine Finsupp.induction_linear g (by simp) (fun a b ha hb => by
    simp only [map_add, inner_add_right, ha, hb]) ?_
  intro dg cg
  simp only [coneRotRaw, Finsupp.linearCombination_single, inner_smul_left, inner_smul_right]
  refine congrArg (cg * ·) (congrArg (starRingEnd ℂ cf * ·) ?_)
  rw [inner_gnsLocalNonCoincState_eq', inner_gnsLocalNonCoincState_eq']
  dsimp [coneTestDataRot]
  exact sesqOSHermPair_euclid_eq os _ _ _ _ _ _ _ _
    (schwinger_euclidRot_shift os hu df.ops dg.ops df.X dg.X s₁ s₂ t₁ t₂ hsum
      (coneTestDataRot hu hs10 hs1θ hθpi df).hCone.1
      (coneTestDataRot hu hs20 hs2θ hθpi dg).hCone.1)
    (schwinger_euclidRot_shift os hu dg.ops df.ops dg.X df.X s₂ s₁ t₂ t₁ (by linarith)
      (coneTestDataRot hu hs20 hs2θ hθpi dg).hCone.1
      (coneTestDataRot hu hs10 hs1θ hθpi df).hCone.1)

/-- **Exact symmetry of `coneRotRaw`** (immediate corollary of `inner_coneRotRaw_eq`). -/
theorem coneRotRaw_symm
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) {θ φ : ℝ}
    (hφ0 : 0 ≤ φ) (hφθ : φ ≤ θ) (hθpi : θ < Real.pi / 2)
    (f g : FormalConeState Curv u θ) :
    inner ℂ (coneEval os u θ f) (coneRotRaw os hu hφ0 hφθ hθpi g) =
      inner ℂ (coneRotRaw os hu hφ0 hφθ hθpi f) (coneEval os u θ g) := by
  have hθ0 : 0 ≤ θ := le_trans hφ0 hφθ
  rw [← coneRotRaw_zero os hu hθ0 hθpi f, ← coneRotRaw_zero os hu hθ0 hθpi g]
  exact inner_coneRotRaw_eq os hu hθpi le_rfl hθ0 hφ0 hφθ hφ0 hφθ le_rfl hθ0 (by ring) f g

/-- **Exact semigroup law for `coneRotRaw`**. -/
theorem coneRotRaw_add
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) {θ φ₁ φ₂ : ℝ}
    (h1 : 0 ≤ φ₁) (h2 : 0 ≤ φ₂) (h12 : φ₁ + φ₂ ≤ θ) (hθpi : θ < Real.pi / 2)
    (ψ : FormalConeState Curv u θ) :
    coneRotRaw os hu h1 (by linarith) (by linarith)
      (coneFormalRot hu h2 (by linarith) hθpi ψ) =
    coneRotRaw os hu (add_nonneg h1 h2) h12 hθpi ψ := by
  refine Finsupp.induction_linear ψ (by simp) (fun a b ha hb => by simp [map_add, ha, hb]) ?_
  intro d c
  simp only [coneFormalRot, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    coneRotRaw, Finsupp.linearCombination_single]
  refine congrArg (c • ·) ?_
  have h_ops : (fun i => Curv.transform (euclidRot u φ₁) (Curv.transform (euclidRot u φ₂) (d.ops i))) =
      fun i => Curv.transform (euclidRot u (φ₁ + φ₂)) (d.ops i) := by
    funext i; rw [← LinearMap.comp_apply,
      ← Curv.transform_euclid_mul _ _ (euclidRot_orth hu φ₁) (euclidRot_orth hu φ₂),
      euclidRot_add hu]
  have h_X : (fun i => euclideanTransform (euclidRot u φ₁) 0
      (euclideanTransform (euclidRot u φ₂) 0 (d.X i))) =
      fun i => euclideanTransform (euclidRot u (φ₁ + φ₂)) 0 (d.X i) := by
    funext i; rw [euclideanTransform_comp, euclidRot_add hu]
  refine gnsLocalHilbert_ext_single os fun m ops₂ Y hY => ?_
  exact (inner_gnsLocalNonCoincState_single os _ _ _ _ _ _).trans <|
    (by dsimp [coneTestDataRot]; rw [h_ops, h_X] :
      sesqOSHermPair os _ ops₂ _ Y = sesqOSHermPair os _ ops₂ _ Y).trans
      (inner_gnsLocalNonCoincState_single os _ _ _ _ _ _).symm

private theorem gnsLocalNonCoincState_expand
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {n : ℕ} (k : Fin n → ℕ)
    (c : (i : Fin n) → Fin (k i) → ℂ)
    (Q : (i : Fin n) → Fin (k i) → Curv.Poly)
    (X' : Fin n → EuclideanSpace4) (hX' : NonCoincidentPosTime X') :
    gnsLocalNonCoincState os n (fun i => ∑ j : Fin (k i), c i j • Q i j) X' hX' =
      ∑ idx : (i : Fin n) → Fin (k i),
        (∏ i : Fin n, c i (idx i)) •
          gnsLocalNonCoincState os n (fun i => Q i (idx i)) X' hX' :=
  fin_multilinear_sum_expand
    (fun f => gnsLocalNonCoincState os n f X' hX')
    (fun f i c₁ c₂ P₁ P₂ => gnsLocalNonCoincState_update_linear os n f i c₁ c₂ P₁ P₂ X' hX')
    c Q

/-- **Continuity of `φ ↦ P_raw(u, φ) ψ` on the CLOSED interval `[0, θ]`**. -/
theorem coneRotRaw_continuousOn
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi / 2)
    (ψ : FormalConeState Curv u θ) :
    ContinuousOn (fun φ : ℝ =>
      if h : 0 ≤ φ ∧ φ ≤ θ then coneRotRaw os hu h.1 h.2 hθpi ψ else 0) (Set.Icc 0 θ) := by
  refine Finsupp.induction_linear ψ ?_ ?_ ?_
  · exact continuousOn_const.congr fun φ hφ => by
      change (if h : 0 ≤ φ ∧ φ ≤ θ then coneRotRaw os hu h.1 h.2 hθpi 0 else 0) = 0
      rw [dite_eq_left ⟨hφ.1, hφ.2⟩, map_zero]
  · intro a b ha hb
    exact (ha.add hb).congr fun φ hφ => by
      change (if h : 0 ≤ φ ∧ φ ≤ θ then coneRotRaw os hu h.1 h.2 hθpi (a + b) else 0) =
        (if h : 0 ≤ φ ∧ φ ≤ θ then coneRotRaw os hu h.1 h.2 hθpi a else 0) +
        (if h : 0 ≤ φ ∧ φ ≤ θ then coneRotRaw os hu h.1 h.2 hθpi b else 0)
      rw [dite_eq_left ⟨hφ.1, hφ.2⟩, dite_eq_left ⟨hφ.1, hφ.2⟩,
        dite_eq_left ⟨hφ.1, hφ.2⟩, map_add]
  · intro d c
    have h_single : ContinuousOn (fun φ : ℝ =>
        if h : 0 ≤ φ ∧ φ ≤ θ then
          gnsLocalNonCoincState os d.deg (fun i => Curv.transform (euclidRot u φ) (d.ops i))
            (fun i => euclideanTransform (euclidRot u φ) 0 (d.X i))
            (inWedgeCone_euclidRot hu h.1 h.2 hθpi d.hCone).1
        else 0) (Set.Icc 0 θ) := by
      choose k cf Q hcf hQ using fun i : Fin d.deg => exists_poly_transform_rep Curv (d.ops i)
      have h_rot_cont : Continuous (fun φ : ℝ => euclidRot u φ) :=
        continuous_pi fun μ => continuous_pi fun ν => by
          refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
          · exact Real.continuous_cos
          · exact Real.continuous_sin.neg.mul continuous_const
          · exact Real.continuous_sin.mul continuous_const
          · exact continuous_const.add
              (((Real.continuous_cos.sub continuous_const).mul continuous_const).mul continuous_const)
      let curve : Set.Icc (0 : ℝ) θ → {Z : Fin d.deg → EuclideanSpace4 // NonCoincidentPosTime Z} :=
        fun φ => ⟨fun i => euclideanTransform (euclidRot u φ.1) 0 (d.X i),
          (inWedgeCone_euclidRot hu φ.2.1 φ.2.2 hθpi d.hCone).1⟩
      have h_entry : ∀ μ ν : Fin 4,
          Continuous (fun φ : Set.Icc (0 : ℝ) θ => euclidRot u φ.1 μ ν) := fun μ ν =>
        (continuous_apply ν).comp ((continuous_apply μ).comp (h_rot_cont.comp continuous_subtype_val))
      have h_curve_cont : Continuous curve := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        have h_coord : Continuous (fun φ : Set.Icc (0 : ℝ) θ =>
            (euclidRot u φ.1).mulVec (toCoords (d.X i))) :=
          continuous_pi fun μ => cont_finset_sum Finset.univ
            (fun ν (φ : Set.Icc (0 : ℝ) θ) => euclidRot u φ.1 μ ν * toCoords (d.X i) ν)
            fun ν _ => (h_entry μ ν).mul continuous_const
        exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp h_coord).congr fun φ => by
          rw [euclideanTransform_zero_eq_ofCoords]; rfl
      rw [continuousOn_iff_continuous_domRestrict]
      have h_eq : (Set.Icc (0 : ℝ) θ).domRestrict (fun φ : ℝ =>
          if h : 0 ≤ φ ∧ φ ≤ θ then
            gnsLocalNonCoincState os d.deg (fun i => Curv.transform (euclidRot u φ) (d.ops i))
              (fun i => euclideanTransform (euclidRot u φ) 0 (d.X i))
              (inWedgeCone_euclidRot hu h.1 h.2 hθpi d.hCone).1
          else 0) =
          fun φ : Set.Icc (0 : ℝ) θ =>
            ∑ idx : (i : Fin d.deg) → Fin (k i),
              (∏ i : Fin d.deg, cf i (idx i) (euclidRot u φ.1)) •
                gnsLocalNonCoincState os d.deg (fun i => Q i (idx i)) (curve φ).1 (curve φ).2 := by
        funext φ
        change (if h : 0 ≤ φ.1 ∧ φ.1 ≤ θ then
            gnsLocalNonCoincState os d.deg (fun i => Curv.transform (euclidRot u φ.1) (d.ops i))
              (fun i => euclideanTransform (euclidRot u φ.1) 0 (d.X i))
              (inWedgeCone_euclidRot hu h.1 h.2 hθpi d.hCone).1
          else 0) = _
        rw [dite_eq_left ⟨φ.2.1, φ.2.2⟩]
        have h_ops : (fun i => Curv.transform (euclidRot u φ.1) (d.ops i)) =
            fun i => ∑ j : Fin (k i), cf i j (euclidRot u φ.1) • Q i j :=
          funext fun i => hQ i (euclidRot u φ.1) (euclidRot_orth hu φ.1) (euclidRot_det hu φ.1)
        rw [h_ops]
        exact gnsLocalNonCoincState_expand os k
          (fun i j => cf i j (euclidRot u φ.1)) Q (curve φ).1 (curve φ).2
      rw [h_eq]
      refine cont_finset_sum Finset.univ _ fun idx _ => continuous_smul.comp (Continuous.prodMk ?_ ?_)
      · exact cont_finset_prod Finset.univ (fun i (φ : Set.Icc (0 : ℝ) θ) => cf i (idx i) (euclidRot u φ.1))
          fun i _ => (hcf i (idx i)).comp (h_rot_cont.comp continuous_subtype_val)
      · rw [continuous_iff_continuousAt]; intro φ₀
        exact (gnsLocalNonCoincState_continuousOn os d.deg (fun i => Q i (idx i))
          (curve φ₀).1 (curve φ₀).2).comp h_curve_cont.continuousAt
    exact (h_single.const_smul c).congr fun φ hφ => by
      change (if h : 0 ≤ φ ∧ φ ≤ θ then coneRotRaw os hu h.1 h.2 hθpi (Finsupp.single d c) else 0) =
        c • (if h : 0 ≤ φ ∧ φ ≤ θ then
          gnsLocalNonCoincState os d.deg (fun i => Curv.transform (euclidRot u φ) (d.ops i))
            (fun i => euclideanTransform (euclidRot u φ) 0 (d.X i))
            (inWedgeCone_euclidRot hu h.1 h.2 hθpi d.hCone).1
        else 0)
      rw [dite_eq_left ⟨hφ.1, hφ.2⟩, dite_eq_left ⟨hφ.1, hφ.2⟩, coneRotRaw,
        Finsupp.linearCombination_single]; rfl

/-- **Well-definedness of `P(u, θ)` on `FormalConeState Curv u θ`**
    (dyadic induction on `[0, θ)` + endpoint continuity at `θ`!). -/
theorem coneRotRaw_eq_zero_of_eval_eq_zero
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi / 2)
    {ψ : FormalConeState Curv u θ} (h0 : coneEval os u θ ψ = 0)
    {φ : ℝ} (hφ0 : 0 ≤ φ) (hφθ : φ ≤ θ) :
    coneRotRaw os hu hφ0 hφθ hθpi ψ = 0 := by
  have h_ind : ∀ (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ θ * (1 - (1 / 2 : ℝ) ^ k)),
      coneRotRaw os hu ht0 (le_trans ht (by
        have : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
        nlinarith)) hθpi ψ = 0 := by
    intro k
    induction k with
    | zero =>
      intro t ht0 ht; have htz : t = 0 := by linarith
      subst htz; rw [coneRotRaw_zero, h0]
    | succ k ih =>
      intro t ht0 ht
      have ht_le_θ : t ≤ θ := by
        have : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
        nlinarith
      by_cases hhalf : t ≤ θ / 2
      · have h2t : 0 ≤ 2 * t ∧ 2 * t ≤ θ := ⟨by linarith, by linarith⟩
        have h_ip : inner ℂ (coneRotRaw os hu ht0 ht_le_θ hθpi ψ)
            (coneRotRaw os hu ht0 ht_le_θ hθpi ψ) = 0 := by
          rw [inner_coneRotRaw_eq os hu hθpi ht0 ht_le_θ ht0 ht_le_θ le_rfl hθ0
            h2t.1 h2t.2 (by ring) ψ ψ, coneRotRaw_zero, h0, inner_zero_left]
        exact inner_self_eq_zero (𝕜 := ℂ).mp h_ip
      · have hgt : θ / 2 < t := lt_of_not_ge hhalf
        set a : ℝ := 2 * t - θ
        have ha0 : 0 ≤ a := by linarith
        have ha_le : a ≤ θ * (1 - (1 / 2 : ℝ) ^ k) := by
          have hpow : 2 * (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k := by
            rw [pow_succ]; ring
          have h2 := mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 2)
          nlinarith
        have ha_le_θ : a ≤ θ := le_trans ha_le (by
          have : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
          nlinarith)
        have ha_zero : coneRotRaw os hu ha0 ha_le_θ hθpi ψ = 0 := ih ha0 ha_le
        have h_ip : inner ℂ (coneRotRaw os hu ht0 ht_le_θ hθpi ψ)
            (coneRotRaw os hu ht0 ht_le_θ hθpi ψ) = 0 := by
          rw [inner_coneRotRaw_eq os hu hθpi ht0 ht_le_θ ht0 ht_le_θ ha0 ha_le_θ
            hθ0 le_rfl (by dsimp [a]; ring) ψ ψ, ha_zero, inner_zero_left]
        exact inner_self_eq_zero (𝕜 := ℂ).mp h_ip
  rcases eq_or_lt_of_le hφθ with hφ_eq | hlt
  · subst φ
    rcases eq_or_lt_of_le hθ0 with hθ_eq | hθ_pos
    · subst θ; rw [coneRotRaw_zero, h0]
    · have h_cont := coneRotRaw_continuousOn os hu hθ0 hθpi ψ
      let F : ℝ → GNSLocalHilbert os := fun t =>
        if h : 0 ≤ t ∧ t ≤ θ then coneRotRaw os hu h.1 h.2 hθpi ψ else 0
      have h_lim : Tendsto F (𝓝[Set.Ioo 0 θ] θ) (𝓝 (F θ)) :=
        (h_cont θ ⟨hθ0, le_rfl⟩).mono Set.Ioo_subset_Icc_self
      have h_zero_ev : ∀ᶠ t in 𝓝[Set.Ioo 0 θ] θ, F t = 0 := by
        refine eventually_nhdsWithin_of_forall fun t ht => ?_
        have h_eq : F t = coneRotRaw os hu ht.1.le ht.2.le hθpi ψ := dite_eq_left ⟨ht.1.le, ht.2.le⟩
        rw [h_eq]
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr ht.2) hθ_pos)
          (by norm_num : (1 / 2 : ℝ) < 1)
        exact h_ind k ht.1.le (by have := (lt_div_iff₀ hθ_pos).mp hk; linarith)
      have h_zero_lim : Tendsto F (𝓝[Set.Ioo 0 θ] θ) (𝓝 0) :=
        tendsto_const_nhds.congr' (h_zero_ev.mono fun t ht => ht.symm)
      have h_ne : (𝓝[Set.Ioo 0 θ] θ).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hθ_pos.ne]; exact ⟨hθ0, le_rfl⟩)
      have hFθ : F θ = 0 := tendsto_nhds_unique h_lim h_zero_lim
      simpa [F, hθ0] using hFθ
  · have hθ_pos : 0 < θ := lt_of_le_of_lt hφ0 hlt
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hlt) hθ_pos)
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact h_ind k hφ0 (by have := (lt_div_iff₀ hθ_pos).mp hk; linarith)

/-- Well-defined local Euclidean rotation domain `𝒟(u, θ) ⊆ GNSLocalHilbert os` (`0 ≤ θ < π/2`),
    with `𝒟(u, 0) = ⊤` and `𝒟(u, θ) = range (coneEval u θ)` for `0 < θ < π/2`. -/
noncomputable def gnsRotDom
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (u : Fin 3 → ℝ) (θ : ℝ) : Submodule ℂ (GNSLocalHilbert os) :=
  if θ = 0 then ⊤
  else if 0 < θ ∧ θ < Real.pi / 2 then LinearMap.range (coneEval os u θ)
  else ⊥

theorem gnsRotDom_eq_range
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (u : Fin 3 → ℝ) {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi / 2) :
    gnsRotDom os u θ = LinearMap.range (coneEval os u θ) := by
  unfold gnsRotDom; rw [ite_eq_right h0.ne', ite_eq_left ⟨h0, hpi⟩]

/-- Well-defined local Euclidean rotation operator `P(u, θ) : 𝒟(u, θ) →ₗ[ℂ] GNSLocalHilbert os`. -/
noncomputable def gnsRotOp
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (u : Fin 3 → ℝ) (θ : ℝ) : gnsRotDom os u θ →ₗ[ℂ] GNSLocalHilbert os :=
  if h0 : θ = 0 then (gnsRotDom os u θ).subtype
  else if h : IsUnitVec3 u ∧ 0 < θ ∧ θ < Real.pi / 2 then
    { toFun := fun ψ =>
        let hmem : ψ.val ∈ LinearMap.range (coneEval os u θ) :=
          gnsRotDom_eq_range os u h.2.1 h.2.2 ▸ ψ.2
        coneRotRaw os h.1 h.2.1.le le_rfl h.2.2 (Classical.choose hmem)
      map_add' := fun φ ψ => by
        have hφ : φ.val ∈ LinearMap.range (coneEval os u θ) :=
          gnsRotDom_eq_range os u h.2.1 h.2.2 ▸ φ.2
        have hψ : ψ.val ∈ LinearMap.range (coneEval os u θ) :=
          gnsRotDom_eq_range os u h.2.1 h.2.2 ▸ ψ.2
        have hsum : (φ + ψ).val ∈ LinearMap.range (coneEval os u θ) :=
          gnsRotDom_eq_range os u h.2.1 h.2.2 ▸ (φ + ψ).2
        have hdiff : coneEval os u θ (Classical.choose hsum - (Classical.choose hφ + Classical.choose hψ)) = 0 := by
          rw [map_sub, map_add, Classical.choose_spec hsum, Classical.choose_spec hφ,
            Classical.choose_spec hψ]; change (φ.val + ψ.val) - (φ.val + ψ.val) = 0; abel
        have hz := coneRotRaw_eq_zero_of_eval_eq_zero os h.1 h.2.1.le h.2.2 hdiff h.2.1.le le_rfl
        rw [map_sub, map_add] at hz; exact sub_eq_zero.mp hz
      map_smul' := fun c ψ => by
        have hψ : ψ.val ∈ LinearMap.range (coneEval os u θ) :=
          gnsRotDom_eq_range os u h.2.1 h.2.2 ▸ ψ.2
        have hcψ : (c • ψ).val ∈ LinearMap.range (coneEval os u θ) :=
          gnsRotDom_eq_range os u h.2.1 h.2.2 ▸ (c • ψ).2
        have hdiff : coneEval os u θ (Classical.choose hcψ - c • Classical.choose hψ) = 0 := by
          rw [map_sub, map_smul, Classical.choose_spec hcψ, Classical.choose_spec hψ]
          change c • ψ.val - c • ψ.val = 0; abel
        have hz := coneRotRaw_eq_zero_of_eval_eq_zero os h.1 h.2.1.le h.2.2 hdiff h.2.1.le le_rfl
        rw [map_sub, map_smul] at hz; exact sub_eq_zero.mp hz }
  else 0

theorem gnsRotOp_apply_eval
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi / 2)
    (ψ : FormalConeState Curv u θ) :
    gnsRotOp os u θ ⟨coneEval os u θ ψ, by
      by_cases hz : θ = 0
      · subst hz; simp [gnsRotDom]
      · rw [gnsRotDom_eq_range os u (lt_of_le_of_ne hθ0 (Ne.symm hz)) hθpi]; exact ⟨ψ, rfl⟩⟩ =
    coneRotRaw os hu hθ0 le_rfl hθpi ψ := by
  by_cases hz : θ = 0
  · subst hz; unfold gnsRotOp; rw [dite_eq_left rfl]
    exact (coneRotRaw_zero os hu le_rfl hθpi ψ).symm
  · have hpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hz)
    unfold gnsRotOp; rw [dite_eq_right hz, dite_eq_left ⟨hu, hpos, hθpi⟩]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hmem : coneEval os u θ ψ ∈ LinearMap.range (coneEval os u θ) := ⟨ψ, rfl⟩
    have hdiff : coneEval os u θ (Classical.choose hmem - ψ) = 0 := by
      rw [map_sub, Classical.choose_spec hmem, sub_self]
    have hzero := coneRotRaw_eq_zero_of_eval_eq_zero os hu hpos.le hθpi hdiff hpos.le le_rfl
    rw [map_sub] at hzero; exact sub_eq_zero.mp hzero

theorem gnsRotDom_anti
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (u : Fin 3 → ℝ) {θ₁ θ₂ : ℝ} (h1 : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂) (h2 : θ₂ < Real.pi / 2) :
    gnsRotDom os u θ₂ ≤ gnsRotDom os u θ₁ := by
  by_cases hz1 : θ₁ = 0
  · subst hz1; simp [gnsRotDom]
  · have hpos1 : 0 < θ₁ := lt_of_le_of_ne h1 (Ne.symm hz1)
    have hpos2 : 0 < θ₂ := lt_of_lt_of_le hpos1 h12
    rw [gnsRotDom_eq_range os u hpos2 h2, gnsRotDom_eq_range os u hpos1 (lt_of_le_of_lt h12 h2)]
    rintro x ⟨ψ, rfl⟩
    exact ⟨coneFormalMono h12 hpos1.le h2 ψ, coneEval_coneFormalMono os h12 hpos1.le h2 ψ⟩

theorem gnsRotDom_dense
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) :
    Dense (⋃ θ : {θ : ℝ // 0 < θ ∧ θ < Real.pi / 2}, (gnsRotDom os u θ.val : Set (GNSLocalHilbert os))) := by
  let U : Submodule ℂ (GNSLocalHilbert os) :=
    Submodule.span ℂ (⋃ θ : {θ : ℝ // 0 < θ ∧ θ < Real.pi / 2},
      (gnsRotDom os u θ.val : Set (GNSLocalHilbert os)))
  have h_union_eq : (⋃ θ : {θ : ℝ // 0 < θ ∧ θ < Real.pi / 2},
      (gnsRotDom os u θ.val : Set (GNSLocalHilbert os))) = (U : Set (GNSLocalHilbert os)) := by
    ext x; constructor
    · intro hx; exact Submodule.subset_span hx
    · intro hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · intro y hy; exact hy
      · exact Set.mem_iUnion.mpr ⟨⟨Real.pi / 4, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
          (gnsRotDom os u (Real.pi / 4)).zero_mem⟩
      · intro x₁ x₂ _ _ h₁ h₂
        obtain ⟨⟨θ₁, h10, h1p⟩, hx₁⟩ := Set.mem_iUnion.mp h₁
        obtain ⟨⟨θ₂, h20, h2p⟩, hx₂⟩ := Set.mem_iUnion.mp h₂
        let θ := min θ₁ θ₂
        have hθ0 : 0 < θ := lt_min h10 h20
        have hθp : θ < Real.pi / 2 := lt_of_le_of_lt (min_le_left _ _) h1p
        refine Set.mem_iUnion.mpr ⟨⟨θ, hθ0, hθp⟩, ?_⟩
        exact (gnsRotDom os u θ).add_mem
          (gnsRotDom_anti os u hθ0.le (min_le_left _ _) h1p hx₁)
          (gnsRotDom_anti os u hθ0.le (min_le_right _ _) h2p hx₂)
      · intro c x₁ _ h₁
        obtain ⟨θ, hx₁⟩ := Set.mem_iUnion.mp h₁
        exact Set.mem_iUnion.mpr ⟨θ, (gnsRotDom os u θ.val).smul_mem c hx₁⟩
  rw [h_union_eq]
  have h_single_mem : ∀ (f : PositiveTimeTestData G Curv) (hf : isLocalTestData f),
      (⟨gnsSingleState os f, gnsSingleState_mem_localSubmodule os hf⟩ : GNSLocalHilbert os) ∈ U := by
    intro f hf
    obtain ⟨P, hf_eq⟩ := local_time_ordered_eq f hf
    choose θi hθi0 hθip hmemi using fun i : Fin f.deg => exists_rotCone_mem (f.h_pos i)
    let θ : ℝ := if h : (Finset.univ : Finset (Fin f.deg)).Nonempty then
        (Finset.univ.image θi).min' (h.image θi)
      else Real.pi / 4
    have hθ0 : 0 < θ := by
      dsimp [θ]; split_ifs with h
      · have hm := Finset.min'_mem (Finset.univ.image θi) (h.image θi)
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hm
        rcases hm with ⟨i, hi⟩; rw [← hi]; exact hθi0 i
      · linarith [Real.pi_pos]
    have hθp : θ < Real.pi / 2 := by
      dsimp [θ]; split_ifs with h
      · have hm := Finset.min'_mem (Finset.univ.image θi) (h.image θi)
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hm
        rcases hm with ⟨i, hi⟩; rw [← hi]; exact hθip i
      · linarith [Real.pi_pos]
    have h_all_cone : inWedgeCone u θ f.X := by
      have hnc : NonCoincidentPosTime f.X :=
        ⟨f.h_pos, fun i j hij heq => hij (f.h_order.2.injective (congrArg (fun v => toCoords v 0) heq))⟩
      refine ⟨hnc, fun i => rotCone_subset_wedgeCone hu hθ0.le hθp ?_⟩
      have hle : θ ≤ θi i := by
        have hne : (Finset.univ : Finset (Fin f.deg)).Nonempty := ⟨i, Finset.mem_univ i⟩
        dsimp [θ]; rw [dite_eq_left hne]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem θi (Finset.mem_univ i))
      have hm := hmemi i
      refine ⟨hm.1, ?_⟩
      have hsin_le : Real.sin θ ≤ Real.sin (θi i) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (hθip i).le hle
      have hcos_ge : Real.cos (θi i) ≤ Real.cos θ :=
        Real.cos_le_cos_of_nonneg_of_le_pi hθ0.le (by linarith [hθip i, Real.pi_pos]) hle
      have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le (by linarith)
      have hcos_pos : 0 < Real.cos (θi i) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθip i⟩
      have h1 : Real.sin θ ^ 2 * vec3Dot (spatialPart (toCoords (f.X i))) (spatialPart (toCoords (f.X i))) ≤
          Real.sin (θi i) ^ 2 * vec3Dot (spatialPart (toCoords (f.X i))) (spatialPart (toCoords (f.X i))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsin_nn hsin_le 2) (vec3Dot_self_nonneg _)
      have h2 : (Real.cos (θi i) * toCoords (f.X i) 0) ^ 2 ≤ (Real.cos θ * toCoords (f.X i) 0) ^ 2 :=
        pow_le_pow_left₀ (mul_pos hcos_pos hm.1).le (mul_le_mul_of_nonneg_right hcos_ge hm.1.le) 2
      linarith [hm.2]
    refine Submodule.subset_span (Set.mem_iUnion.mpr ⟨⟨θ, hθ0, hθp⟩, ?_⟩)
    rw [gnsRotDom_eq_range os u hθ0 hθp]
    refine ⟨Finsupp.single ⟨f.deg, P, f.X, h_all_cone⟩ 1, ?_⟩
    simp only [coneEval, Finsupp.linearCombination_single, one_smul]
    rw [gnsLocalNonCoincState_eq_single os P f.X f.h_order]
    apply Subtype.ext; dsimp [gnsLocalSingleState]; rw [← hf_eq]
  rw [dense_iff_closure_eq]
  refine Set.eq_univ_of_forall fun ψ => ?_
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp ψ.2 ε hε
  refine ⟨⟨y, Submodule.le_topologicalClosure _ hy_mem⟩, ?_, hy_dist⟩
  refine Submodule.span_induction
    (p := fun z hz => (⟨z, Submodule.le_topologicalClosure _ hz⟩ : GNSLocalHilbert os) ∈ U)
    ?_ ?_ ?_ ?_ hy_mem
  · rintro z ⟨f, hf, rfl⟩; exact h_single_mem f hf
  · exact U.zero_mem
  · intro x₁ x₂ _ _ hx₁ hx₂; exact U.add_mem hx₁ hx₂
  · intro c x₁ _ hx₁; exact U.smul_mem c hx₁

private def vacuum_coneTestData
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) (u : Fin 3 → ℝ) (θ : ℝ) :
    ConeTestData Curv u θ :=
  { deg := 0, ops := Fin.elim0, X := Fin.elim0
    hCone := ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩ }

private theorem coneEval_vacuum
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (u : Fin 3 → ℝ) (θ : ℝ) :
    coneEval os u θ (Finsupp.single (vacuum_coneTestData Curv u θ) 1) = gnsLocalVacuum os := by
  simp only [coneEval, Finsupp.linearCombination_single, one_smul, vacuum_coneTestData]
  rw [gnsLocalNonCoincState_eq_single os Fin.elim0 Fin.elim0 (vacuumTestData G Curv).h_order]
  apply Subtype.ext
  change gnsSingleState os (mkLocalTestData 0 Fin.elim0 Fin.elim0 _) =
    gnsSingleState os (vacuumTestData G Curv)
  congr 1; unfold mkLocalTestData vacuumTestData; congr 1
  funext i; exact Fin.elim0 i

private theorem rot3_maps_inWedgeCone
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R)
    {u : Fin 3 → ℝ} {θ : ℝ} {n : ℕ} {X : Fin n → EuclideanSpace4} (hX : inWedgeCone u θ X) :
    inWedgeCone (R.mulVec u) θ (fun i => euclideanTransform (embedSO3 R) 0 (X i)) := by
  refine ⟨⟨fun i => by rw [euclideanTransform_embedSO3_time]; exact hX.1.1 i,
    fun i j hij heq => hX.1.2 i j hij ?_⟩, fun i => ?_⟩
  · have h := congrArg (fun v => (embedSO3 R).transpose.mulVec (toCoords v)) heq
    dsimp only at h
    rw [euclideanTransform_zero_eq_ofCoords, euclideanTransform_zero_eq_ofCoords] at h
    change (embedSO3 R).transpose.mulVec ((embedSO3 R).mulVec (toCoords (X i))) =
      (embedSO3 R).transpose.mulVec ((embedSO3 R).mulVec (toCoords (X j))) at h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, embedSO3_orth hR,
      Matrix.one_mulVec, Matrix.one_mulVec] at h
    exact (WithLp.equiv 2 (Fin 4 → ℝ)).injective h
  · have hdot : vec3Dot (R.mulVec u) (R.mulVec (spatialPart (toCoords (X i)))) =
        vec3Dot u (spatialPart (toCoords (X i))) := by
      calc dotProduct (R.mulVec u) (R.mulVec (spatialPart (toCoords (X i))))
          = dotProduct u (R.transpose.mulVec (R.mulVec (spatialPart (toCoords (X i))))) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
        _ = dotProduct u ((R.transpose * R).mulVec (spatialPart (toCoords (X i)))) := by
            rw [Matrix.mulVec_mulVec]
        _ = dotProduct u (spatialPart (toCoords (X i))) := by rw [hR.1, Matrix.one_mulVec]
    refine ⟨by rw [euclideanTransform_embedSO3_time]; exact (hX.2 i).1, ?_⟩
    rw [euclideanTransform_embedSO3_time, euclideanTransform_embedSO3_spatial, hdot]
    exact (hX.2 i).2

private theorem trans_maps_inWedgeCone
    {u : Fin 3 → ℝ} {θ : ℝ} {t : ℝ} (ht : 0 ≤ t) (a : Fin 3 → ℝ)
    (ht' : 0 ≤ (euclidRot u θ).mulVec (join4 t a) 0)
    {n : ℕ} {X : Fin n → EuclideanSpace4} (hX : inWedgeCone u θ X) :
    inWedgeCone u θ (fun i => euclideanShift t 0 X i + Track3Spatial.spatialVec a) := by
  have hshift : ∀ i, toCoords (euclideanShift t 0 X i + Track3Spatial.spatialVec a) =
      fun μ => toCoords (X i) μ + join4 t a μ := fun i => by
    ext μ; fin_cases μ
    · change toCoords (X i) 0 + t + 0 = toCoords (X i) 0 + t; ring
    · change toCoords (X i) 1 + 0 + a 0 = toCoords (X i) 1 + a 0; ring
    · change toCoords (X i) 2 + 0 + a 1 = toCoords (X i) 2 + a 1; ring
    · change toCoords (X i) 3 + 0 + a 2 = toCoords (X i) 3 + a 2; ring
  have h_edge : 0 ≤ Real.cos θ * t - Real.sin θ * vec3Dot u a := by
    rwa [euclidRot_mulVec_time (u := u) θ (join4 t a), join4_zero, spatialPart_join4] at ht'
  refine ⟨⟨fun i => by rw [hshift i]; change 0 < toCoords (X i) 0 + t; linarith [hX.1.1 i],
    fun i j hij heq => hX.1.2 i j hij ?_⟩, fun i => ?_⟩
  · apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective; funext μ
    have hμ := congrFun ((hshift i).symm.trans ((congrArg toCoords heq).trans (hshift j))) μ
    exact add_right_cancel hμ
  · refine ⟨by rw [hshift i]; change 0 < toCoords (X i) 0 + t; linarith [(hX.2 i).1], ?_⟩
    have hsp : spatialPart (toCoords (euclideanShift t 0 X i + Track3Spatial.spatialVec a)) =
        spatialPart (toCoords (X i)) + a := by
      ext j; dsimp [spatialPart]; rw [hshift i]; rfl
    have ht_eq : toCoords (euclideanShift t 0 X i + Track3Spatial.spatialVec a) 0 = toCoords (X i) 0 + t := by
      rw [hshift i]; rfl
    rw [ht_eq, hsp]
    have h_add : vec3Dot u (spatialPart (toCoords (X i)) + a) =
        vec3Dot u (spatialPart (toCoords (X i))) + vec3Dot u a := by
      rw [vec3Dot_comm, vec3Dot_add_left, vec3Dot_comm _ u, vec3Dot_comm _ u]
    rw [h_add]; linarith [(hX.2 i).2]

set_option maxHeartbeats 400000 in
/-- **Concrete `OSPositiveISO4Rep` on `GNSLocalHilbert os`**:
    constructs the full Klein–Landau (1983) Part III structure directly from ANY
    `os : OsterwalderSchraderYangMills G Curv` with zero `sorry` and zero extra hypotheses! -/
noncomputable def gnsOSPositiveISO4Rep
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    OSPositiveISO4Rep (GNSLocalHilbert os) where
  T := gnsLocalSemigroup os
  T_zero := fun x => by
    change (gnsLocalSemigroup os 0 le_rfl) x = x
    rw [gnsLocalSemigroup_zero]; rfl
  T_add := fun h1 h2 x => congrArg (fun T => T x) (gnsLocalSemigroup_add os _ _ h1 h2)
  T_symm := fun ht x y => (gnsLocalSemigroup_inner_symm os _ ht x y).symm
  T_norm_le_one := fun ht x => by
    exact (ContinuousLinearMap.le_opNorm _ x).trans
      ((mul_le_mul_of_nonneg_right (gnsLocalSemigroup_norm_le_one os _ ht) (norm_nonneg x)).trans_eq (one_mul _))
  T_cont := fun x => gnsLocalSemigroup_continuousOn os x
  U_space := gnsLocalSpatialTrans os
  U_space_zero := gnsLocalSpatialTrans_zero os
  U_space_add := gnsLocalSpatialTrans_add os
  U_space_cont := gnsLocalSpatialTrans_continuous os
  U_space_comm_T := fun a _ ht x => gnsLocalSpatialTrans_comm_semigroup os a _ ht x
  V_rot3 := gnsLocalRot3 os
  V_rot3_mul := fun h1 h2 _ x => gnsLocalRot3_mul os h1 h2 x
  V_rot3_comm_T := fun hR _ ht x => gnsLocalRot3_comm_semigroup os hR _ ht x
  V_rot3_intertwine_space := fun hR a x => gnsLocalRot3_intertwine_spatialTrans os hR a x
  Ω := gnsLocalVacuum os
  Ω_norm := norm_gnsLocalVacuum os
  T_Ω := fun ht => gnsLocalSemigroup_vacuum os _ ht
  U_space_Ω := gnsLocalSpatialTrans_vacuum os
  V_rot3_Ω := fun hR => gnsLocalRot3_vacuum os _ hR
  rotDom := gnsRotDom os
  rotOp := gnsRotOp os
  rotDom_zero := fun _ => by simp [gnsRotDom]
  rotOp_zero := fun _ f => by unfold gnsRotOp; rw [dite_eq_left rfl]; rfl
  rotDom_anti := fun {_} _ _ _ h1 h12 h2 => gnsRotDom_anti os _ h1 h12 h2
  rotOp_mem_dom := by
    intro u hu θ₁ θ₂ h1 h2 hsum f hf
    by_cases hz1 : θ₁ = 0
    · subst hz1; simp [gnsRotDom]
    · have hpos1 : 0 < θ₁ := lt_of_le_of_ne h1 (Ne.symm hz1)
      have hpos_sum : 0 < θ₁ + θ₂ := by linarith
      have hf' : f ∈ LinearMap.range (coneEval os u (θ₁ + θ₂)) :=
        gnsRotDom_eq_range os u hpos_sum hsum ▸ hf
      rcases hf' with ⟨ψ, rfl⟩
      rw [show (⟨coneEval os u (θ₁ + θ₂) ψ, _⟩ : gnsRotDom os u θ₂) =
        ⟨coneEval os u θ₂ (coneFormalMono (by linarith) h2 (by linarith) ψ), by
          by_cases hz2 : θ₂ = 0
          · subst hz2; simp [gnsRotDom]
          · rw [gnsRotDom_eq_range os u (lt_of_le_of_ne h2 (Ne.symm hz2)) (by linarith)]
            exact ⟨_, rfl⟩⟩ from
        Subtype.ext (coneEval_coneFormalMono os (by linarith) h2 hsum ψ).symm]
      rw [gnsRotOp_apply_eval os hu h2 (by linarith)]
      rw [gnsRotDom_eq_range os u hpos1 (by linarith)]
      refine ⟨coneFormalMono (by linarith) hpos1.le (by linarith)
        (coneFormalRot hu h2 (by linarith) hsum ψ), ?_⟩
      rw [coneEval_coneFormalMono, coneEval_coneFormalRot]
      refine Finsupp.induction_linear ψ (by simp) (fun a b ha hb => by
        rw [map_add, map_add, map_add, ha, hb]) ?_
      intro d c; simp [coneFormalMono, coneRotRaw, Finsupp.linearCombination_single, coneTestDataRot]
  rotOp_add := by
    intro u hu θ₁ θ₂ h1 h2 hsum f hf
    by_cases hz1 : θ₁ = 0
    · subst hz1
      have h_eq_ang : ∀ {a b : ℝ} (hab : a = b) (h : f ∈ gnsRotDom os u a),
          gnsRotOp os u a ⟨f, h⟩ = gnsRotOp os u b ⟨f, hab ▸ h⟩ := by
        rintro a b rfl h; rfl
      unfold gnsRotOp; rw [dite_eq_left rfl]
      exact h_eq_ang (zero_add θ₂).symm _
    · have hpos1 : 0 < θ₁ := lt_of_le_of_ne h1 (Ne.symm hz1)
      have hpos_sum : 0 < θ₁ + θ₂ := by linarith
      rw [gnsRotDom_eq_range os u hpos_sum hsum] at hf
      rcases hf with ⟨ψ, rfl⟩
      have h_inner_eq : gnsRotOp os u θ₂ ⟨coneEval os u (θ₁ + θ₂) ψ,
          gnsRotDom_anti os u h2 (by linarith) hsum (by rw [gnsRotDom_eq_range os u hpos_sum hsum]; exact ⟨ψ, rfl⟩)⟩ =
          coneEval os u θ₁ (coneFormalMono (by linarith) hpos1.le (by linarith)
            (coneFormalRot hu h2 (by linarith) hsum ψ)) := by
        rw [show (⟨coneEval os u (θ₁ + θ₂) ψ, _⟩ : gnsRotDom os u θ₂) =
          ⟨coneEval os u θ₂ (coneFormalMono (by linarith) h2 hsum ψ), by
            by_cases hz2 : θ₂ = 0
            · subst hz2; simp [gnsRotDom]
            · rw [gnsRotDom_eq_range os u (lt_of_le_of_ne h2 (Ne.symm hz2)) (by linarith)]
              exact ⟨_, rfl⟩⟩ from
          Subtype.ext (coneEval_coneFormalMono os (by linarith) h2 hsum ψ).symm]
        rw [gnsRotOp_apply_eval os hu h2 (by linarith), coneEval_coneFormalMono, coneEval_coneFormalRot]
        refine Finsupp.induction_linear ψ (by simp) (fun a b ha hb => by
          rw [map_add, map_add, ha, hb, ← map_add]) ?_
        intro d c; simp [coneFormalMono, coneRotRaw, Finsupp.linearCombination_single, coneTestDataRot]
      rw [show (⟨gnsRotOp os u θ₂ ⟨coneEval os u (θ₁ + θ₂) ψ, _⟩, _⟩ : gnsRotDom os u θ₁) =
        ⟨coneEval os u θ₁ (coneFormalMono (by linarith) hpos1.le (by linarith)
          (coneFormalRot hu h2 (by linarith) hsum ψ)), by
            rw [gnsRotDom_eq_range os u hpos1 (by linarith)]; exact ⟨_, rfl⟩⟩ from
        Subtype.ext h_inner_eq]
      rw [gnsRotOp_apply_eval os hu h1 (by linarith), gnsRotOp_apply_eval os hu hpos_sum.le hsum]
      have h_mono_rot : coneRotRaw os hu h1 le_rfl (by linarith)
          (coneFormalMono (by linarith) hpos1.le (by linarith)
            (coneFormalRot hu h2 (by linarith) hsum ψ)) =
          coneRotRaw os hu h1 (by linarith) (by linarith)
            (coneFormalRot hu h2 (by linarith) hsum ψ) := by
        refine Finsupp.induction_linear ψ (by simp) (fun a b ha hb => by
          rw [map_add, map_add, map_add, ha, hb, ← map_add, ← map_add]) ?_
        intro d c; simp [coneFormalMono, coneFormalRot, coneRotRaw, Finsupp.linearCombination_single, coneTestDataRot]
      rw [h_mono_rot]
      exact coneRotRaw_add os hu h1 h2 le_rfl hsum ψ
  rotOp_symm := by
    intro u hu θ h0 hθ f g
    by_cases hz : θ = 0
    · subst hz; unfold gnsRotOp; rw [dite_eq_left rfl]; rfl
    · have hpos : 0 < θ := lt_of_le_of_ne h0 (Ne.symm hz)
      have hf : f.val ∈ LinearMap.range (coneEval os u θ) :=
        gnsRotDom_eq_range os u hpos hθ ▸ f.2
      have hg : g.val ∈ LinearMap.range (coneEval os u θ) :=
        gnsRotDom_eq_range os u hpos hθ ▸ g.2
      rcases hf with ⟨ψf, hψf⟩; rcases hg with ⟨ψg, hψg⟩
      rw [show f = ⟨coneEval os u θ ψf, by rw [gnsRotDom_eq_range os u hpos hθ]; exact ⟨ψf, rfl⟩⟩ from
        Subtype.ext hψf.symm,
        show g = ⟨coneEval os u θ ψg, by rw [gnsRotDom_eq_range os u hpos hθ]; exact ⟨ψg, rfl⟩⟩ from
        Subtype.ext hψg.symm,
        gnsRotOp_apply_eval os hu h0 hθ ψf, gnsRotOp_apply_eval os hu h0 hθ ψg]
      exact coneRotRaw_symm os hu h0 le_rfl hθ ψf ψg
  rotDom_dense := fun hu => gnsRotDom_dense os hu
  rotOp_continuousOn_Ico := by
    intro u hu θ h0 hθ f hf
    rw [gnsRotDom_eq_range os u h0 hθ] at hf
    rcases hf with ⟨ψ, rfl⟩
    refine ((coneRotRaw_continuousOn os hu h0.le hθ ψ).mono Set.Ico_subset_Icc_self).congr ?_
    intro φ hφ
    dsimp only []
    have hφ_le : φ ≤ θ := hφ.2.le
    have hφ_pi : φ < Real.pi / 2 := lt_of_lt_of_le hφ.2 hθ.le
    rw [dite_eq_left ⟨hφ.1, hφ_le⟩]
    rw [show (⟨coneEval os u θ ψ, _⟩ : gnsRotDom os u φ) =
      ⟨coneEval os u φ (coneFormalMono hφ_le hφ.1 hθ ψ), by
        by_cases hz : φ = 0
        · subst hz; simp [gnsRotDom]
        · rw [gnsRotDom_eq_range os u (lt_of_le_of_ne hφ.1 (Ne.symm hz)) hφ_pi]
          exact ⟨_, rfl⟩⟩ from Subtype.ext (coneEval_coneFormalMono os hφ_le hφ.1 hθ ψ).symm]
    rw [gnsRotOp_apply_eval os hu hφ.1 hφ_pi]
    refine Finsupp.induction_linear ψ (by simp [hφ.1, hφ_le]) (fun a b ha hb => by
      simp only [hφ.1, hφ_le, and_self, dite_true, map_add] at ha hb ⊢
      rw [ha, hb]) ?_
    intro d c; simp [hφ.1, hφ_le, coneFormalMono, coneRotRaw, Finsupp.linearCombination_single, coneTestDataRot]
  rotDom_covariant_rot3 := by
    intro R hR u hu θ h0 hθ f hf
    by_cases hz : θ = 0
    · subst hz; simp [gnsRotDom]
    · have hpos : 0 < θ := lt_of_le_of_ne h0 (Ne.symm hz)
      rw [gnsRotDom_eq_range os u hpos hθ] at hf
      rcases hf with ⟨ψ, rfl⟩
      rw [gnsRotDom_eq_range os (R.mulVec u) hpos hθ]
      refine ⟨Finsupp.lmapDomain ℂ ℂ (fun d =>
        { deg := d.deg
          ops := fun i => Curv.transform (embedSO3 R) (d.ops i)
          X := fun i => euclideanTransform (embedSO3 R) 0 (d.X i)
          hCone := rot3_maps_inWedgeCone hR d.hCone }) ψ, ?_⟩
      refine Finsupp.induction_linear ψ (by simp) (fun a b ha hb => by
        rw [map_add, map_add, ha, hb, ← map_add, ← map_add]) ?_
      intro d c
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, coneEval,
        Finsupp.linearCombination_single, map_smul]
      congr 1; exact (gnsLocalRot3_apply_nonCoinc os hR d.ops d.X d.hCone.1).symm
  rotOp_covariant_rot3 := by
    intro R hR u hu θ h0 hθ f
    by_cases hz : θ = 0
    · subst hz; simp only [gnsRotOp, ↓reduceDIte, Submodule.coe_subtype]
    · have hpos : 0 < θ := lt_of_le_of_ne h0 (Ne.symm hz)
      have hf : f.val ∈ LinearMap.range (coneEval os u θ) :=
        gnsRotDom_eq_range os u hpos hθ ▸ f.2
      rcases hf with ⟨ψ, hψ⟩
      let mapR : FormalConeState Curv u θ →ₗ[ℂ] FormalConeState Curv (R.mulVec u) θ :=
        Finsupp.lmapDomain ℂ ℂ fun d =>
          { deg := d.deg
            ops := fun i => Curv.transform (embedSO3 R) (d.ops i)
            X := fun i => euclideanTransform (embedSO3 R) 0 (d.X i)
            hCone := rot3_maps_inWedgeCone hR d.hCone }
      have h_eval_R : ∀ φ : FormalConeState Curv u θ,
          coneEval os (R.mulVec u) θ (mapR φ) = gnsLocalRot3 os R hR (coneEval os u θ φ) := by
        intro φ; refine Finsupp.induction_linear φ (by simp) (fun a b ha hb => by simp [map_add, ha, hb]) ?_
        intro d c
        simp only [mapR, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, coneEval,
          Finsupp.linearCombination_single, map_smul]
        congr 1; exact (gnsLocalRot3_apply_nonCoinc os hR d.ops d.X d.hCone.1).symm
      rw [show f = ⟨coneEval os u θ ψ, by rw [gnsRotDom_eq_range os u hpos hθ]; exact ⟨ψ, rfl⟩⟩ from
        Subtype.ext hψ.symm]
      rw [show (⟨gnsLocalRot3 os R hR (coneEval os u θ ψ), _⟩ : gnsRotDom os (R.mulVec u) θ) =
        ⟨coneEval os (R.mulVec u) θ (mapR ψ), by
          rw [gnsRotDom_eq_range os (R.mulVec u) hpos hθ]; exact ⟨mapR ψ, rfl⟩⟩ from
        Subtype.ext (h_eval_R ψ).symm]
      rw [gnsRotOp_apply_eval os hu h0 hθ ψ,
        gnsRotOp_apply_eval os (isUnitVec3_rot3 hR.1 hu) h0 hθ (mapR ψ)]
      refine Finsupp.induction_linear ψ (by simp) (fun a b ha hb => by
        rw [map_add, map_add, ha, hb, ← map_add, ← mapR.map_add]) ?_
      intro d c
      simp only [mapR, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, coneRotRaw,
        Finsupp.linearCombination_single, map_smul]
      congr 1
      rw [gnsLocalRot3_apply_nonCoinc os hR]
      dsimp [coneTestDataRot]
      have h_conj : embedSO3 R * euclidRot u θ = euclidRot (R.mulVec u) θ * embedSO3 R := by
        have hmul := congrArg (· * embedSO3 R) (euclidRot_conj_rot3 hR u θ)
        rw [Matrix.mul_assoc, Matrix.mul_assoc,
          show (embedSO3 R).transpose * embedSO3 R = 1 from embedSO3_orth hR, Matrix.mul_one] at hmul
        exact hmul
      have h_ops : (fun i => Curv.transform (embedSO3 R) (Curv.transform (euclidRot u θ) (d.ops i))) =
          fun i => Curv.transform (euclidRot (R.mulVec u) θ) (Curv.transform (embedSO3 R) (d.ops i)) := by
        ext i; rw [← LinearMap.comp_apply,
          ← Curv.transform_euclid_mul _ _ (embedSO3_orth hR) (euclidRot_orth hu θ),
          h_conj,
          Curv.transform_euclid_mul _ _ (euclidRot_orth (isUnitVec3_rot3 hR.1 hu) θ) (embedSO3_orth hR),
          LinearMap.comp_apply]
      have h_X : (fun i => euclideanTransform (embedSO3 R) 0 (euclideanTransform (euclidRot u θ) 0 (d.X i))) =
          fun i => euclideanTransform (euclidRot (R.mulVec u) θ) 0 (euclideanTransform (embedSO3 R) 0 (d.X i)) := by
        funext i; rw [euclideanTransform_comp, euclideanTransform_comp, h_conj]
      refine gnsLocalHilbert_ext_single os fun m ops₂ Y hY => ?_
      exact (inner_gnsLocalNonCoincState_single os _ _ _ _ _ _).trans <|
        (by rw [h_ops, h_X] : sesqOSHermPair os _ ops₂ _ Y = sesqOSHermPair os _ ops₂ _ Y).trans
          (inner_gnsLocalNonCoincState_single os _ _ _ _ _ _).symm
  Ω_mem_rotDom := by
    intro u hu θ h0 hθ
    by_cases hz : θ = 0
    · subst hz; simp [gnsRotDom]
    · rw [gnsRotDom_eq_range os u (lt_of_le_of_ne h0 (Ne.symm hz)) hθ]
      exact ⟨Finsupp.single (vacuum_coneTestData Curv u θ) 1, coneEval_vacuum os u θ⟩
  rotOp_Ω := by
    intro u hu θ h0 hθ
    let vd : ConeTestData Curv u θ := vacuum_coneTestData Curv u θ
    have h_vac : coneEval os u θ (Finsupp.single vd 1) = gnsLocalVacuum os :=
      coneEval_vacuum os u θ
    have hΩ_mem : gnsLocalVacuum os ∈ gnsRotDom os u θ := by
      by_cases hz : θ = 0
      · subst hz; simp [gnsRotDom]
      · rw [gnsRotDom_eq_range os u (lt_of_le_of_ne h0 (Ne.symm hz)) hθ]
        exact ⟨Finsupp.single vd 1, h_vac⟩
    have h_lhs : gnsRotOp os u θ ⟨gnsLocalVacuum os, hΩ_mem⟩ =
        coneRotRaw os hu h0 le_rfl hθ (Finsupp.single vd 1) := by
      have hc_mem : coneEval os u θ (Finsupp.single vd 1) ∈ gnsRotDom os u θ :=
        h_vac.symm ▸ hΩ_mem
      have h_sub : (⟨gnsLocalVacuum os, hΩ_mem⟩ : gnsRotDom os u θ) =
          ⟨coneEval os u θ (Finsupp.single vd 1), hc_mem⟩ := Subtype.ext h_vac.symm
      rw [h_sub]
      exact gnsRotOp_apply_eval os hu h0 hθ (Finsupp.single vd 1)
    rw [h_lhs]
    simp only [coneRotRaw, Finsupp.linearCombination_single, one_smul]
    refine gnsLocalHilbert_ext_single os fun m ops₂ Y hY => ?_
    have h_rot_ops : (coneTestDataRot hu h0 le_rfl hθ vd).ops = fun i => i.elim0 :=
      funext fun i => i.elim0
    have h_rot_X : (coneTestDataRot hu h0 le_rfl hθ vd).X = fun i => i.elim0 :=
      funext fun i => i.elim0
    refine (inner_gnsLocalNonCoincState_single os
      (coneTestDataRot hu h0 le_rfl hθ vd).ops ops₂
      (coneTestDataRot hu h0 le_rfl hθ vd).X Y
      (coneTestDataRot hu h0 le_rfl hθ vd).hCone.1 hY).trans ?_
    rw [h_rot_ops, h_rot_X]
    have hv : gnsLocalVacuum os =
        gnsLocalSingleState os 0 (fun i => i.elim0) (fun i => i.elim0)
          (vacuumTestData G Curv).h_order := by
      apply Subtype.ext; apply congrArg (gnsSingleState os)
      dsimp [vacuumTestData, mkLocalTestData]
      congr 1; funext i; exact i.elim0
    rw [hv]
    exact (inner_gnsLocalSingleState_eq os (fun i : Fin 0 => i.elim0) ops₂
      (fun i : Fin 0 => i.elim0) Y (vacuumTestData G Curv).h_order hY).symm
  rotDom_trans := by
    intro u hu θ h0 hθ t ht a ht' f hf
    by_cases hz : θ = 0
    · subst hz; simp [gnsRotDom]
    · have hpos : 0 < θ := lt_of_le_of_ne h0 (Ne.symm hz)
      rw [gnsRotDom_eq_range os u hpos hθ] at hf
      rcases hf with ⟨ψ, rfl⟩
      rw [gnsRotDom_eq_range os u hpos hθ]
      let mapT : FormalConeState Curv u θ →ₗ[ℂ] FormalConeState Curv u θ :=
        Finsupp.lmapDomain ℂ ℂ fun d =>
          { deg := d.deg, ops := d.ops
            X := fun i => euclideanShift t 0 d.X i + Track3Spatial.spatialVec a
            hCone := trans_maps_inWedgeCone ht a ht' d.hCone }
      refine ⟨mapT ψ, ?_⟩
      refine Finsupp.induction_linear ψ (by simp) (fun p q hp hq => by simp [map_add, hp, hq]) ?_
      intro d c
      simp only [mapT, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, coneEval,
        Finsupp.linearCombination_single, map_smul]
      congr 1
      rw [gnsLocalSpatialTrans_apply_nonCoinc os a, gnsLocalSemigroup_apply_nonCoinc os t ht]
      refine gnsLocalHilbert_ext_single os fun m ops₂ Y hY => ?_
      rw [inner_gnsLocalNonCoincState_single, inner_gnsLocalNonCoincState_single]
      have h_eq_X : (fun i => euclideanShift t 0 (fun j => d.X j + Track3Spatial.spatialVec a) i) =
          fun i => euclideanShift t 0 d.X i + Track3Spatial.spatialVec a := by
        funext i; apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective; funext μ
        fin_cases μ
        · change toCoords (d.X i) 0 + 0 + t = toCoords (d.X i) 0 + t + 0; ring
        · change toCoords (d.X i) 1 + a 0 + 0 = toCoords (d.X i) 1 + 0 + a 0; ring
        · change toCoords (d.X i) 2 + a 1 + 0 = toCoords (d.X i) 2 + 0 + a 1; ring
        · change toCoords (d.X i) 3 + a 2 + 0 = toCoords (d.X i) 3 + 0 + a 2; ring
      change sesqOSHermPair os d.ops ops₂
          (fun i => euclideanShift t 0 d.X i + Track3Spatial.spatialVec a) Y =
        sesqOSHermPair os d.ops ops₂
          (fun i => euclideanShift t 0 (fun j => d.X j + Track3Spatial.spatialVec a) i) Y
      rw [h_eq_X]
  rotOp_intertwine_trans := by
    intro u hu θ h0 hθ t ht a ht' f
    by_cases hz : θ = 0
    · subst hz
      simp only [gnsRotOp, ↓reduceDIte, Submodule.coe_subtype]
      have h0' : (euclidRot u 0).mulVec (join4 t a) 0 = t := by
        rw [euclidRot_zero, Matrix.one_mulVec]; rfl
      have ha' : spatialPart ((euclidRot u 0).mulVec (join4 t a)) = a := by
        rw [euclidRot_zero, Matrix.one_mulVec]; rfl
      have h_eq_t : ∀ {s₁ s₂ : ℝ} (hs : s₁ = s₂) (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂),
          gnsLocalSemigroup os s₁ h1 = gnsLocalSemigroup os s₂ h2 := by
        rintro s _ rfl _ _; rfl
      rw [h_eq_t h0'.symm ht ht', ha']
    · have hpos : 0 < θ := lt_of_le_of_ne h0 (Ne.symm hz)
      have hf : f.val ∈ LinearMap.range (coneEval os u θ) :=
        gnsRotDom_eq_range os u hpos hθ ▸ f.2
      rcases hf with ⟨ψ, hψ⟩
      let mapT : FormalConeState Curv u θ →ₗ[ℂ] FormalConeState Curv u θ :=
        Finsupp.lmapDomain ℂ ℂ fun d =>
          { deg := d.deg, ops := d.ops
            X := fun i => euclideanShift t 0 d.X i + Track3Spatial.spatialVec a
            hCone := trans_maps_inWedgeCone ht a ht' d.hCone }
      have h_eval_T : ∀ φ : FormalConeState Curv u θ,
          coneEval os u θ (mapT φ) =
            gnsLocalSemigroup os t ht (gnsLocalSpatialTrans os a (coneEval os u θ φ)) := by
        intro φ; refine Finsupp.induction_linear φ (by simp) (fun p q hp hq => by simp [map_add, hp, hq]) ?_
        intro d c
        simp only [mapT, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, coneEval,
          Finsupp.linearCombination_single, map_smul]
        congr 1
        rw [gnsLocalSpatialTrans_apply_nonCoinc os a, gnsLocalSemigroup_apply_nonCoinc os t ht]
        refine gnsLocalHilbert_ext_single os fun m ops₂ Y hY => ?_
        rw [inner_gnsLocalNonCoincState_single, inner_gnsLocalNonCoincState_single]
        have h_eq_X : (fun i => euclideanShift t 0 (fun j => d.X j + Track3Spatial.spatialVec a) i) =
            fun i => euclideanShift t 0 d.X i + Track3Spatial.spatialVec a := by
          funext i; apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective; funext μ
          fin_cases μ
          · change toCoords (d.X i) 0 + 0 + t = toCoords (d.X i) 0 + t + 0; ring
          · change toCoords (d.X i) 1 + a 0 + 0 = toCoords (d.X i) 1 + 0 + a 0; ring
          · change toCoords (d.X i) 2 + a 1 + 0 = toCoords (d.X i) 2 + 0 + a 1; ring
          · change toCoords (d.X i) 3 + a 2 + 0 = toCoords (d.X i) 3 + 0 + a 2; ring
        change sesqOSHermPair os d.ops ops₂
            (fun i => euclideanShift t 0 d.X i + Track3Spatial.spatialVec a) Y =
          sesqOSHermPair os d.ops ops₂
            (fun i => euclideanShift t 0 (fun j => d.X j + Track3Spatial.spatialVec a) i) Y
        rw [h_eq_X]
      rw [show f = ⟨coneEval os u θ ψ, by rw [gnsRotDom_eq_range os u hpos hθ]; exact ⟨ψ, rfl⟩⟩ from
        Subtype.ext hψ.symm]
      rw [show (⟨gnsLocalSemigroup os t ht (gnsLocalSpatialTrans os a (coneEval os u θ ψ)), _⟩ :
        gnsRotDom os u θ) =
        ⟨coneEval os u θ (mapT ψ), by rw [gnsRotDom_eq_range os u hpos hθ]; exact ⟨mapT ψ, rfl⟩⟩ from
        Subtype.ext (h_eval_T ψ).symm]
      rw [gnsRotOp_apply_eval os hu h0 hθ (mapT ψ), gnsRotOp_apply_eval os hu h0 hθ ψ]
      refine Finsupp.induction_linear ψ (by simp) (fun p q hp hq => by simp [map_add, hp, hq]) ?_
      intro d c
      simp only [mapT, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, coneRotRaw,
        Finsupp.linearCombination_single, map_smul]
      congr 1
      rw [gnsLocalSpatialTrans_apply_nonCoinc os _, gnsLocalSemigroup_apply_nonCoinc os _ ht']
      refine gnsLocalHilbert_ext_single os fun m ops₂ Y hY => ?_
      rw [inner_gnsLocalNonCoincState_single, inner_gnsLocalNonCoincState_single]
      have h_X : (fun i => euclideanTransform (euclidRot u θ) 0 (euclideanShift t 0 d.X i + Track3Spatial.spatialVec a)) =
          fun i => euclideanShift ((euclidRot u θ).mulVec (join4 t a) 0) 0
            (fun j => euclideanTransform (euclidRot u θ) 0 (d.X j) +
              Track3Spatial.spatialVec (spatialPart ((euclidRot u θ).mulVec (join4 t a)))) i := by
        funext i; apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective; funext μ
        have h_add : toCoords (euclideanShift t 0 d.X i + Track3Spatial.spatialVec a) =
            toCoords (d.X i) + join4 t a := by
          funext ν; fin_cases ν
          · change toCoords (d.X i) 0 + t + 0 = toCoords (d.X i) 0 + t; ring
          · change toCoords (d.X i) 1 + 0 + a 0 = toCoords (d.X i) 1 + a 0; ring
          · change toCoords (d.X i) 2 + 0 + a 1 = toCoords (d.X i) 2 + a 1; ring
          · change toCoords (d.X i) 3 + 0 + a 2 = toCoords (d.X i) 3 + a 2; ring
        have hL : toCoords (euclideanTransform (euclidRot u θ) 0
            (euclideanShift t 0 d.X i + Track3Spatial.spatialVec a)) μ =
            (euclidRot u θ).mulVec (toCoords (d.X i)) μ + (euclidRot u θ).mulVec (join4 t a) μ := by
          rw [euclideanTransform_zero_eq_ofCoords, h_add, Matrix.mulVec_add]; rfl
        have hR : toCoords (euclideanShift ((euclidRot u θ).mulVec (join4 t a) 0) 0
            (fun j => euclideanTransform (euclidRot u θ) 0 (d.X j) +
              Track3Spatial.spatialVec (spatialPart ((euclidRot u θ).mulVec (join4 t a)))) i) μ =
            (euclidRot u θ).mulVec (toCoords (d.X i)) μ + (euclidRot u θ).mulVec (join4 t a) μ := by
          fin_cases μ
          · change toCoords (euclideanTransform (euclidRot u θ) 0 (d.X i)) 0 + 0 +
              (euclidRot u θ).mulVec (join4 t a) 0 = _
            rw [euclideanTransform_zero_eq_ofCoords]
            simp only [toCoords, ofCoords, Equiv.apply_symm_apply, add_zero]; rfl
          · change toCoords (euclideanTransform (euclidRot u θ) 0 (d.X i)) 1 +
              (euclidRot u θ).mulVec (join4 t a) 1 + 0 = _
            rw [euclideanTransform_zero_eq_ofCoords]
            simp only [toCoords, ofCoords, Equiv.apply_symm_apply, add_zero]; rfl
          · change toCoords (euclideanTransform (euclidRot u θ) 0 (d.X i)) 2 +
              (euclidRot u θ).mulVec (join4 t a) 2 + 0 = _
            rw [euclideanTransform_zero_eq_ofCoords]
            simp only [toCoords, ofCoords, Equiv.apply_symm_apply, add_zero]; rfl
          · change toCoords (euclideanTransform (euclidRot u θ) 0 (d.X i)) 3 +
              (euclidRot u θ).mulVec (join4 t a) 3 + 0 = _
            rw [euclideanTransform_zero_eq_ofCoords]
            simp only [toCoords, ofCoords, Equiv.apply_symm_apply, add_zero]; rfl
        exact hL.trans hR.symm
      dsimp [coneTestDataRot]; rw [h_X]

/-! ============================================================================
    SECTION 6: CAPSTONE EXPORTS — LORENTZ BOOSTS & SPECTRUM CONDITION ON `ℋ_loc`
    ============================================================================ -/

/-- Unitary Lorentz boost group `V_boost(u, α)` reconstructed directly on `GNSLocalHilbert os`
    from any `os : OsterwalderSchraderYangMills G Curv`! -/
noncomputable def gnsLocal_V_boost
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) (α : ℝ) :
    GNSLocalHilbert os ≃ₗᵢ[ℂ] GNSLocalHilbert os :=
  (gnsOSPositiveISO4Rep os).V_boost hu α

/-- Self-adjointness of the boost generator `L(u)` on `GNSLocalHilbert os`. -/
theorem gnsLocal_L_op_selfAdjoint
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) (φ g : GNSLocalHilbert os)
    (h_adj : ∀ ψ : (gnsOSPositiveISO4Rep os).L_dom hu,
      inner ℂ φ ((gnsOSPositiveISO4Rep os).L_op hu ψ) = inner ℂ g ψ.val) :
    ∃ hmem : φ ∈ (gnsOSPositiveISO4Rep os).L_dom hu,
      (gnsOSPositiveISO4Rep os).L_op hu ⟨φ, hmem⟩ = g :=
  (gnsOSPositiveISO4Rep os).L_op_selfAdjoint hu φ g h_adj

/-- Vacuum invariance under the reconstructed Lorentz boosts on `GNSLocalHilbert os`. -/
theorem gnsLocal_V_boost_vacuum
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) (α : ℝ) :
    gnsLocal_V_boost os hu α (gnsLocalVacuum os) = gnsLocalVacuum os :=
  OSPositiveISO4Rep.V_boost_Ω (gnsOSPositiveISO4Rep os) hu α

/-- `SO(3)` covariance of the reconstructed Lorentz boosts on `GNSLocalHilbert os`. -/
theorem gnsLocal_V_boost_covariant_rot3
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R)
    {u : Fin 3 → ℝ} (hu : IsUnitVec3 u) (α : ℝ) (ψ : GNSLocalHilbert os) :
    gnsLocalRot3 os R hR (gnsLocal_V_boost os hu α ψ) =
      gnsLocal_V_boost os (isUnitVec3_rot3 hR.1 hu) α (gnsLocalRot3 os R hR ψ) :=
  OSPositiveISO4Rep.V_boost_covariant_rot3 (gnsOSPositiveISO4Rep os) hR hu α ψ

/-- Positivity of the reconstructed Hamiltonian `H ≥ 0` via KL81 Jensen Proposition. -/
theorem gnsLocal_H_nonneg
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : (gnsOSPositiveISO4Rep os).H_dom) :
    0 ≤ (inner ℂ ψ.val ((gnsOSPositiveISO4Rep os).H_op ψ)).re :=
  (gnsOSPositiveISO4Rep os).H_nonneg ψ

/-- **3D Relativistic Spectrum Condition `H ≥ ‖P‖`** on `GNSLocalHilbert os`:
    combining `gnsOSPositiveISO4Rep` with `KleinLandau1983.OSPositiveISO4Rep.spectrum_condition_directional`
    and `KleinLandau1983.OSPositiveISO4Rep.spectrum_condition_norm`! -/
theorem gnsLocal_spectrum_condition_norm
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {ψ Hψ : GNSLocalHilbert os} {Pψ : Fin 3 → GNSLocalHilbert os}
    (h_intertwine : ∀ (u : Fin 3 → ℝ) (hu : IsUnitVec3 u) (α t : ℝ) (x : GNSLocalHilbert os),
      gnsLocal_V_boost os hu α ((gnsOSPositiveISO4Rep os).U_time t (gnsLocal_V_boost os hu (-α) x)) =
        (gnsOSPositiveISO4Rep os).U_time (t * Real.cosh α)
          (gnsLocalSpatialTrans os ((t * Real.sinh α) • u) x))
    (h_Hψ : HasDerivAt (fun t : ℝ => (gnsOSPositiveISO4Rep os).U_time t ψ) (-Complex.I • Hψ) 0)
    (h_Pu_deriv : ∀ u : Fin 3 → ℝ, IsUnitVec3 u →
      HasDerivAt (fun s : ℝ => gnsLocalSpatialTrans os (s • u) ψ)
        (Complex.I • ∑ i : Fin 3, u i • Pψ i) 0) :
    Real.sqrt (vec3Dot (fun i => (inner ℂ ψ (Pψ i)).re) (fun i => (inner ℂ ψ (Pψ i)).re)) ≤
      (inner ℂ ψ Hψ).re := by
  let E := gnsOSPositiveISO4Rep os
  refine OSPositiveISO4Rep.spectrum_condition_norm fun u hu => ?_
  have hdir := OSPositiveISO4Rep.spectrum_condition_directional
    (U_time := E.U_time)
    (U_pu := fun s => gnsLocalSpatialTrans os (s • u))
    (V_boost := E.V_boost hu)
    (fun α t x => h_intertwine u hu α t x)
    (fun α x => by rw [← E.V_boost_add hu (-α) α x, neg_add_cancel, E.V_boost_zero hu x])
    (fun x => E.timeSemigroup.U_zero x)
    (fun φ Hφ hd => by
      have hmem : φ ∈ E.H_dom := ⟨Hφ, hd⟩
      have heq : E.H_op ⟨φ, hmem⟩ = Hφ := by
        have h := congrArg (fun v => Complex.I • v) ((E.timeSemigroup.genOp_hasDerivAt ⟨φ, hmem⟩).unique hd)
        change E.timeSemigroup.genOp ⟨φ, hmem⟩ = Hφ
        simpa [smul_smul, Complex.I_mul_I] using h
      rw [← heq]; exact E.H_nonneg ⟨φ, hmem⟩)
    (fun x => E.timeSemigroup.U_strong_continuous x)
    (fun s₁ s₂ x => by
      rw [add_smul]; exact gnsLocalSpatialTrans_add os (s₁ • u) (s₂ • u) x)
    h_Hψ (h_Pu_deriv u hu)
  exact hdir.2

end YangMills.Track3Rotations
