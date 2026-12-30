import Track3SemigroupGap

/-!
# Track 3 Part B: Separability of the `.localCurv` Hilbert Space, Unitary Spatial
# Translations, and Commuting Spatial Momentum Generators

For any `os : OsterwalderSchraderYangMills G Curv`, this module proves (zero `sorry`,
standard axioms only, using `os.schwinger_continuousOn`):

1. **Closed `.localCurv` Hilbert subspace (`GNSLocalHilbert os`)**:
   Defined as the topological closure of the linear span of strictly positive-time
   `.localCurv` configurations inside `GNSCompletedHilbert os`. Proved complete,
   containing `gnsCompletedVacuum os`, invariant under `gnsCompletedSemigroup os`,
   and inheriting the strongly continuous contraction semigroup, dense symmetric
   non-negative generator `gnsLocalHamiltonian os`, clustering gap
   `os.mass_rate * ‖ψ‖ ≤ ‖H ψ‖`, and the `Curv.tr_F_sq` finite-mass witness directly.

2. **Separability (`gnsLocalHilbert_separableSpace`)**:
   - `curvPoly_exists_countable_span`: `Curv.Poly` admits a countable `ℂ`-spanning
     set (embedding into `Curv.CoordPoly` over finite-dimensional `Curv.Lie`).
   - `gnsSingleState_local_continuousOn`: `X ↦ gnsSingleState os ... X` is continuous
     on `StrictlyTimeOrderedPos` directly from `os.schwinger_continuousOn`.
   - `gnsSingleState_local_linear`: `ℂ`-multilinearity in each `.localCurv` slot.
   - Rational coordinates `ℚ⁴ⁿ`, countable `Curv.Poly` span, and `ℚ + iℚ` scalars
     yield a countable dense subset of `GNSLocalHilbert os`.

3. **Unitary spatial translation group (`gnsLocalSpatialTrans os a`)**:
   For `a : Fin 3 → ℝ`, `U(a)` is constructed as a `LinearIsometryEquiv` on
   `GNSLocalHilbert os` from `os.os1_euclidean_invariance`, satisfies the group laws
   `U(0) = id`, `U(a + b) = U(a) ∘ U(b)`, fixes `Ω`, commutes with
   `gnsLocalSemigroup os`, and is strongly continuous in `a` (from
   `os.schwinger_continuousOn`).

4. **Three commuting symmetric spatial Momentum generators (`gnsMomentum os k`)**:
   Defined on their exact derivative domains via `HasDerivAt (fun s => U(s e_k) ψ) (I • P_k ψ) 0`,
   proved linear, symmetric, annihilating `Ω`, commuting with `U(a)` and `T(t)`.
   A factorized `C_c^∞` mollification core `gnsJointCoreDom os` is proved dense,
   invariant under `T(t)`, `U(a)`, `H`, and `P_k` (`k : Fin 3`), with
   `P_j (P_k ψ) = P_k (P_j ψ)` and `H (P_k ψ) = P_k (H ψ)`.
-/

namespace YangMills.Track3Spatial

open YangMills YangMills.ConstructiveGNS YangMills.OsterwalderSchrader YangMills.Track3
open Filter Topology MeasureTheory

/-! ============================================================================
    SECTION 1: CLOSED `.localCurv` SUBSPACE `GNSLocalHilbert os`
    ============================================================================ -/

/-- Predicate identifying local curvature observable labels `.localCurv P`. -/
def isLocalLabel
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (op : ObservableLabel G Curv) : Prop :=
  ∃ P : Curv.Poly, op = .localCurv P

/-- Predicate identifying strictly positive-time test data using only `.localCurv` labels. -/
def isLocalTestData
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (f : PositiveTimeTestData G Curv) : Prop :=
  ∀ i : Fin f.deg, isLocalLabel (f.ops i)

/-- Constructor for strictly positive-time `.localCurv` test data. -/
def mkLocalTestData
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (n : ℕ) (ops : Fin n → Curv.Poly) (X : Fin n → EuclideanSpace4)
    (h_order : StrictlyTimeOrderedPos X) : PositiveTimeTestData G Curv where
  deg := n
  ops := fun i => .localCurv (ops i)
  X := X
  h_pos := h_order.1
  h_order := h_order

theorem mkLocalTestData_isLocal
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (n : ℕ) (ops : Fin n → Curv.Poly) (X : Fin n → EuclideanSpace4)
    (h_order : StrictlyTimeOrderedPos X) :
    isLocalTestData (mkLocalTestData n ops X h_order) :=
  fun i => ⟨ops i, rfl⟩

theorem vacuumTestData_isLocal
    (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) :
    isLocalTestData (vacuumTestData G Curv) :=
  fun i => Fin.elim0 i

theorem shiftPositiveTimeTestData_isLocal
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (t : ℝ) (ht : 0 ≤ t) {f : PositiveTimeTestData G Curv}
    (hf : isLocalTestData f) :
    isLocalTestData (shiftPositiveTimeTestData t ht f) :=
  hf

/-- Algebraic `ℂ`-span of strictly positive-time `.localCurv` states inside `GNSCompletedHilbert os`. -/
noncomputable def gnsLocalPreSubmodule
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    Submodule ℂ (GNSCompletedHilbert os) :=
  Submodule.span ℂ {ψ : GNSCompletedHilbert os |
    ∃ f : PositiveTimeTestData G Curv, isLocalTestData f ∧ ψ = gnsSingleState os f}

/-- Closed `.localCurv` subspace of `GNSCompletedHilbert os`. -/
noncomputable def gnsLocalSubmodule
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    Submodule ℂ (GNSCompletedHilbert os) :=
  (gnsLocalPreSubmodule os).topologicalClosure

/-- The closed `.localCurv` Hilbert space `ℋ_loc ⊆ GNSCompletedHilbert os`. -/
abbrev GNSLocalHilbert
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :=
  ↥(gnsLocalSubmodule os)

instance gnsLocalSubmodule_isClosed
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    IsClosed (gnsLocalSubmodule os : Set (GNSCompletedHilbert os)) :=
  Submodule.isClosed_topologicalClosure _

instance gnsLocalHilbert_completeSpace
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    CompleteSpace (GNSLocalHilbert os) :=
  (gnsLocalSubmodule_isClosed os).completeSpace_coe

noncomputable instance (priority := high) gnsLocalHilbert_normedSpaceReal
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    NormedSpace ℝ (GNSLocalHilbert os) :=
  NormedSpace.restrictScalars ℝ ℂ (GNSLocalHilbert os)

noncomputable instance (priority := high) gnsLocalHilbert_moduleReal
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    Module ℝ (GNSLocalHilbert os) :=
  (gnsLocalHilbert_normedSpaceReal os).toModule

instance (priority := high) gnsLocalHilbert_continuousSMulReal
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    ContinuousSMul ℝ (GNSLocalHilbert os) :=
  ⟨by
    have h_sub : Topology.IsInducing (Subtype.val : GNSLocalHilbert os → GNSCompletedHilbert os) :=
      Topology.IsInducing.subtypeVal
    rw [h_sub.continuous_iff]
    exact continuous_fst.smul (continuous_subtype_val.comp continuous_snd)⟩

theorem gnsSingleState_mem_localSubmodule
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {f : PositiveTimeTestData G Curv} (hf : isLocalTestData f) :
    gnsSingleState os f ∈ gnsLocalSubmodule os :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, hf, rfl⟩)

/-- Single `.localCurv` positive-time configuration inside `GNSLocalHilbert os`. -/
noncomputable def gnsLocalSingleState
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (n : ℕ) (ops : Fin n → Curv.Poly) (X : Fin n → EuclideanSpace4)
    (h_order : StrictlyTimeOrderedPos X) : GNSLocalHilbert os :=
  ⟨gnsSingleState os (mkLocalTestData n ops X h_order),
   gnsSingleState_mem_localSubmodule os (mkLocalTestData_isLocal n ops X h_order)⟩

theorem gnsCompletedVacuum_mem_localSubmodule
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    gnsCompletedVacuum os ∈ gnsLocalSubmodule os :=
  gnsSingleState_mem_localSubmodule os (vacuumTestData_isLocal G Curv)

/-- The normalized vacuum vector `Ω` inside `GNSLocalHilbert os`. -/
noncomputable def gnsLocalVacuum
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) : GNSLocalHilbert os :=
  ⟨gnsCompletedVacuum os, gnsCompletedVacuum_mem_localSubmodule os⟩

@[simp]
theorem norm_gnsLocalVacuum
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    ‖gnsLocalVacuum os‖ = 1 :=
  norm_gnsCompletedVacuum os

/-- `gnsLocalSubmodule os` is invariant under the Euclidean contraction semigroup `T(t)`. -/
theorem gnsCompletedSemigroup_maps_local
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (t : ℝ) (ht : 0 ≤ t) {ψ : GNSCompletedHilbert os}
    (hψ : ψ ∈ gnsLocalSubmodule os) :
    gnsCompletedSemigroup os t ht ψ ∈ gnsLocalSubmodule os := by
  let T := gnsCompletedSemigroup os t ht
  have h_pre : ∀ x ∈ gnsLocalPreSubmodule os, T x ∈ gnsLocalSubmodule os := by
    intro x hx
    refine Submodule.span_induction (p := fun y _ => T y ∈ gnsLocalSubmodule os) ?_ ?_ ?_ ?_ hx
    · rintro y ⟨f, hf, rfl⟩
      rw [gnsCompletedSemigroup_apply_single os t ht f]
      exact gnsSingleState_mem_localSubmodule os (shiftPositiveTimeTestData_isLocal t ht hf)
    · simp
    · intro a b _ _ ha hb
      rw [map_add]; exact (gnsLocalSubmodule os).add_mem ha hb
    · intro c a _ ha
      rw [map_smul]; exact (gnsLocalSubmodule os).smul_mem c ha
  have h_cl : IsClosed (T ⁻¹' (gnsLocalSubmodule os : Set (GNSCompletedHilbert os))) :=
    (gnsLocalSubmodule_isClosed os).preimage T.continuous
  have h_sub : (gnsLocalPreSubmodule os : Set (GNSCompletedHilbert os)) ⊆
      T ⁻¹' (gnsLocalSubmodule os : Set (GNSCompletedHilbert os)) := h_pre
  have h_mem : ψ ∈ closure (gnsLocalPreSubmodule os : Set (GNSCompletedHilbert os)) := hψ
  exact closure_minimal h_sub h_cl h_mem

/-- Restricted Euclidean contraction semigroup `T(t)` on `GNSLocalHilbert os`. -/
noncomputable def gnsLocalSemigroup
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (t : ℝ) (ht : 0 ≤ t) :
    GNSLocalHilbert os →L[ℂ] GNSLocalHilbert os :=
  ((gnsCompletedSemigroup os t ht).comp (gnsLocalSubmodule os).subtypeL).codRestrict
    (gnsLocalSubmodule os) fun ψ => gnsCompletedSemigroup_maps_local os t ht ψ.2

@[simp]
theorem gnsLocalSemigroup_coe
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (t : ℝ) (ht : 0 ≤ t) (ψ : GNSLocalHilbert os) :
    ((gnsLocalSemigroup os t ht ψ : GNSLocalHilbert os) : GNSCompletedHilbert os) =
      gnsCompletedSemigroup os t ht (ψ : GNSCompletedHilbert os) := rfl

/-- Totalized semigroup curve `t ↦ T(t) ψ` on `GNSLocalHilbert os`. -/
noncomputable def gnsLocalSemigroupCurve
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : GNSLocalHilbert os) (t : ℝ) : GNSLocalHilbert os :=
  if ht : 0 ≤ t then gnsLocalSemigroup os t ht ψ else ψ

@[simp]
theorem gnsLocalSemigroupCurve_coe
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : GNSLocalHilbert os) (t : ℝ) :
    ((gnsLocalSemigroupCurve os ψ t : GNSLocalHilbert os) : GNSCompletedHilbert os) =
      gnsCompletedSemigroupCurve os (ψ : GNSCompletedHilbert os) t := by
  unfold gnsLocalSemigroupCurve gnsCompletedSemigroupCurve
  split_ifs <;> rfl

theorem gnsLocalSemigroup_zero
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    gnsLocalSemigroup os 0 le_rfl = ContinuousLinearMap.id ℂ (GNSLocalHilbert os) := by
  ext ψ; exact congrArg (fun T => T (ψ : GNSCompletedHilbert os)) (gnsCompletedSemigroup_zero os)

theorem gnsLocalSemigroup_add
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (t1 t2 : ℝ) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) :
    gnsLocalSemigroup os (t1 + t2) (add_nonneg ht1 ht2) =
      (gnsLocalSemigroup os t1 ht1).comp (gnsLocalSemigroup os t2 ht2) := by
  ext ψ
  exact congrArg (fun T => T (ψ : GNSCompletedHilbert os))
    (gnsCompletedSemigroup_add os t1 t2 ht1 ht2)

private theorem gnsLocalSemigroup_eq_of_eq
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {t1 t2 : ℝ} (h : t1 = t2) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) :
    gnsLocalSemigroup os t1 ht1 = gnsLocalSemigroup os t2 ht2 := by
  subst h; rfl

theorem gnsLocalSemigroup_norm_le_one
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖gnsLocalSemigroup os t ht‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => ?_
  rw [one_mul]
  change ‖gnsCompletedSemigroup os t ht (ψ : GNSCompletedHilbert os)‖ ≤ ‖(ψ : GNSCompletedHilbert os)‖
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right (gnsCompletedSemigroup_norm_le_one os t ht)
      (norm_nonneg _)).trans_eq (one_mul _))

theorem gnsLocalSemigroup_inner_symm
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (t : ℝ) (ht : 0 ≤ t) (φ ψ : GNSLocalHilbert os) :
    inner ℂ (gnsLocalSemigroup os t ht φ) ψ =
      inner ℂ φ (gnsLocalSemigroup os t ht ψ) :=
  gnsCompletedSemigroup_inner_symm os t ht φ.1 ψ.1

theorem gnsLocalSemigroup_vacuum
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (t : ℝ) (ht : 0 ≤ t) :
    gnsLocalSemigroup os t ht (gnsLocalVacuum os) = gnsLocalVacuum os :=
  Subtype.ext (gnsCompletedSemigroup_vacuum os t ht)

theorem gnsLocalSemigroup_continuousOn
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : GNSLocalHilbert os) :
    ContinuousOn (gnsLocalSemigroupCurve os ψ) (Set.Ici 0) := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  change ContinuousOn (fun t => (gnsLocalSemigroupCurve os ψ t : GNSCompletedHilbert os)) (Set.Ici 0)
  simp_rw [gnsLocalSemigroupCurve_coe]
  exact gnsCompletedSemigroup_continuousOn os ψ.1

theorem gnsLocalSemigroup_ortho_exp_decay
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : GNSLocalHilbert os)
    (h_ortho : inner ℂ (gnsLocalVacuum os) ψ = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖gnsLocalSemigroup os t ht ψ‖ ≤ Real.exp (-os.mass_rate * t) * ‖ψ‖ :=
  gnsCompletedSemigroup_ortho_exp_decay os ψ.1 h_ortho t ht

private theorem ici_diff_zero' : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
  ext x
  simp [lt_iff_le_and_ne, eq_comm]

/-- Domain `Dom(H_loc)` of the restricted Hamiltonian on `GNSLocalHilbert os`. -/
def gnsLocalHamiltonianDom
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    Submodule ℂ (GNSLocalHilbert os) where
  carrier := {ψ | ∃ Hψ : GNSLocalHilbert os,
    HasDerivWithinAt (gnsLocalSemigroupCurve os ψ) (-Hψ) (Set.Ici 0) 0}
  zero_mem' := by
    refine ⟨0, ?_⟩
    have h_eq : gnsLocalSemigroupCurve os 0 = fun _ => (0 : GNSLocalHilbert os) := by
      ext t; unfold gnsLocalSemigroupCurve; split_ifs <;> simp
    rw [h_eq, neg_zero]
    exact hasDerivWithinAt_const 0 (Set.Ici 0) 0
  add_mem' := by
    rintro φ ψ ⟨Hφ, hφ⟩ ⟨Hψ, hψ⟩
    refine ⟨Hφ + Hψ, ?_⟩
    have h_eq : gnsLocalSemigroupCurve os (φ + ψ) =
        fun t => gnsLocalSemigroupCurve os φ t + gnsLocalSemigroupCurve os ψ t := by
      ext t; unfold gnsLocalSemigroupCurve; split_ifs <;> simp
    rw [h_eq, neg_add]
    exact hφ.add hψ
  smul_mem' := by
    rintro c ψ ⟨Hψ, hψ⟩
    refine ⟨c • Hψ, ?_⟩
    have h_eq : gnsLocalSemigroupCurve os (c • ψ) =
        fun t => c • gnsLocalSemigroupCurve os ψ t := by
      ext t; unfold gnsLocalSemigroupCurve; split_ifs <;> simp
    rw [h_eq, ← smul_neg]
    exact hψ.const_smul c

theorem gnsLocalHamiltonian_deriv_unique
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {ψ H₁ H₂ : GNSLocalHilbert os}
    (h₁ : HasDerivWithinAt (gnsLocalSemigroupCurve os ψ) (-H₁) (Set.Ici 0) 0)
    (h₂ : HasDerivWithinAt (gnsLocalSemigroupCurve os ψ) (-H₂) (Set.Ici 0) 0) :
    H₁ = H₂ := by
  have hs1 := hasDerivWithinAt_iff_tendsto_slope.mp h₁
  have hs2 := hasDerivWithinAt_iff_tendsto_slope.mp h₂
  rw [ici_diff_zero'] at hs1 hs2
  exact neg_injective (tendsto_nhds_unique hs1 hs2)

/-- The restricted Hamiltonian `H_loc : Dom(H_loc) →ₗ[ℂ] GNSLocalHilbert os`. -/
noncomputable def gnsLocalHamiltonian
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    gnsLocalHamiltonianDom os →ₗ[ℂ] GNSLocalHilbert os where
  toFun ψ := Classical.choose ψ.2
  map_add' φ ψ := by
    have h_sum : HasDerivWithinAt
        (gnsLocalSemigroupCurve os ((φ + ψ : gnsLocalHamiltonianDom os) : GNSLocalHilbert os))
        (-(Classical.choose φ.2 + Classical.choose ψ.2)) (Set.Ici 0) 0 := by
      have h_eq : gnsLocalSemigroupCurve os
          ((φ + ψ : gnsLocalHamiltonianDom os) : GNSLocalHilbert os) =
          fun t => gnsLocalSemigroupCurve os φ.1 t + gnsLocalSemigroupCurve os ψ.1 t := by
        ext t; unfold gnsLocalSemigroupCurve; split_ifs <;> simp
      rw [h_eq, neg_add]
      exact (Classical.choose_spec φ.2).add (Classical.choose_spec ψ.2)
    exact gnsLocalHamiltonian_deriv_unique os (Classical.choose_spec (φ + ψ).2) h_sum
  map_smul' c ψ := by
    have h_sm : HasDerivWithinAt
        (gnsLocalSemigroupCurve os ((c • ψ : gnsLocalHamiltonianDom os) : GNSLocalHilbert os))
        (-(c • Classical.choose ψ.2)) (Set.Ici 0) 0 := by
      have h_eq : gnsLocalSemigroupCurve os
          ((c • ψ : gnsLocalHamiltonianDom os) : GNSLocalHilbert os) =
          fun t => c • gnsLocalSemigroupCurve os ψ.1 t := by
        ext t; unfold gnsLocalSemigroupCurve; split_ifs <;> simp
      rw [h_eq, ← smul_neg]
      exact (Classical.choose_spec ψ.2).const_smul c
    exact gnsLocalHamiltonian_deriv_unique os (Classical.choose_spec (c • ψ).2) h_sm

theorem gnsLocalHamiltonian_hasDerivWithinAt
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : gnsLocalHamiltonianDom os) :
    HasDerivWithinAt (gnsLocalSemigroupCurve os ψ.1) (-gnsLocalHamiltonian os ψ) (Set.Ici 0) 0 :=
  Classical.choose_spec ψ.2

theorem gnsLocalHamiltonian_eq_of_hasDerivWithinAt
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : gnsLocalHamiltonianDom os) {v : GNSLocalHilbert os}
    (hv : HasDerivWithinAt (gnsLocalSemigroupCurve os ψ.1) (-v) (Set.Ici 0) 0) :
    gnsLocalHamiltonian os ψ = v :=
  gnsLocalHamiltonian_deriv_unique os (gnsLocalHamiltonian_hasDerivWithinAt os ψ) hv

/-- Embedding `Dom(H_loc)` into `Dom(H)` agrees with `gnsHamiltonian os`. -/
theorem gnsLocalHamiltonian_coe_eq
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : gnsLocalHamiltonianDom os) :
    ∃ h_mem : (ψ.1 : GNSCompletedHilbert os) ∈ gnsHamiltonianDom os,
      (gnsLocalHamiltonian os ψ : GNSCompletedHilbert os) =
        gnsHamiltonian os ⟨(ψ.1 : GNSCompletedHilbert os), h_mem⟩ := by
  have hd : HasDerivWithinAt (gnsCompletedSemigroupCurve os (ψ.1 : GNSCompletedHilbert os))
      (-(gnsLocalHamiltonian os ψ : GNSCompletedHilbert os)) (Set.Ici 0) 0 := by
    have h := ((gnsLocalSubmodule os).subtypeL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0
      (gnsLocalHamiltonian_hasDerivWithinAt os ψ)
    exact h.congr (fun t _ => (gnsLocalSemigroupCurve_coe os ψ.1 t).symm)
      (gnsLocalSemigroupCurve_coe os ψ.1 0).symm
  refine ⟨⟨(gnsLocalHamiltonian os ψ : GNSCompletedHilbert os), hd⟩, ?_⟩
  exact (gnsHamiltonian_eq_of_hasDerivWithinAt os _ hd).symm

/-- `H ψ ∈ gnsLocalSubmodule os` whenever `ψ ∈ Dom(H)` and `ψ ∈ gnsLocalSubmodule os`. -/
theorem gnsHamiltonian_mem_localSubmodule
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : gnsHamiltonianDom os) (hψ : (ψ : GNSCompletedHilbert os) ∈ gnsLocalSubmodule os) :
    gnsHamiltonian os ψ ∈ gnsLocalSubmodule os := by
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp (gnsHamiltonian_hasDerivWithinAt os ψ)
  rw [ici_diff_zero'] at hslope
  have hmem : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      slope (gnsCompletedSemigroupCurve os (ψ : GNSCompletedHilbert os)) 0 t ∈
        (gnsLocalSubmodule os : Set (GNSCompletedHilbert os)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    rw [slope_def_module]
    simp only [sub_zero, gnsCompletedSemigroupCurve, dite_eq_left ht_pos.le,
      dite_eq_left (le_refl (0 : ℝ)), gnsCompletedSemigroup_zero, ContinuousLinearMap.id_apply]
    change (t⁻¹ : ℝ) • _ ∈ gnsLocalSubmodule os
    rw [show (t⁻¹ : ℝ) • ((gnsCompletedSemigroup os t ht_pos.le) ↑ψ - ↑ψ) =
        ((t⁻¹ : ℝ) : ℂ) • ((gnsCompletedSemigroup os t ht_pos.le) ↑ψ - ↑ψ) by
      exact (Complex.coe_smul _ _).symm]
    exact (gnsLocalSubmodule os).smul_mem ((t⁻¹ : ℝ) : ℂ)
      ((gnsLocalSubmodule os).sub_mem (gnsCompletedSemigroup_maps_local os t ht_pos.le hψ) hψ)
  have hneg : -gnsHamiltonian os ψ ∈ gnsLocalSubmodule os :=
    (gnsLocalSubmodule_isClosed os).mem_of_tendsto hslope hmem
  simpa using (gnsLocalSubmodule os).neg_mem hneg

theorem gnsLocalVacuum_mem_dom
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    gnsLocalVacuum os ∈ gnsLocalHamiltonianDom os := by
  refine ⟨0, ?_⟩
  have h_eq : gnsLocalSemigroupCurve os (gnsLocalVacuum os) = fun _ => gnsLocalVacuum os := by
    ext t; unfold gnsLocalSemigroupCurve
    split_ifs with ht
    · exact congrArg Subtype.val (gnsLocalSemigroup_vacuum os t ht)
    · rfl
  rw [h_eq, neg_zero]
  exact hasDerivWithinAt_const 0 (Set.Ici 0) (gnsLocalVacuum os)

theorem gnsLocalHamiltonian_vacuum
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    gnsLocalHamiltonian os ⟨gnsLocalVacuum os, gnsLocalVacuum_mem_dom os⟩ = 0 := by
  refine gnsLocalHamiltonian_eq_of_hasDerivWithinAt os _ ?_
  have h_eq : gnsLocalSemigroupCurve os (gnsLocalVacuum os) = fun _ => gnsLocalVacuum os := by
    ext t; unfold gnsLocalSemigroupCurve
    split_ifs with ht
    · exact congrArg Subtype.val (gnsLocalSemigroup_vacuum os t ht)
    · rfl
  rw [h_eq, neg_zero]
  exact hasDerivWithinAt_const 0 (Set.Ici 0) (gnsLocalVacuum os)

theorem gnsLocalHamiltonian_symmetric
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (φ ψ : gnsLocalHamiltonianDom os) :
    inner ℂ (gnsLocalHamiltonian os φ) ψ.1 = inner ℂ φ.1 (gnsLocalHamiltonian os ψ) := by
  obtain ⟨hφ, heqφ⟩ := gnsLocalHamiltonian_coe_eq os φ
  obtain ⟨hψ, heqψ⟩ := gnsLocalHamiltonian_coe_eq os ψ
  change inner ℂ (gnsLocalHamiltonian os φ : GNSCompletedHilbert os) (ψ.1 : GNSCompletedHilbert os) =
    inner ℂ (φ.1 : GNSCompletedHilbert os) (gnsLocalHamiltonian os ψ : GNSCompletedHilbert os)
  rw [heqφ, heqψ]
  exact gnsHamiltonian_symmetric os ⟨φ.1.1, hφ⟩ ⟨ψ.1.1, hψ⟩

theorem gnsLocalHamiltonian_nonneg
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : gnsLocalHamiltonianDom os) :
    0 ≤ (inner ℂ ψ.1 (gnsLocalHamiltonian os ψ)).re := by
  obtain ⟨hψ, heqψ⟩ := gnsLocalHamiltonian_coe_eq os ψ
  change 0 ≤ (inner ℂ (ψ.1 : GNSCompletedHilbert os)
    (gnsLocalHamiltonian os ψ : GNSCompletedHilbert os)).re
  rw [heqψ]
  exact gnsHamiltonian_nonneg os ⟨ψ.1.1, hψ⟩

theorem gnsLocalHamiltonian_mass_gap_bound
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : gnsLocalHamiltonianDom os)
    (h_ortho : inner ℂ (gnsLocalVacuum os) ψ.1 = 0) :
    os.mass_rate * ‖ψ.1‖ ≤ ‖gnsLocalHamiltonian os ψ‖ := by
  obtain ⟨hψ, heqψ⟩ := gnsLocalHamiltonian_coe_eq os ψ
  change os.mass_rate * ‖(ψ.1 : GNSCompletedHilbert os)‖ ≤
    ‖(gnsLocalHamiltonian os ψ : GNSCompletedHilbert os)‖
  rw [heqψ]
  exact gnsHamiltonian_mass_gap_bound os ⟨ψ.1.1, hψ⟩ h_ortho

/-- Semigroup average `∫ t in 0..ε, T(t) ψ` inside `GNSLocalHilbert os`. -/
noncomputable def localSemigroupAvg
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : GNSLocalHilbert os) (ε : ℝ) : GNSLocalHilbert os :=
  ∫ t in (0 : ℝ)..ε, gnsLocalSemigroupCurve os ψ t

theorem localSemigroupAvg_mem_dom_and_H
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : GNSLocalHilbert os) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ h_mem : localSemigroupAvg os ψ ε ∈ gnsLocalHamiltonianDom os,
      gnsLocalHamiltonian os ⟨localSemigroupAvg os ψ ε, h_mem⟩ =
        ψ - gnsLocalSemigroup os ε hε ψ := by
  have h_coe : (localSemigroupAvg os ψ ε : GNSCompletedHilbert os) = semigroupAvg os ψ.1 ε := by
    unfold localSemigroupAvg semigroupAvg
    have h_cont : ContinuousOn (gnsLocalSemigroupCurve os ψ) (Set.uIcc 0 ε) := by
      rw [Set.uIcc_of_le hε]
      exact (gnsLocalSemigroup_continuousOn os ψ).mono fun t ht => ht.1
    let inc : GNSLocalHilbert os →L[ℝ] GNSCompletedHilbert os :=
      (gnsLocalSubmodule os).subtypeL.restrictScalars ℝ
    change inc (∫ t in (0 : ℝ)..ε, gnsLocalSemigroupCurve os ψ t) = _
    rw [← inc.intervalIntegral_comp_comm h_cont.intervalIntegrable]
    congr 1; funext t
    exact gnsLocalSemigroupCurve_coe os ψ t
  obtain ⟨h_mem_g, h_H_g⟩ := semigroupAvg_mem_dom_and_H os ψ.1 hε
  have h_deriv : HasDerivWithinAt
      (gnsLocalSemigroupCurve os (localSemigroupAvg os ψ ε))
      (-(ψ - gnsLocalSemigroup os ε hε ψ)) (Set.Ici 0) 0 := by
    have h := gnsHamiltonian_hasDerivWithinAt os ⟨semigroupAvg os ψ.1 ε, h_mem_g⟩
    rw [h_H_g] at h
    rw [hasDerivWithinAt_iff_tendsto_slope] at h ⊢
    rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    refine h.congr fun t => ?_
    simp only [Function.comp_apply, slope_def_module, ← h_coe]
    change _ = ((t - 0)⁻¹ • (gnsLocalSemigroupCurve os (localSemigroupAvg os ψ ε) t -
      gnsLocalSemigroupCurve os (localSemigroupAvg os ψ ε) 0) : GNSLocalHilbert os).1
    rw [show ((t - 0)⁻¹ • (gnsLocalSemigroupCurve os (localSemigroupAvg os ψ ε) t -
      gnsLocalSemigroupCurve os (localSemigroupAvg os ψ ε) 0) : GNSLocalHilbert os).1 =
      (t - 0)⁻¹ • ((gnsLocalSemigroupCurve os (localSemigroupAvg os ψ ε) t).1 -
        (gnsLocalSemigroupCurve os (localSemigroupAvg os ψ ε) 0).1) from rfl,
      gnsLocalSemigroupCurve_coe, gnsLocalSemigroupCurve_coe]
  exact ⟨⟨_, h_deriv⟩, gnsLocalHamiltonian_eq_of_hasDerivWithinAt os _ h_deriv⟩

theorem gnsLocalHamiltonianDom_dense
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    Dense (gnsLocalHamiltonianDom os : Set (GNSLocalHilbert os)) := by
  rw [Metric.dense_iff]
  intro ψ r hr
  have h_cont : ContinuousWithinAt (gnsLocalSemigroupCurve os ψ) (Set.Ici 0) 0 :=
    gnsLocalSemigroup_continuousOn os ψ 0 (Set.mem_Ici.mpr le_rfl)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp h_cont (r / 2) (half_pos hr)
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := div_pos hδ_pos zero_lt_two
  let φ : GNSLocalHilbert os := ε⁻¹ • localSemigroupAvg os ψ ε
  have hφ_mem : φ ∈ gnsLocalHamiltonianDom os := by
    have heq : ((ε⁻¹ : ℝ) : ℂ) • localSemigroupAvg os ψ ε = φ := by
      apply Subtype.ext
      exact (Complex.coe_smul ε⁻¹ (localSemigroupAvg os ψ ε).1).symm
    have h := (gnsLocalHamiltonianDom os).smul_mem ((ε⁻¹ : ℝ) : ℂ)
      (localSemigroupAvg_mem_dom_and_H os ψ hε_pos.le).1
    rwa [heq] at h
  refine ⟨φ, ?_, hφ_mem⟩
  have h_int : IntervalIntegrable (gnsLocalSemigroupCurve os ψ) volume 0 ε :=
    ((gnsLocalSemigroup_continuousOn os ψ).mono (by
      rw [Set.uIcc_of_le hε_pos.le]; intro t ht; exact ht.1)).intervalIntegrable
  have h_diff : φ - ψ = ε⁻¹ • ∫ t in (0 : ℝ)..ε, (gnsLocalSemigroupCurve os ψ t - ψ) := by
    have h_const : ∫ _t in (0 : ℝ)..ε, ψ = ε • ψ := by
      rw [intervalIntegral.integral_const, sub_zero]
    have h_sub : ∫ t in (0 : ℝ)..ε, (gnsLocalSemigroupCurve os ψ t - ψ) =
        localSemigroupAvg os ψ ε - ε • ψ := by
      rw [intervalIntegral.integral_sub h_int intervalIntegrable_const, h_const]; rfl
    rw [h_sub, smul_sub, smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul]
  have h_bd : ∀ t ∈ Set.Ioc (0 : ℝ) ε, ‖gnsLocalSemigroupCurve os ψ t - ψ‖ ≤ r / 2 := by
    intro t ht
    have hd : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_of_le_of_lt ht.2 (by dsimp [ε]; linarith)
    have h := hδ (le_of_lt ht.1) hd
    rw [dist_eq_norm, show gnsLocalSemigroupCurve os ψ 0 = ψ by
      unfold gnsLocalSemigroupCurve; simp [gnsLocalSemigroup_zero]] at h
    exact h.le
  rw [Metric.mem_ball, dist_eq_norm, h_diff, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hε_pos)]
  have h_int_bd : ‖∫ t in (0 : ℝ)..ε, (gnsLocalSemigroupCurve os ψ t - ψ)‖ ≤ (r / 2) * |ε - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [Set.uIoc_of_le hε_pos.le] at ht; exact h_bd t ht
  rw [sub_zero, abs_of_pos hε_pos] at h_int_bd
  calc ε⁻¹ * ‖∫ t in (0 : ℝ)..ε, (gnsLocalSemigroupCurve os ψ t - ψ)‖
      ≤ ε⁻¹ * ((r / 2) * ε) := mul_le_mul_of_nonneg_left h_int_bd (inv_nonneg.mpr hε_pos.le)
    _ = r / 2 := by field_simp [hε_pos.ne']
    _ < r := by linarith

/-- Existence of a nonzero `w ⊥ Ω` inside `GNSLocalHilbert os` from `Curv.tr_F_sq` asymptotic freedom. -/
theorem exists_nonzero_ortho_local_of_asymptotic_freedom
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    ∃ w : GNSLocalHilbert os, inner ℂ (gnsLocalVacuum os) w = 0 ∧ w ≠ 0 := by
  let P := Curv.tr_F_sq
  let opP : ObservableLabel G Curv := .localCurv P
  let opP_conj : ObservableLabel G Curv := .localCurv (Curv.conj P)
  let e0 : EuclideanSpace4 := vec4 1 0 0 0
  have he0_ne : e0 ≠ 0 := by
    intro h
    have := congrArg (fun v => toCoords v 0) h
    norm_num [e0, vec4, ofCoords, toCoords] at this
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have h_eq : ∀ μ : Fin 4, e0 μ = (![1, 0, 0, 0] : Fin 4 → ℝ) μ := fun _ => rfl
    simp [Fin.sum_univ_four, h_eq]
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
  have h_mkPos_local : ∀ (s : ℝ) (hs : 0 < s), isLocalTestData (mkPos s hs) :=
    fun s hs i => by fin_cases i; exact ⟨P, rfl⟩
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
      have h_cast : ∀ {n m : ℕ} (h : n = m) (l1 : Fin n → ObservableLabel G Curv)
          (x1 : Fin n → EuclideanSpace4) (l2 : Fin m → ObservableLabel G Curv)
          (x2 : Fin m → EuclideanSpace4),
          (∀ k : Fin n, l1 k = l2 (Fin.cast h k)) →
          (∀ k : Fin n, x1 k = x2 (Fin.cast h k)) →
          os.schwinger n l1 x1 = os.schwinger m l2 x2 := by
        rintro n m rfl l1 x1 l2 x2 hl hx
        rw [funext hl, funext hx]; rfl
      have h1 : sesqOS os (vacuumTestData G Curv) (mkPos r hr) = os.schwinger 1 ![opP] ![0] := by
        refine (?_ : sesqOS os (vacuumTestData G Curv) (mkPos r hr) =
          os.schwinger 1 ![opP] ![vec4 (r / 2) 0 0 0]).trans (h_s1_const opP _ 0)
        unfold sesqOS osSesquilinearForm vacuumTestData mkPos
        dsimp only
        refine h_cast (by decide : 0 + 1 = 1) _ _ _ _ ?_ ?_
        · intro k; fin_cases k; rfl
        · intro k; fin_cases k; ext μ; fin_cases μ <;> simp [safeReflectConcatMixed, vec4, ofCoords]
      have h2 : sesqOS os (mkPos r hr) (vacuumTestData G Curv) = os.schwinger 1 ![opP_conj] ![0] := by
        refine (?_ : sesqOS os (mkPos r hr) (vacuumTestData G Curv) =
          os.schwinger 1 ![opP_conj] ![vec4 (-(r / 2)) 0 0 0]).trans (h_s1_const opP_conj _ 0)
        unfold sesqOS osSesquilinearForm vacuumTestData mkPos
        dsimp only
        refine h_cast (by decide : 1 + 0 = 1) _ _ _ _ ?_ ?_
        · intro k; fin_cases k; rfl
        · intro k; fin_cases k; ext μ; fin_cases μ <;> simp [safeReflectConcatMixed, timeReflect, vec4, ofCoords, toCoords]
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
      s ^ (2 * 4) * (-Real.log s) ^ Curv.anomalous_exponent P < Curv.uv_two_point_coeff P / (2 * K) :=
    (by filter_upwards [self_mem_nhdsWithin, h_ev3, h_ev1, h_ev2] with s hs hs1 h1 h2
        exact ⟨hs, hs1, h1, h2⟩ : ∀ᶠ s in 𝓝[>] (0 : ℝ), _).exists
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
    exact lt_asymm (lt_of_lt_of_le h_bd1 h1) h2
  have h_S2_gt : ‖c0‖ ^ 2 < (os.schwinger 2 ![opP_conj, opP] ![s • e0, 0]).re := by
    rw [Complex.sub_re, h_s1_const opP_conj (s • e0) 0] at h_S2c_gt_K
    have : -S1_prod ≤ |S1_prod| := neg_le_abs S1_prod
    dsimp [K] at h_S2c_gt_K
    linarith
  let v : GNSLocalHilbert os := ⟨gnsSingleState os (mkPos s hs_pos),
    gnsSingleState_mem_localSubmodule os (h_mkPos_local s hs_pos)⟩
  have h_v_norm_sq : ‖v‖ ^ 2 = (os.schwinger 2 ![opP_conj, opP] ![s • e0, 0]).re := by
    change ‖gnsSingleState os (mkPos s hs_pos)‖ ^ 2 = _
    unfold gnsSingleState
    rw [(gnsLinearToCompleted os).norm_map, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    change (sesqOSHerm os (Finsupp.single (mkPos s hs_pos) 1) (Finsupp.single (mkPos s hs_pos) 1)).re = _
    rw [sesqOSHerm_self_re, sesqOSLinear_single_single]
    simp only [map_one, one_mul]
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
  let w : GNSLocalHilbert os := v - c0 • gnsLocalVacuum os
  have hw_ortho : inner ℂ (gnsLocalVacuum os) w = 0 := by
    change inner ℂ (gnsCompletedVacuum os) (gnsSingleState os (mkPos s hs_pos) - c0 • gnsCompletedVacuum os) = 0
    rw [inner_sub_right, inner_smul_right, inner_gnsCompletedVacuum_self, mul_one,
        h_inner_const s hs_pos, sub_self]
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hv_eq : v = c0 • gnsLocalVacuum os := sub_eq_zero.mp hw0
    have h_n : ‖v‖ ^ 2 = ‖c0‖ ^ 2 := by
      rw [hv_eq, norm_smul, norm_gnsLocalVacuum, mul_one]
    linarith [h_v_norm_sq, h_S2_gt]
  exact ⟨w, hw_ortho, hw_ne⟩

/-- Unconditional finite-mass witness inside `GNSLocalHilbert os` (via `semigroupAvg`). -/
theorem gnsLocalHamiltonian_finite_mass_witness
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    ∃ (M : ℝ) (ψ : gnsLocalHamiltonianDom os),
      0 < M ∧
      inner ℂ (gnsLocalVacuum os) ψ.1 = 0 ∧
      ψ.1 ≠ 0 ∧
      ‖gnsLocalHamiltonian os ψ‖ ≤ M * ‖ψ.1‖ := by
  obtain ⟨w, hw_ortho, hw_ne⟩ := exists_nonzero_ortho_local_of_asymptotic_freedom os
  let ψ_val : GNSLocalHilbert os := localSemigroupAvg os w 1
  obtain ⟨h_mem, h_H⟩ := localSemigroupAvg_mem_dom_and_H os w zero_le_one
  let ψ : gnsLocalHamiltonianDom os := ⟨ψ_val, h_mem⟩
  have h_cont : ContinuousOn (gnsLocalSemigroupCurve os w) (Set.Ici 0) :=
    gnsLocalSemigroup_continuousOn os w
  have h_int : IntervalIntegrable (gnsLocalSemigroupCurve os w) volume 0 1 :=
    (h_cont.mono (by rw [Set.uIcc_of_le zero_le_one]; intro t ht; exact ht.1)).intervalIntegrable
  have h_ortho : inner ℂ (gnsLocalVacuum os) ψ_val = 0 := by
    change (innerSL ℂ (gnsLocalVacuum os)) (∫ t in (0 : ℝ)..1, gnsLocalSemigroupCurve os w t) = 0
    rw [← (innerSL ℂ (gnsLocalVacuum os)).intervalIntegral_comp_comm h_int]
    have h_eq : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        innerSL ℂ (gnsLocalVacuum os) (gnsLocalSemigroupCurve os w t) = 0 := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      simp only [innerSL_apply_apply, gnsLocalSemigroupCurve, dite_eq_left ht.1]
      rw [← gnsLocalSemigroup_inner_symm os t ht.1,
          gnsLocalSemigroup_vacuum os t ht.1, hw_ortho]
    rw [intervalIntegral.integral_congr h_eq, intervalIntegral.integral_zero]
  have h_ne : ψ_val ≠ 0 := by
    intro h0
    have h_in0 : (inner ℂ w ψ_val).re = 0 := by rw [h0, inner_zero_right, Complex.zero_re]
    have h_in_eq : (inner ℂ w ψ_val).re =
        ∫ t in (0 : ℝ)..1, (inner ℂ w (gnsLocalSemigroupCurve os w t)).re := by
      change Complex.reCLM ((innerSL ℂ w) (∫ t in (0 : ℝ)..1, gnsLocalSemigroupCurve os w t)) = _
      have h_int_in : IntervalIntegrable
          (fun t => (innerSL ℂ w) (gnsLocalSemigroupCurve os w t)) volume 0 1 :=
        ((innerSL ℂ w).continuous.comp_continuousOn
          (h_cont.mono (by rw [Set.uIcc_of_le zero_le_one]; intro t ht; exact ht.1))).intervalIntegrable
      rw [← (innerSL ℂ w).intervalIntegral_comp_comm h_int,
          ← Complex.reCLM.intervalIntegral_comp_comm h_int_in]
      rfl
    have h_pos_fun : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ (inner ℂ w (gnsLocalSemigroupCurve os w t)).re := by
      intro t ht
      simp only [gnsLocalSemigroupCurve, dite_eq_left ht.1]
      have ht2 : 0 ≤ t / 2 := by linarith [ht.1]
      have h_add := ContinuousLinearMap.ext_iff.mp (gnsLocalSemigroup_add os (t / 2) (t / 2) ht2 ht2) w
      simp only [ContinuousLinearMap.comp_apply] at h_add
      have h_sq_op : gnsLocalSemigroup os t ht.1 w =
          gnsLocalSemigroup os (t / 2) ht2 (gnsLocalSemigroup os (t / 2) ht2 w) :=
        (ContinuousLinearMap.ext_iff.mp
          (gnsLocalSemigroup_eq_of_eq os (by ring : t = t / 2 + t / 2) ht.1 (add_nonneg ht2 ht2)) w).trans h_add
      rw [h_sq_op, ← gnsLocalSemigroup_inner_symm os (t / 2) ht2]
      have h_sq : (inner ℂ (gnsLocalSemigroup os (t / 2) ht2 w)
          (gnsLocalSemigroup os (t / 2) ht2 w)).re = ‖gnsLocalSemigroup os (t / 2) ht2 w‖ ^ 2 := by
        exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)
          (gnsLocalSemigroup os (t / 2) ht2 w : GNSCompletedHilbert os)).symm
      rw [h_sq]; exact sq_nonneg _
    have h_cont_re : ContinuousOn (fun t => (inner ℂ w (gnsLocalSemigroupCurve os w t)).re) (Set.Icc 0 1) :=
      Complex.continuous_re.comp_continuousOn
        ((innerSL ℂ w).continuous.comp_continuousOn (h_cont.mono fun t ht => ht.1))
    have h_at0 : 0 < (inner ℂ w (gnsLocalSemigroupCurve os w 0)).re := by
      have hz : gnsLocalSemigroupCurve os w 0 = w := by
        unfold gnsLocalSemigroupCurve; simp [gnsLocalSemigroup_zero]
      have h_sq : (inner ℂ w w).re = ‖w‖ ^ 2 :=
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (w : GNSCompletedHilbert os)).symm
      rw [hz, h_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    let c : ℝ := (inner ℂ w (gnsLocalSemigroupCurve os w 0)).re / 2
    have hc_pos : 0 < c := div_pos h_at0 zero_lt_two
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (h_cont_re 0 ⟨le_rfl, zero_le_one⟩) c hc_pos
    let η : ℝ := min 1 (δ / 2)
    have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hδ_pos zero_lt_two)
    have hη_le1 : η ≤ 1 := min_le_left _ _
    have h_int_lo : IntervalIntegrable (fun t => (inner ℂ w (gnsLocalSemigroupCurve os w t)).re) volume 0 η :=
      (h_cont_re.mono (by rw [Set.uIcc_of_le hη_pos.le]; intro t ht; exact ⟨ht.1, le_trans ht.2 hη_le1⟩)).intervalIntegrable
    have h_int_hi : IntervalIntegrable (fun t => (inner ℂ w (gnsLocalSemigroupCurve os w t)).re) volume η 1 :=
      (h_cont_re.mono (by rw [Set.uIcc_of_le hη_le1]; intro t ht; exact ⟨le_trans hη_pos.le ht.1, ht.2⟩)).intervalIntegrable
    have h_split := intervalIntegral.integral_add_adjacent_intervals h_int_lo h_int_hi
    have h_hi_nn : 0 ≤ ∫ t in η..1, (inner ℂ w (gnsLocalSemigroupCurve os w t)).re :=
      intervalIntegral.integral_nonneg hη_le1 fun t ht => h_pos_fun t ⟨le_trans hη_pos.le ht.1, ht.2⟩
    have h_lo_ge : c * η ≤ ∫ t in (0 : ℝ)..η, (inner ℂ w (gnsLocalSemigroupCurve os w t)).re := by
      have := intervalIntegral.integral_mono_on (f := fun _ : ℝ => c) hη_pos.le intervalIntegrable_const h_int_lo
        (fun t ht => by
          have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2 hη_le1⟩
          have hd : dist t 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
            exact lt_of_le_of_lt ht.2 (lt_of_le_of_lt (min_le_right _ _) (by linarith))
          have hb := hδ ht_icc hd
          rw [Real.dist_eq] at hb
          dsimp [c] at hb ⊢
          linarith [(abs_lt.mp hb).1])
      simpa [mul_comm] using this
    linarith [h_in0, h_in_eq, h_split, h_hi_nn, h_lo_ge, mul_pos hc_pos hη_pos]
  have h_H_le : ‖gnsLocalHamiltonian os ψ‖ ≤ 2 * ‖w‖ := by
    rw [h_H]
    have h1 : ‖gnsLocalSemigroup os 1 zero_le_one w‖ ≤ ‖w‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_right (gnsLocalSemigroup_norm_le_one os 1 zero_le_one) (norm_nonneg _)).trans_eq
          (one_mul _))
    calc ‖w - gnsLocalSemigroup os 1 zero_le_one w‖
        ≤ ‖w‖ + ‖gnsLocalSemigroup os 1 zero_le_one w‖ := norm_sub_le _ _
      _ ≤ 2 * ‖w‖ := by linarith
  have hψ_pos : 0 < ‖ψ_val‖ := norm_pos_iff.mpr h_ne
  let M : ℝ := 2 * ‖w‖ / ‖ψ_val‖
  have hM_pos : 0 < M := div_pos (mul_pos zero_lt_two (norm_pos_iff.mpr hw_ne)) hψ_pos
  refine ⟨M, ψ, hM_pos, h_ortho, h_ne, ?_⟩
  calc ‖gnsLocalHamiltonian os ψ‖
      ≤ 2 * ‖w‖ := h_H_le
    _ = M * ‖ψ_val‖ := (div_mul_cancel₀ (2 * ‖w‖) hψ_pos.ne').symm

/-- Full Track 3 Part A package inherited directly on `GNSLocalHilbert os`. -/
theorem gnsLocalHamiltonian_has_mass_gap_unconditional
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    Dense (gnsLocalHamiltonianDom os : Set (GNSLocalHilbert os)) ∧
    (∀ φ ψ : gnsLocalHamiltonianDom os,
      inner ℂ (gnsLocalHamiltonian os φ) ψ.1 = inner ℂ φ.1 (gnsLocalHamiltonian os ψ)) ∧
    (∀ ψ : gnsLocalHamiltonianDom os,
      0 ≤ (inner ℂ ψ.1 (gnsLocalHamiltonian os ψ)).re) ∧
    (gnsLocalHamiltonian os ⟨gnsLocalVacuum os, gnsLocalVacuum_mem_dom os⟩ = 0) ∧
    (0 < os.mass_rate) ∧
    (∀ ψ : gnsLocalHamiltonianDom os,
      inner ℂ (gnsLocalVacuum os) ψ.1 = 0 →
      os.mass_rate * ‖ψ.1‖ ≤ ‖gnsLocalHamiltonian os ψ‖) ∧
    (∃ (M : ℝ) (ψ : gnsLocalHamiltonianDom os),
      0 < M ∧
      inner ℂ (gnsLocalVacuum os) ψ.1 = 0 ∧
      ψ.1 ≠ 0 ∧
      ‖gnsLocalHamiltonian os ψ‖ ≤ M * ‖ψ.1‖) :=
  ⟨gnsLocalHamiltonianDom_dense os,
   gnsLocalHamiltonian_symmetric os,
   gnsLocalHamiltonian_nonneg os,
   gnsLocalHamiltonian_vacuum os,
   os.mass_rate_pos,
   gnsLocalHamiltonian_mass_gap_bound os,
   gnsLocalHamiltonian_finite_mass_witness os⟩

/-! ============================================================================
    SECTION 2: COUNTABLE `ℂ`-SPAN OF `Curv.Poly` & `SeparableSpace (GNSLocalHilbert os)`
    ============================================================================ -/

/-- The faithful `ℂ`-linear map `Curv.Poly →ₗ[ℂ] Curv.CoordPoly`. -/
def polyToCoordLinear
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) :
    Curv.Poly →ₗ[ℂ] Curv.CoordPoly where
  toFun := Curv.poly_to_coord
  map_add' := map_add Curv.poly_to_coord
  map_smul' c x := by
    simp only [RingHom.id_apply, Algebra.smul_def, map_mul, Curv.poly_to_coord_algebraMap]

theorem polyToCoordLinear_injective
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) :
    Function.Injective (polyToCoordLinear Curv) :=
  Curv.poly_to_coord_injective

/-- `Curv.CoordPoly` admits a countable `ℂ`-spanning set (monomials in iterated
    partial derivatives of `A_coord ν (b a)` for a finite basis `b` of `Curv.Lie`). -/
theorem coordPoly_exists_countable_span
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) :
    ∃ M : Set Curv.CoordPoly, M.Countable ∧ Submodule.span ℂ M = ⊤ := by
  let d := Module.finrank ℝ Curv.Lie
  let b : Module.Basis (Fin d) ℝ Curv.Lie := Module.finBasis ℝ Curv.Lie
  let genFn : List (Fin 4) × Fin 4 × Fin d → Curv.CoordPoly :=
    fun ⟨α, ν, a⟩ => α.foldr (fun μ P => Curv.coordDeriv μ P) (Curv.A_coord ν (b a))
  let genSet : Set Curv.CoordPoly := Set.range genFn
  have h_gen_count : genSet.Countable := Set.countable_range genFn
  let monomSet : Set Curv.CoordPoly :=
    Set.range (fun l : List (List (Fin 4) × Fin 4 × Fin d) => (l.map genFn).prod)
  have h_monom_count : monomSet.Countable := Set.countable_range _
  have h_one_mem : (1 : Curv.CoordPoly) ∈ monomSet := ⟨[], rfl⟩
  have h_gen_mem : ∀ x, x ∈ genSet → x ∈ monomSet := by
    rintro x ⟨idx, rfl⟩
    exact ⟨[idx], by simp⟩
  have h_mul_monom : ∀ x ∈ monomSet, ∀ y ∈ monomSet, x * y ∈ monomSet := by
    rintro _ ⟨l1, rfl⟩ _ ⟨l2, rfl⟩
    exact ⟨l1 ++ l2, by simp [List.map_append, List.prod_append]⟩
  have h_deriv_gen : ∀ μ x, x ∈ genSet → Curv.coordDeriv μ x ∈ genSet := by
    rintro μ _ ⟨⟨α, ν, a⟩, rfl⟩
    exact ⟨⟨μ :: α, ν, a⟩, rfl⟩
  have h_deriv_one : ∀ μ : Fin 4, Curv.coordDeriv μ 1 = 0 := by
    intro μ
    have h := Curv.coordDeriv_leibniz μ 1 1
    simp only [mul_one, one_mul] at h
    exact left_eq_add.mp h
  have h_deriv_monom : ∀ μ : Fin 4, ∀ l : List (List (Fin 4) × Fin 4 × Fin d),
      Curv.coordDeriv μ (l.map genFn).prod ∈ Submodule.span ℂ monomSet := by
    intro μ l
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, h_deriv_one]
      exact (Submodule.span ℂ monomSet).zero_mem
    | cons hd tl ih =>
      simp only [List.map_cons, List.prod_cons, Curv.coordDeriv_leibniz]
      refine (Submodule.span ℂ monomSet).add_mem ?_ ?_
      · have h1 : Curv.coordDeriv μ (genFn hd) ∈ monomSet := by
          obtain ⟨idx, hidx⟩ := h_deriv_gen μ (genFn hd) ⟨hd, rfl⟩
          exact ⟨[idx], by simpa using hidx⟩
        have h2 : (tl.map genFn).prod ∈ monomSet := ⟨tl, rfl⟩
        exact Submodule.subset_span (h_mul_monom _ h1 _ h2)
      · refine Submodule.span_induction ?_ ?_ ?_ ?_ ih
        · intro y hy
          exact Submodule.subset_span (h_mul_monom (genFn hd) (h_gen_mem _ ⟨hd, rfl⟩) y hy)
        · rw [mul_zero]; exact (Submodule.span ℂ monomSet).zero_mem
        · intro a b _ _ ha hb
          rw [mul_add]; exact (Submodule.span ℂ monomSet).add_mem ha hb
        · intro c a _ ha
          rw [mul_smul_comm]; exact (Submodule.span ℂ monomSet).smul_mem c ha
  let S_sub : Subalgebra ℂ Curv.CoordPoly :=
    { carrier := Submodule.span ℂ monomSet
      mul_mem' := by
        intro x y hx hy
        refine Submodule.span_induction (p := fun a _ => a * y ∈ Submodule.span ℂ monomSet) ?_ ?_ ?_ ?_ hx
        · intro a ha
          refine Submodule.span_induction (p := fun b _ => a * b ∈ Submodule.span ℂ monomSet) ?_ ?_ ?_ ?_ hy
          · intro b hb; exact Submodule.subset_span (h_mul_monom a ha b hb)
          · rw [mul_zero]; exact (Submodule.span ℂ monomSet).zero_mem
          · intro b₁ b₂ _ _ hb₁ hb₂
            rw [mul_add]; exact (Submodule.span ℂ monomSet).add_mem hb₁ hb₂
          · intro c b _ hb
            rw [mul_smul_comm]; exact (Submodule.span ℂ monomSet).smul_mem c hb
        · rw [zero_mul]; exact (Submodule.span ℂ monomSet).zero_mem
        · intro a₁ a₂ _ _ ha₁ ha₂
          rw [add_mul]; exact (Submodule.span ℂ monomSet).add_mem ha₁ ha₂
        · intro c a _ ha
          rw [smul_mul_assoc]; exact (Submodule.span ℂ monomSet).smul_mem c ha
      one_mem' := Submodule.subset_span h_one_mem
      add_mem' := fun ha hb => (Submodule.span ℂ monomSet).add_mem ha hb
      zero_mem' := (Submodule.span ℂ monomSet).zero_mem
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact (Submodule.span ℂ monomSet).smul_mem c (Submodule.subset_span h_one_mem) }
  have h_top : S_sub = ⊤ := by
    refine Curv.CoordPoly_generated S_sub ?_ ?_
    · intro μ X
      rw [← b.sum_repr X, map_sum]
      refine S_sub.sum_mem fun a _ => ?_
      rw [map_smul]
      change (b.repr X a : ℝ) • Curv.A_coord μ (b a) ∈ Submodule.span ℂ monomSet
      rw [show ((b.repr X a : ℝ) • Curv.A_coord μ (b a)) =
          ((b.repr X a : ℂ) • Curv.A_coord μ (b a)) by
        rw [Algebra.smul_def, Algebra.smul_def]; rfl]
      exact (Submodule.span ℂ monomSet).smul_mem _
        (Submodule.subset_span (h_gen_mem _ ⟨⟨[], μ, a⟩, rfl⟩))
    · intro μ f hf
      change f ∈ Submodule.span ℂ monomSet at hf
      change Curv.coordDeriv μ f ∈ Submodule.span ℂ monomSet
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨l, rfl⟩
        exact h_deriv_monom μ l
      · rw [map_zero]; exact (Submodule.span ℂ monomSet).zero_mem
      · intro a b _ _ ha hb
        rw [map_add]; exact (Submodule.span ℂ monomSet).add_mem ha hb
      · intro c a _ ha
        rw [map_smul]; exact (Submodule.span ℂ monomSet).smul_mem c ha
  refine ⟨monomSet, h_monom_count, ?_⟩
  ext x
  have hx : x ∈ S_sub := by rw [h_top]; trivial
  exact ⟨fun _ => trivial, fun _ => hx⟩

/-- **`Curv.Poly` admits a countable `ℂ`-spanning set**, obtained by pulling back a
    basis of the range of `polyToCoordLinear : Curv.Poly →ₗ[ℂ] Curv.CoordPoly`. -/
theorem curvPoly_exists_countable_span
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) :
    ∃ S : Set Curv.Poly, S.Countable ∧ Submodule.span ℂ S = ⊤ := by
  obtain ⟨M, hM_count, hM_span⟩ := coordPoly_exists_countable_span Curv
  have : Countable M := hM_count.to_subtype
  have h_rank_coord : Module.rank ℂ Curv.CoordPoly ≤ Cardinal.aleph0 := by
    have h1 := rank_span_le (R := ℂ) M
    rw [hM_span, rank_top] at h1
    exact h1.trans (Cardinal.mk_le_aleph0)
  let W : Submodule ℂ Curv.CoordPoly := LinearMap.range (polyToCoordLinear Curv)
  have h_rank_W : Module.rank ℂ W ≤ Cardinal.aleph0 :=
    (Submodule.rank_le W).trans h_rank_coord
  let bW := Module.Basis.ofVectorSpace ℂ W
  have h_card_bW : Cardinal.mk (Module.Basis.ofVectorSpaceIndex ℂ W) ≤ Cardinal.aleph0 := by
    have hmk := bW.mk_eq_rank
    simpa [Cardinal.lift_id] using hmk.trans_le (Cardinal.lift_le.mpr h_rank_W)
  have : Countable (Module.Basis.ofVectorSpaceIndex ℂ W) :=
    Cardinal.mk_le_aleph0_iff.mp h_card_bW
  let e : Curv.Poly ≃ₗ[ℂ] W := LinearEquiv.ofInjective (polyToCoordLinear Curv)
    (polyToCoordLinear_injective Curv)
  let S : Set Curv.Poly := Set.range (fun i => e.symm (bW i))
  refine ⟨S, Set.countable_range _, ?_⟩
  rw [eq_top_iff]
  intro p _
  have hp : e p ∈ Submodule.span ℂ (Set.range bW) := by rw [bW.span_eq]; trivial
  have hmap := Submodule.mem_map_of_mem (f := e.symm.toLinearMap) hp
  rw [Submodule.map_span] at hmap
  have h_eq_img : e.symm.toLinearMap '' Set.range bW = S := by
    ext q; constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨bW i, ⟨i, rfl⟩, rfl⟩
  rw [h_eq_img] at hmap
  simpa using hmap

/-- `ℂ`-multilinearity of `gnsLocalSingleState` in each `.localCurv` slot. -/
theorem gnsLocalSingleState_update_linear
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (n : ℕ) (ops : Fin n → Curv.Poly) (i : Fin n)
    (c1 c2 : ℂ) (P1 P2 : Curv.Poly)
    (X : Fin n → EuclideanSpace4) (h_order : StrictlyTimeOrderedPos X) :
    gnsLocalSingleState os n (Function.update ops i (c1 • P1 + c2 • P2)) X h_order =
      c1 • gnsLocalSingleState os n (Function.update ops i P1) X h_order +
      c2 • gnsLocalSingleState os n (Function.update ops i P2) X h_order := by
  let f0 := mkLocalTestData n (Function.update ops i (c1 • P1 + c2 • P2)) X h_order
  let f1 := mkLocalTestData n (Function.update ops i P1) X h_order
  let f2 := mkLocalTestData n (Function.update ops i P2) X h_order
  let diff : GNSCompletedHilbert os :=
    gnsSingleState os f0 - (c1 • gnsSingleState os f1 + c2 • gnsSingleState os f2)
  suffices h0 : diff = 0 by
    apply Subtype.ext
    exact sub_eq_zero.mp h0
  have h_in_zero : ∀ (g : PositiveTimeTestData G Curv),
      sesqOS os g f0 = c1 * sesqOS os g f1 + c2 * sesqOS os g f2 := by
    intro g
    unfold sesqOS osSesquilinearForm
    let k : Fin (g.deg + n) := ⟨g.deg + i.val, by omega⟩
    let base : Fin (g.deg + n) → ObservableLabel G Curv :=
      safeReflectConcatLabels g.ops (fun j => .localCurv (ops j))
    have h_upd : ∀ Q : Curv.Poly,
        safeReflectConcatLabels g.ops (fun j => .localCurv (Function.update ops i Q j)) =
          Function.update base k (.localCurv Q) := by
      intro Q; ext m
      by_cases h1 : m.val < g.deg
      · have hmk : m ≠ k := by intro he; have := congrArg Fin.val he; dsimp [k] at this; omega
        simp [safeReflectConcatLabels, base, h1, hmk]
      · by_cases h2 : (⟨m.val - g.deg, by omega⟩ : Fin n) = i
        · have hmk : m = k := Fin.ext (by have := congrArg Fin.val h2; dsimp [k] at *; omega)
          subst hmk
          simp [safeReflectConcatLabels, k]
        · have hmk : m ≠ k := by
            intro he; apply h2; ext; have := congrArg Fin.val he; dsimp [k] at *; omega
          simp [safeReflectConcatLabels, base, h1, h2, hmk]
    dsimp [f0, f1, f2, mkLocalTestData]
    rw [h_upd (c1 • P1 + c2 • P2), h_upd P1, h_upd P2]
    exact os.schwinger_local_linear (g.deg + n) base k c1 c2 P1 P2
      (safeReflectConcatMixed g.X X)
      (safeReflectConcatMixed_pairwise_ne g.h_pos h_order.1
        (strictlyTimeOrderedPos_pairwise_ne g.h_order)
        (strictlyTimeOrderedPos_pairwise_ne h_order))
  have h_lin_zero : sesqOSLinear os
      (Finsupp.single f0 1 - (c1 • Finsupp.single f1 1 + c2 • Finsupp.single f2 1))
      (Finsupp.single f0 1 - (c1 • Finsupp.single f1 1 + c2 • Finsupp.single f2 1)) = 0 := by
    let φ : FormalPosTimeState G Curv :=
      Finsupp.single f0 1 - (c1 • Finsupp.single f1 1 + c2 • Finsupp.single f2 1)
    have h_right : ∀ g : PositiveTimeTestData G Curv,
        sesqOSLinear os (Finsupp.single g 1) φ = 0 := by
      intro g
      dsimp [φ]
      rw [sub_eq_add_neg, ← neg_one_smul ℂ (c1 • Finsupp.single f1 1 + c2 • Finsupp.single f2 1)]
      rw [sesqOSLinear_add_right, sesqOSLinear_smul_right, sesqOSLinear_add_right,
        sesqOSLinear_smul_right, sesqOSLinear_smul_right,
        sesqOSLinear_single_single, sesqOSLinear_single_single, sesqOSLinear_single_single]
      simp only [map_one, one_mul, mul_one, neg_mul, h_in_zero g]
      ring
    change sesqOSLinear os φ φ = 0
    have h_l0 : sesqOSLinear os (Finsupp.single f0 1) φ = 0 := h_right f0
    have h_l1 : sesqOSLinear os (Finsupp.single f1 1) φ = 0 := h_right f1
    have h_l2 : sesqOSLinear os (Finsupp.single f2 1) φ = 0 := h_right f2
    have hφ_eq : φ = Finsupp.single f0 1 + (-1 : ℂ) • (c1 • Finsupp.single f1 1 + c2 • Finsupp.single f2 1) := by
      dsimp [φ]; rw [sub_eq_add_neg, neg_one_smul]
    calc sesqOSLinear os φ φ
        = sesqOSLinear os (Finsupp.single f0 1 + (-1 : ℂ) • (c1 • Finsupp.single f1 1 + c2 • Finsupp.single f2 1)) φ := by
          rw [← hφ_eq]
      _ = sesqOSLinear os (Finsupp.single f0 1) φ +
          (starRingEnd ℂ) (-1 : ℂ) *
            ((starRingEnd ℂ) c1 * sesqOSLinear os (Finsupp.single f1 1) φ +
             (starRingEnd ℂ) c2 * sesqOSLinear os (Finsupp.single f2 1) φ) := by
          rw [sesqOSLinear_add_left, sesqOSLinear_smul_left, sesqOSLinear_add_left,
            sesqOSLinear_smul_left, sesqOSLinear_smul_left]
      _ = 0 := by rw [h_l0, h_l1, h_l2]; ring
  have h_norm_sq : ‖diff‖ ^ 2 = 0 := by
    have h_eq : diff = gnsLinearToCompleted os (Submodule.Quotient.mk
        (Finsupp.single f0 1 - (c1 • Finsupp.single f1 1 + c2 • Finsupp.single f2 1))) := by
      dsimp [diff, gnsSingleState]
      rw [← map_smul, ← map_smul, ← map_add, ← map_sub]
    rw [h_eq, (gnsLinearToCompleted os).norm_map, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    change (sesqOSHerm os _ _).re = 0
    rw [sesqOSHerm_self_re, h_lin_zero, Complex.zero_re]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h_norm_sq)

private theorem timeReflect_coord_zero' (x : EuclideanSpace4) :
    toCoords (timeReflect x) 0 = -toCoords x 0 := rfl

private theorem safeReflectConcatMixed_noncoincident
    {n m : ℕ} {X : Fin n → EuclideanSpace4} {Y : Fin m → EuclideanSpace4}
    (hX : StrictlyTimeOrderedPos X) (hY : StrictlyTimeOrderedPos Y) :
    ∀ i j : Fin (n + m), i ≠ j →
      safeReflectConcatMixed X Y i ≠ safeReflectConcatMixed X Y j := by
  intro i j hij heq
  have ht := congrArg (fun v => toCoords v 0) heq
  unfold safeReflectConcatMixed at ht
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp only [dite_eq_left hi, dite_eq_left hj, timeReflect_coord_zero'] at ht
    have ht' : toCoords (X ⟨n - 1 - i.val, by omega⟩) 0 =
        toCoords (X ⟨n - 1 - j.val, by omega⟩) 0 := by linarith
    have h_idx := hX.2.injective ht'
    have hv := congrArg Fin.val h_idx
    dsimp at hv
    exact hij (Fin.ext (by omega))
  · simp only [dite_eq_left hi, dite_eq_right hj, timeReflect_coord_zero'] at ht
    linarith [hX.1 ⟨n - 1 - i.val, by omega⟩, hY.1 ⟨j.val - n, by omega⟩]
  · simp only [dite_eq_right hi, dite_eq_left hj, timeReflect_coord_zero'] at ht
    linarith [hY.1 ⟨i.val - n, by omega⟩, hX.1 ⟨n - 1 - j.val, by omega⟩]
  · simp only [dite_eq_right hi, dite_eq_right hj] at ht
    have h_idx := hY.2.injective ht
    have hv := congrArg Fin.val h_idx
    dsimp at hv
    exact hij (Fin.ext (by omega))

private theorem continuous_safeReflectConcatMixed {n m : ℕ} :
    Continuous (fun p : (Fin n → EuclideanSpace4) × (Fin m → EuclideanSpace4) =>
      safeReflectConcatMixed p.1 p.2) := by
  refine continuous_pi fun k => ?_
  unfold safeReflectConcatMixed
  split_ifs with hk
  · have h_coord : Continuous fun x : EuclideanSpace4 => timeReflect x := by
      have : Continuous (fun x : EuclideanSpace4 => (WithLp.equiv 2 (Fin 4 → ℝ)) (timeReflect x)) := by
        refine continuous_pi fun μ => ?_
        fin_cases μ
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).neg
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous
      exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp this
    exact h_coord.comp ((continuous_apply (⟨n - 1 - k.val, by omega⟩ : Fin n)).comp continuous_fst)
  · exact (continuous_apply (⟨k.val - n, by omega⟩ : Fin m)).comp continuous_snd

/-- Continuity of `X ↦ gnsLocalSingleState os n ops X` on `StrictlyTimeOrderedPos`,
    proved directly from `os.schwinger_continuousOn`. -/
theorem gnsSingleState_local_continuousOn
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (n : ℕ) (ops : Fin n → Curv.Poly) :
    ∀ X (hX : StrictlyTimeOrderedPos X),
      Tendsto
        (fun Y : {Z : Fin n → EuclideanSpace4 // StrictlyTimeOrderedPos Z} =>
          gnsLocalSingleState os n ops Y.1 Y.2)
        (nhds ⟨X, hX⟩)
        (nhds (gnsLocalSingleState os n ops X hX)) := by
  intro X hX
  let baseOps := safeReflectConcatLabels (fun i : Fin n => (ObservableLabel.localCurv (ops i) : ObservableLabel G Curv))
    (fun j : Fin n => .localCurv (ops j))
  let NC : Set (Fin (n + n) → EuclideanSpace4) := {z | ∀ i j, i ≠ j → z i ≠ z j}
  have hS_cont : ContinuousWithinAt (os.schwinger (n + n) baseOps) NC
      (safeReflectConcatMixed X X) :=
    os.schwinger_continuousOn (n + n) baseOps _ (safeReflectConcatMixed_noncoincident hX hX)
  have h_pair_cont : ∀ (g : {Z : Fin n → EuclideanSpace4 // StrictlyTimeOrderedPos Z} →
      (Fin n → EuclideanSpace4) × (Fin n → EuclideanSpace4)),
      Continuous g →
      g ⟨X, hX⟩ = (X, X) →
      (∀ Y, (g Y).1 ∈ {Z | StrictlyTimeOrderedPos Z} ∧ (g Y).2 ∈ {Z | StrictlyTimeOrderedPos Z}) →
      Tendsto (fun Y => (os.schwinger (n + n) baseOps (safeReflectConcatMixed (g Y).1 (g Y).2)).re)
        (nhds ⟨X, hX⟩)
        (nhds (os.schwinger (n + n) baseOps (safeReflectConcatMixed X X)).re) := by
    intro g hg hg0 hgm
    have h_map : Tendsto (fun Y => safeReflectConcatMixed (g Y).1 (g Y).2)
        (nhds ⟨X, hX⟩) (nhdsWithin (safeReflectConcatMixed X X) NC) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have ht := ((continuous_safeReflectConcatMixed (n := n) (m := n)).comp hg).continuousAt.tendsto (x := ⟨X, hX⟩)
        simpa [Function.comp_def, hg0] using ht
      · exact Eventually.of_forall fun Y => safeReflectConcatMixed_noncoincident (hgm Y).1 (hgm Y).2
    exact Complex.continuous_re.continuousAt.tendsto.comp (hS_cont.tendsto.comp h_map)
  have h_YY := h_pair_cont (fun Y => (Y.1, Y.1)) (continuous_subtype_val.prodMk continuous_subtype_val)
    rfl (fun Y => ⟨Y.2, Y.2⟩)
  have h_XY := h_pair_cont (fun Y => (X, Y.1)) (continuous_const.prodMk continuous_subtype_val)
    rfl (fun Y => ⟨hX, Y.2⟩)
  have h_YX := h_pair_cont (fun Y => (Y.1, X)) (continuous_subtype_val.prodMk continuous_const)
    rfl (fun Y => ⟨Y.2, hX⟩)
  have h_norm_sq_eq : ∀ Y : {Z : Fin n → EuclideanSpace4 // StrictlyTimeOrderedPos Z},
      ‖gnsLocalSingleState os n ops Y.1 Y.2 - gnsLocalSingleState os n ops X hX‖ ^ 2 =
        (os.schwinger (n + n) baseOps (safeReflectConcatMixed Y.1 Y.1)).re +
        (os.schwinger (n + n) baseOps (safeReflectConcatMixed X X)).re -
        (os.schwinger (n + n) baseOps (safeReflectConcatMixed X Y.1)).re -
        (os.schwinger (n + n) baseOps (safeReflectConcatMixed Y.1 X)).re := by
    intro Y
    let fY := mkLocalTestData n ops Y.1 Y.2
    let fX := mkLocalTestData n ops X hX
    change ‖gnsSingleState os fY - gnsSingleState os fX‖ ^ 2 = _
    have h_eq : gnsSingleState os fY - gnsSingleState os fX =
        gnsLinearToCompleted os (Submodule.Quotient.mk (Finsupp.single fY 1 - Finsupp.single fX 1)) := by
      simp [gnsSingleState, map_sub, Submodule.Quotient.mk_sub]
    rw [h_eq, (gnsLinearToCompleted os).norm_map, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    change (sesqOSHerm os (Finsupp.single fY 1 - Finsupp.single fX 1)
      (Finsupp.single fY 1 - Finsupp.single fX 1)).re = _
    rw [sesqOSHerm_self_re, sub_eq_add_neg, ← neg_one_smul ℂ (Finsupp.single fX 1)]
    rw [sesqOSLinear_add_left, sesqOSLinear_add_right, sesqOSLinear_add_right,
      sesqOSLinear_smul_left, sesqOSLinear_smul_left, sesqOSLinear_smul_right, sesqOSLinear_smul_right,
      sesqOSLinear_single_single, sesqOSLinear_single_single,
      sesqOSLinear_single_single, sesqOSLinear_single_single]
    simp only [map_one, map_neg, one_mul, mul_one, neg_mul, mul_neg, neg_neg, Complex.add_re, Complex.neg_re]
    change (os.schwinger (n + n) baseOps (safeReflectConcatMixed Y.1 Y.1)).re +
      -(os.schwinger (n + n) baseOps (safeReflectConcatMixed Y.1 X)).re +
      (-(os.schwinger (n + n) baseOps (safeReflectConcatMixed X Y.1)).re +
        (os.schwinger (n + n) baseOps (safeReflectConcatMixed X X)).re) = _
    ring
  have h_tendsto_sq : Tendsto
      (fun Y : {Z : Fin n → EuclideanSpace4 // StrictlyTimeOrderedPos Z} =>
        ‖gnsLocalSingleState os n ops Y.1 Y.2 - gnsLocalSingleState os n ops X hX‖ ^ 2)
      (nhds ⟨X, hX⟩) (nhds 0) := by
    simp_rw [h_norm_sq_eq]
    have hc : Tendsto (fun _ : {Z : Fin n → EuclideanSpace4 // StrictlyTimeOrderedPos Z} =>
        (os.schwinger (n + n) baseOps (safeReflectConcatMixed X X)).re)
        (nhds ⟨X, hX⟩)
        (nhds (os.schwinger (n + n) baseOps (safeReflectConcatMixed X X)).re) := tendsto_const_nhds
    have h := ((h_YY.add hc).sub h_XY).sub h_YX
    convert h using 1
    ring_nf
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_sqrt := Real.continuous_sqrt.continuousAt.tendsto.comp h_tendsto_sq
  rw [Real.sqrt_zero] at h_sqrt
  exact h_sqrt.congr fun Y => Real.sqrt_sq (norm_nonneg _)

/-- Helper converting a rational 4-tuple into `EuclideanSpace4`. -/
noncomputable def qVec4 (q : Fin 4 → ℚ) : EuclideanSpace4 :=
  vec4 (q 0 : ℝ) (q 1 : ℝ) (q 2 : ℝ) (q 3 : ℝ)

private theorem isOpen_strictlyTimeOrderedPos (n : ℕ) :
    IsOpen {X : Fin n → EuclideanSpace4 | StrictlyTimeOrderedPos X} := by
  have h_coord : ∀ i : Fin n, Continuous (fun X : Fin n → EuclideanSpace4 => toCoords (X i) 0) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp (continuous_apply i)
  have h1 : IsOpen {X : Fin n → EuclideanSpace4 | ∀ i : Fin n, 0 < toCoords (X i) 0} := by
    rw [show {X : Fin n → EuclideanSpace4 | ∀ i : Fin n, 0 < toCoords (X i) 0} =
      ⋂ i : Fin n, {X | 0 < toCoords (X i) 0} by ext; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (h_coord i)
  have h2 : IsOpen {X : Fin n → EuclideanSpace4 | StrictMono (fun i : Fin n => toCoords (X i) 0)} := by
    have heq : {X : Fin n → EuclideanSpace4 | StrictMono (fun i : Fin n => toCoords (X i) 0)} =
        ⋂ (i : Fin n) (j : Fin n) (_ : i < j), {X | toCoords (X i) 0 < toCoords (X j) 0} := by
      ext X; simp [StrictMono]
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (h_coord i) (h_coord j)
  exact h1.inter h2

private theorem dense_rat_config (n : ℕ) :
    DenseRange (fun qs : Fin n → Fin 4 → ℚ => fun i => qVec4 (qs i)) := by
  intro X
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h_ex : ∀ i : Fin n, ∀ μ : Fin 4, ∃ q : ℚ, |(q : ℝ) - toCoords (X i) μ| < ε / 4 := by
    intro i μ
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show toCoords (X i) μ - ε / 4 < toCoords (X i) μ + ε / 4 by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose qs hqs using h_ex
  refine ⟨fun i => qVec4 (qs i), ⟨qs, rfl⟩, ?_⟩
  rw [dist_pi_lt_iff hε]
  intro i
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have h_sum_lt : ∑ μ : Fin 4, ‖(X i - qVec4 (qs i)) μ‖ ^ 2 < ε ^ 2 := by
    have h_term : ∀ μ : Fin 4, ‖(X i - qVec4 (qs i)) μ‖ ^ 2 < (ε / 4) ^ 2 := by
      intro μ
      rw [Real.norm_eq_abs, sq_abs]
      have hsub : (X i - qVec4 (qs i)) μ = toCoords (X i) μ - (qs i μ : ℝ) := by
        fin_cases μ <;> rfl
      rw [hsub]
      have hq := hqs i μ
      rw [abs_sub_comm] at hq
      have h_sq : |(toCoords (X i) μ - (qs i μ : ℝ))| ^ 2 < (ε / 4) ^ 2 :=
        pow_lt_pow_left₀ hq (abs_nonneg _) (by norm_num)
      simpa [sq_abs] using h_sq
    have h4 : ∑ μ : Fin 4, ‖(X i - qVec4 (qs i)) μ‖ ^ 2 < 4 * (ε / 4) ^ 2 := by
      calc ∑ μ : Fin 4, ‖(X i - qVec4 (qs i)) μ‖ ^ 2
          < ∑ _μ : Fin 4, (ε / 4) ^ 2 :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun μ _ => h_term μ
        _ = 4 * (ε / 4) ^ 2 := by simp
    nlinarith
  have h_sqrt := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _) h_sum_lt
  simpa [Real.sqrt_sq hε.le] using h_sqrt

/-- **Separability of `GNSLocalHilbert os`** (using `os.schwinger_continuousOn`,
    rational coordinates `ℚ⁴ⁿ`, the countable `ℂ`-spanning set of `Curv.Poly`,
    and `ℚ + iℚ` coefficients). -/
instance gnsLocalHilbert_separableSpace
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    TopologicalSpace.SeparableSpace (GNSLocalHilbert os) := by
  obtain ⟨S, hS_count, hS_span⟩ := curvPoly_exists_countable_span Curv
  have : Countable S := hS_count.to_subtype
  -- Countable generator set indexed by `n`, `ops : Fin n → S`, `qs : Fin n → Fin 4 → ℚ`
  let GenIdx := Σ (n : ℕ), (Fin n → S) × {qs : Fin n → Fin 4 → ℚ // StrictlyTimeOrderedPos (fun i => qVec4 (qs i))}
  have : Countable GenIdx := by infer_instance
  let genMap : GenIdx → GNSLocalHilbert os := fun ⟨n, ops, qs⟩ =>
    gnsLocalSingleState os n (fun i => (ops i).1) (fun i => qVec4 (qs.1 i)) qs.2
  let qiToC : ℚ × ℚ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  let D : Set (GNSLocalHilbert os) :=
    Set.range (fun l : List ((ℚ × ℚ) × GenIdx) => (l.map fun p => qiToC p.1 • genMap p.2).sum)
  have hD_count : D.Countable := Set.countable_range _
  -- Step 1: every `gnsLocalSingleState os n ops X hX` lies in `closure D`
  have h_add_mem : ∀ {x y : GNSLocalHilbert os}, x ∈ closure D → y ∈ closure D → x + y ∈ closure D := by
    intro x y hx hy
    have hD_add : ∀ a ∈ D, ∀ b ∈ D, a + b ∈ D := by
      rintro _ ⟨l1, rfl⟩ _ ⟨l2, rfl⟩
      exact ⟨l1 ++ l2, by simp [List.map_append, List.sum_append]⟩
    have h_l : ∀ a ∈ D, a + y ∈ closure D := fun a ha =>
      closure_minimal (show D ⊆ (fun b => a + b) ⁻¹' closure D from
        fun b hb => subset_closure (hD_add a ha b hb))
        (isClosed_closure.preimage (continuous_const.add continuous_id)) hy
    exact closure_minimal (show D ⊆ (fun a => a + y) ⁻¹' closure D from fun a ha => h_l a ha)
      (isClosed_closure.preimage (continuous_id.add continuous_const)) hx
  have h_zero_mem : (0 : GNSLocalHilbert os) ∈ closure D :=
    subset_closure ⟨[], by simp⟩
  have h_qi_dense : DenseRange qiToC := by
    intro z
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re + ε / 2 by linarith)
    obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im + ε / 2 by linarith)
    refine ⟨qiToC (q1, q2), ⟨(q1, q2), rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have h1 : |z.re - (q1 : ℝ)| < ε / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have h2 : |z.im - (q2 : ℝ)| < ε / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    calc ‖z - qiToC (q1, q2)‖
        ≤ |(z - qiToC (q1, q2)).re| + |(z - qiToC (q1, q2)).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |z.re - (q1 : ℝ)| + |z.im - (q2 : ℝ)| := by simp [qiToC]
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  have h_smul_mem : ∀ (c : ℂ) {x : GNSLocalHilbert os}, x ∈ closure D → c • x ∈ closure D := by
    intro c x hx
    have hD_smul : ∀ (p : ℚ × ℚ) a, a ∈ D → qiToC p • a ∈ D := by
      rintro p _ ⟨l, rfl⟩
      let qmul : ℚ × ℚ → ℚ × ℚ := fun r => (p.1 * r.1 - p.2 * r.2, p.1 * r.2 + p.2 * r.1)
      have h_eq : ∀ r : ℚ × ℚ, qiToC (qmul r) = qiToC p * qiToC r := fun r => by
        dsimp [qiToC, qmul]; push_cast; ring_nf; simp [Complex.I_sq]; ring
      refine ⟨l.map fun t => (qmul t.1, t.2), ?_⟩
      induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, smul_add, ih, h_eq, mul_smul]
    have h_q : ∀ p : ℚ × ℚ, qiToC p • x ∈ closure D := fun p =>
      closure_minimal (show D ⊆ (fun a : GNSLocalHilbert os => qiToC p • a) ⁻¹' closure D from
        fun a ha => subset_closure (hD_smul p a ha))
        (isClosed_closure.preimage (continuous_const_smul (qiToC p))) hx
    exact closure_minimal (show Set.range qiToC ⊆ (fun z : ℂ => z • x) ⁻¹' closure D from
      by rintro _ ⟨p, rfl⟩; exact h_q p)
      (isClosed_closure.preimage (continuous_id.smul continuous_const)) (h_qi_dense c)
  have h_basis_state : ∀ (n : ℕ) (ops : Fin n → S) (X : Fin n → EuclideanSpace4)
      (hX : StrictlyTimeOrderedPos X),
      gnsLocalSingleState os n (fun i => (ops i).1) X hX ∈ closure D := by
    intro n ops X hX
    have h_cont := gnsSingleState_local_continuousOn os n (fun i => (ops i).1) X hX
    have h_open := isOpen_strictlyTimeOrderedPos n
    have h_in_cl : (⟨X, hX⟩ : {Z : Fin n → EuclideanSpace4 // StrictlyTimeOrderedPos Z}) ∈
        closure {Y | ∃ qs : Fin n → Fin 4 → ℚ, Y.1 = fun i => qVec4 (qs i)} := by
      rw [mem_closure_iff]
      intro U hU hXU
      rw [isOpen_induced_iff] at hU
      obtain ⟨V, hV, rfl⟩ := hU
      have h_nhd := (hV.inter h_open).mem_nhds ⟨hXU, hX⟩
      rw [Metric.mem_nhds_iff] at h_nhd
      obtain ⟨ε, hε, hball⟩ := h_nhd
      obtain ⟨Y, ⟨qs, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (dense_rat_config n X) ε hε
      have hmem := hball (by simpa [Metric.mem_ball, dist_comm] using hdist)
      exact ⟨⟨fun i => qVec4 (qs i), hmem.2⟩, hmem.1, ⟨qs, rfl⟩⟩
    rw [Metric.mem_closure_iff]
    intro r hr
    obtain ⟨U, hU_sub, hU, hXU⟩ := mem_nhds_iff.mp (h_cont (Metric.ball_mem_nhds _ hr))
    obtain ⟨Y, hYU, ⟨qs, hqs⟩⟩ := mem_closure_iff.mp h_in_cl U hU hXU
    have hq_ord : StrictlyTimeOrderedPos (fun i => qVec4 (qs i)) := by rw [← hqs]; exact Y.2
    have h_eq : gnsLocalSingleState os n (fun i => (ops i).1) Y.1 Y.2 =
        genMap ⟨n, ops, ⟨qs, hq_ord⟩⟩ := by
      dsimp [genMap]
      apply Subtype.ext
      change gnsSingleState os (mkLocalTestData n _ Y.1 Y.2) =
        gnsSingleState os (mkLocalTestData n _ (fun i => qVec4 (qs i)) hq_ord)
      congr 1; unfold mkLocalTestData
      have : ∀ {A B : Fin n → EuclideanSpace4} (h : A = B)
          (hA : StrictlyTimeOrderedPos A) (hB : StrictlyTimeOrderedPos B),
          (⟨n, fun i => .localCurv (ops i).1, A, hA.1, hA⟩ : PositiveTimeTestData G Curv) =
          ⟨n, fun i => .localCurv (ops i).1, B, hB.1, hB⟩ := by
        rintro A _ rfl hA hB; rfl
      exact this hqs Y.2 hq_ord
    refine ⟨genMap ⟨n, ops, ⟨qs, hq_ord⟩⟩, ⟨[((1, 0), ⟨n, ops, ⟨qs, hq_ord⟩⟩)], by simp [qiToC]⟩, ?_⟩
    rw [← h_eq, dist_comm]
    exact hU_sub hYU
  -- Step 2: extend from `S` to all `Curv.Poly` slot-by-slot using `gnsLocalSingleState_update_linear`
  let closureSub : Submodule ℂ (GNSLocalHilbert os) :=
    { carrier := closure D
      add_mem' := fun hx hy => h_add_mem hx hy
      zero_mem' := h_zero_mem
      smul_mem' := fun c _ hx => h_smul_mem c hx }
  have h_all_single : ∀ (n : ℕ) (ops : Fin n → Curv.Poly) (X : Fin n → EuclideanSpace4)
      (hX : StrictlyTimeOrderedPos X),
      gnsLocalSingleState os n ops X hX ∈ closureSub := by
    intro n ops X hX
    have h_ind : ∀ (k : ℕ) (hk : k ≤ n) (ops' : Fin n → Curv.Poly),
        (∀ i : Fin n, k ≤ i.val → ops' i ∈ S) →
        gnsLocalSingleState os n ops' X hX ∈ closureSub := by
      intro k
      induction k with
      | zero =>
        intro _ ops' hmem
        have h := h_basis_state n (fun i => ⟨ops' i, hmem i (Nat.zero_le _)⟩) X hX
        exact h
      | succ k ih =>
        intro hk ops' hmem
        let idx : Fin n := ⟨k, by omega⟩
        have h_p : ops' idx ∈ Submodule.span ℂ S := by rw [hS_span]; trivial
        have h_gen : ∀ Q ∈ Submodule.span ℂ S,
            gnsLocalSingleState os n (Function.update ops' idx Q) X hX ∈ closureSub := by
          intro Q hQ
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
          · intro s hs
            refine ih (by omega) (Function.update ops' idx s) fun i hi => ?_
            by_cases h_eq : i = idx
            · subst h_eq; simp [hs]
            · simp only [Function.update_of_ne h_eq]
              have hne : i.val ≠ k := fun h => h_eq (Fin.ext h)
              exact hmem i (by omega)
          · have h0 : gnsLocalSingleState os n (Function.update ops' idx 0) X hX = 0 := by
              have h := gnsLocalSingleState_update_linear os n ops' idx 0 0 0 0 X hX
              simpa using h
            rw [h0]; exact closureSub.zero_mem
          · intro a b _ _ ha hb
            have h := gnsLocalSingleState_update_linear os n ops' idx 1 1 a b X hX
            simp only [one_smul] at h
            rw [h]; exact closureSub.add_mem ha hb
          · intro c a _ ha
            have h := gnsLocalSingleState_update_linear os n ops' idx c 0 a 0 X hX
            simp only [zero_smul, add_zero] at h
            rw [h]; exact closureSub.smul_mem c ha
        simpa [Function.update_eq_self] using h_gen (ops' idx) h_p
    exact h_ind n le_rfl ops fun i hi => absurd hi (by omega)
  -- Step 3: `closure D = Set.univ`
  have hD_dense : Dense D := by
    rw [dense_iff_closure_eq]
    refine Set.eq_univ_of_forall fun ψ => ?_
    have h_pre_sub : (gnsLocalPreSubmodule os : Set (GNSCompletedHilbert os)) ⊆
        (Subtype.val : GNSLocalHilbert os → GNSCompletedHilbert os) '' closure D := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro y ⟨f, hf, rfl⟩
        choose P hP using hf
        have hf_eq : f = mkLocalTestData f.deg P f.X f.h_order := by
          cases f with | mk d ops X hpos hord =>
          dsimp at P hP; unfold mkLocalTestData; congr 1; funext i; exact hP i
        refine ⟨gnsLocalSingleState os f.deg P f.X f.h_order, h_all_single _ _ _ _, ?_⟩
        exact congrArg (gnsSingleState os) hf_eq.symm
      · exact ⟨0, closureSub.zero_mem, rfl⟩
      · rintro a b _ _ ⟨a', ha', rfl⟩ ⟨b', hb', rfl⟩
        exact ⟨a' + b', closureSub.add_mem ha' hb', rfl⟩
      · rintro c a _ ⟨a', ha', rfl⟩
        exact ⟨c • a', closureSub.smul_mem c ha', rfl⟩
    have h_cl_img : IsClosed ((Subtype.val : GNSLocalHilbert os → GNSCompletedHilbert os) '' closure D) :=
      (gnsLocalSubmodule_isClosed os).isClosedMap_subtype_val _ isClosed_closure
    have h_in := closure_minimal h_pre_sub h_cl_img ψ.2
    obtain ⟨φ, hφ, hφ_eq⟩ := h_in
    have : φ = ψ := Subtype.ext hφ_eq
    simpa [this] using hφ
  exact ⟨⟨D, hD_count, hD_dense⟩⟩

/-! ============================================================================
    SECTION 3: UNITARY SPATIAL TRANSLATION GROUP `U(a)` (`a : Fin 3 → ℝ`)
    ============================================================================ -/

/-- Pure spatial Euclidean vector `(0, a₀, a₁, a₂) ∈ EuclideanSpace4`. -/
def spatialVec (a : Fin 3 → ℝ) : EuclideanSpace4 :=
  vec4 0 (a 0) (a 1) (a 2)

@[simp]
theorem spatialVec_zero : spatialVec 0 = 0 := by
  ext μ; fin_cases μ <;> simp [spatialVec, vec4, ofCoords]

@[simp]
theorem spatialVec_add (a b : Fin 3 → ℝ) :
    spatialVec (a + b) = spatialVec a + spatialVec b := by
  ext μ; fin_cases μ <;> simp [spatialVec, vec4, ofCoords]

@[simp]
theorem spatialVec_neg (a : Fin 3 → ℝ) :
    spatialVec (-a) = -spatialVec a := by
  ext μ; fin_cases μ <;> simp [spatialVec, vec4, ofCoords]

@[simp]
theorem spatialVec_coord_zero (a : Fin 3 → ℝ) :
    toCoords (spatialVec a) 0 = 0 := rfl

theorem timeReflect_add_spatialVec (x : EuclideanSpace4) (a : Fin 3 → ℝ) :
    timeReflect (x + spatialVec a) = timeReflect x + spatialVec a := by
  ext μ; fin_cases μ <;> simp [timeReflect, spatialVec, vec4, ofCoords, toCoords]

/-- Spatial translation of positive-time test data (preserves all time coordinates). -/
def spatialShiftTestData
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (a : Fin 3 → ℝ) (f : PositiveTimeTestData G Curv) : PositiveTimeTestData G Curv where
  deg := f.deg
  ops := f.ops
  X := fun i => f.X i + spatialVec a
  h_pos := fun i => by
    change 0 < toCoords (f.X i) 0 + 0; rw [add_zero]; exact f.h_pos i
  h_order :=
    ⟨fun i => by change 0 < toCoords (f.X i) 0 + 0; rw [add_zero]; exact f.h_order.1 i,
     fun i j hij => by
       change toCoords (f.X i) 0 + 0 < toCoords (f.X j) 0 + 0
       rw [add_zero, add_zero]; exact f.h_order.2 hij⟩

theorem spatialShiftTestData_isLocal
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (a : Fin 3 → ℝ) {f : PositiveTimeTestData G Curv} (hf : isLocalTestData f) :
    isLocalTestData (spatialShiftTestData a f) :=
  hf

theorem spatialShiftTestData_zero
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (f : PositiveTimeTestData G Curv) :
    spatialShiftTestData 0 f = f := by
  cases f; simp [spatialShiftTestData]

theorem spatialShiftTestData_add
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (a b : Fin 3 → ℝ) (f : PositiveTimeTestData G Curv) :
    spatialShiftTestData (a + b) f = spatialShiftTestData a (spatialShiftTestData b f) := by
  cases f; dsimp [spatialShiftTestData]; congr 1; funext i
  rw [spatialVec_add, add_assoc, add_comm (spatialVec a) (spatialVec b)]

theorem spatialShiftTestData_vacuum
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) (a : Fin 3 → ℝ) :
    spatialShiftTestData a (vacuumTestData G Curv) = vacuumTestData G Curv := by
  unfold spatialShiftTestData vacuumTestData; congr 1; funext i; exact Fin.elim0 i

theorem spatialShiftTestData_comm_timeShift
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (a : Fin 3 → ℝ) (t : ℝ) (ht : 0 ≤ t) (f : PositiveTimeTestData G Curv) :
    spatialShiftTestData a (shiftPositiveTimeTestData t ht f) =
      shiftPositiveTimeTestData t ht (spatialShiftTestData a f) := by
  cases f; dsimp [spatialShiftTestData, shiftPositiveTimeTestData]; congr 1
  funext i; ext μ
  fin_cases μ <;> simp [euclideanShift, spatialVec, vec4, ofCoords, toCoords]

/-- Exact invariance of `sesqOS` under spatial translations (from `os.os1_euclidean_invariance`). -/
theorem sesqOS_spatialShift
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (a : Fin 3 → ℝ) (f g : PositiveTimeTestData G Curv) :
    sesqOS os (spatialShiftTestData a f) (spatialShiftTestData a g) = sesqOS os f g := by
  unfold sesqOS osSesquilinearForm spatialShiftTestData
  dsimp only
  have h_inv := os.os1_euclidean_invariance (f.deg + g.deg)
    (safeReflectConcatLabels f.ops g.ops) 1 (spatialVec a)
    (safeReflectConcatMixed f.X g.X) (by simp) Matrix.det_one
    (safeReflectConcatMixed_pairwise_ne f.h_pos g.h_pos
      (strictlyTimeOrderedPos_pairwise_ne f.h_order)
      (strictlyTimeOrderedPos_pairwise_ne g.h_order))
  have h_op :
      (fun k => match safeReflectConcatLabels f.ops g.ops k with
        | .localCurv P => .localCurv (Curv.transform 1 P)
        | .wilsonChar chi => .wilsonChar chi) = safeReflectConcatLabels f.ops g.ops := by
    ext k; cases safeReflectConcatLabels f.ops g.ops k with
    | localCurv P => simp [Curv.transform_id]
    | wilsonChar chi => rfl
  have h_pt : (fun k => euclideanTransform 1 (spatialVec a) (safeReflectConcatMixed f.X g.X k)) =
      safeReflectConcatMixed (fun i => f.X i + spatialVec a) (fun j => g.X j + spatialVec a) := by
    ext k μ
    unfold safeReflectConcatMixed
    split_ifs with hk
    · change toCoords (spatialVec a) μ + ((1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec
        (toCoords (timeReflect (f.X ⟨f.deg - 1 - k.val, by omega⟩)))) μ =
        timeReflect (f.X ⟨f.deg - 1 - k.val, by omega⟩ + spatialVec a) μ
      rw [Matrix.one_mulVec, timeReflect_add_spatialVec]
      change spatialVec a μ + (timeReflect (f.X ⟨f.deg - 1 - k.val, by omega⟩)) μ =
        (timeReflect (f.X ⟨f.deg - 1 - k.val, by omega⟩)) μ + spatialVec a μ
      ring
    · change toCoords (spatialVec a) μ + ((1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec
        (toCoords (g.X ⟨k.val - f.deg, by omega⟩))) μ =
        (g.X ⟨k.val - f.deg, by omega⟩ + spatialVec a) μ
      rw [Matrix.one_mulVec]
      change spatialVec a μ + (g.X ⟨k.val - f.deg, by omega⟩) μ =
        (g.X ⟨k.val - f.deg, by omega⟩) μ + spatialVec a μ
      ring
  exact (congrArg₂ (os.schwinger (f.deg + g.deg)) h_op h_pt).symm.trans h_inv

/-- Lift of spatial translation to `FormalPosTimeState`. -/
noncomputable def formalSpatialShift
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (a : Fin 3 → ℝ) : FormalPosTimeState G Curv →ₗ[ℂ] FormalPosTimeState G Curv :=
  Finsupp.lmapDomain ℂ ℂ (spatialShiftTestData a)

theorem sesqOSLinear_formalSpatialShift
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (a : Fin 3 → ℝ) (φ ψ : FormalPosTimeState G Curv) :
    sesqOSLinear os (formalSpatialShift a φ) (formalSpatialShift a ψ) = sesqOSLinear os φ ψ := by
  refine Finsupp.induction_linear φ (by simp) (fun x y hx hy => by
    rw [map_add, sesqOSLinear_add_left, sesqOSLinear_add_left, hx, hy]) ?_
  intro f cf
  refine Finsupp.induction_linear ψ (by simp) (fun x y hx hy => by
    rw [map_add, sesqOSLinear_add_right, sesqOSLinear_add_right, hx, hy]) ?_
  intro g cg
  simp only [formalSpatialShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    sesqOSLinear_single_single, sesqOS_spatialShift]

theorem sesqOSHerm_formalSpatialShift
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (a : Fin 3 → ℝ) (φ ψ : FormalPosTimeState G Curv) :
    sesqOSHerm os (formalSpatialShift a φ) (formalSpatialShift a ψ) = sesqOSHerm os φ ψ := by
  unfold sesqOSHerm
  rw [sesqOSLinear_formalSpatialShift, sesqOSLinear_formalSpatialShift]

/-- Spatial translation linear isometry on `GNSLinearPreHilbert os`. -/
noncomputable def gnsLinearSpatialTrans
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (a : Fin 3 → ℝ) : GNSLinearPreHilbert os →ₗᵢ[ℂ] GNSLinearPreHilbert os where
  toLinearMap :=
    Submodule.mapQ (osHermNullSubmodule os) (osHermNullSubmodule os) (formalSpatialShift a) (by
      intro φ hφ
      change (sesqOSHerm os (formalSpatialShift a φ) (formalSpatialShift a φ)).re = 0
      rw [sesqOSHerm_formalSpatialShift]; exact hφ)
  norm_map' x := by
    refine Submodule.Quotient.induction_on _ x fun φ => ?_
    change Real.sqrt (sesqOSHerm os (formalSpatialShift a φ) (formalSpatialShift a φ)).re =
      Real.sqrt (sesqOSHerm os φ φ).re
    rw [sesqOSHerm_formalSpatialShift]

/-- Bounded spatial translation operator on `GNSCompletedHilbert os`. -/
noncomputable def gnsSpatialTransCLM
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (a : Fin 3 → ℝ) : GNSCompletedHilbert os →L[ℂ] GNSCompletedHilbert os :=
  ContinuousLinearMap.extend
    ((gnsLinearToCompleted os).toContinuousLinearMap.comp
      (gnsLinearSpatialTrans os a).toContinuousLinearMap)
    (gnsLinearToCompleted os).toContinuousLinearMap

theorem gnsSpatialTransCLM_apply_coe
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (a : Fin 3 → ℝ) (x : GNSLinearPreHilbert os) :
    gnsSpatialTransCLM os a (gnsLinearToCompleted os x) =
      gnsLinearToCompleted os (gnsLinearSpatialTrans os a x) :=
  ContinuousLinearMap.extend_eq _ (gnsLinearToCompleted_denseRange os)
    (gnsLinearToCompleted os).isometry.isUniformInducing x

theorem gnsSpatialTransCLM_unique
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (a : Fin 3 → ℝ) (g : GNSCompletedHilbert os →L[ℂ] GNSCompletedHilbert os)
    (hg : g.comp (gnsLinearToCompleted os).toContinuousLinearMap =
      (gnsLinearToCompleted os).toContinuousLinearMap.comp
        (gnsLinearSpatialTrans os a).toContinuousLinearMap) :
    gnsSpatialTransCLM os a = g :=
  ContinuousLinearMap.extend_unique _ (gnsLinearToCompleted_denseRange os)
    (gnsLinearToCompleted os).isometry.isUniformInducing g hg

theorem gnsSpatialTransCLM_apply_single
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (a : Fin 3 → ℝ) (f : PositiveTimeTestData G Curv) :
    gnsSpatialTransCLM os a (gnsSingleState os f) =
      gnsSingleState os (spatialShiftTestData a f) := by
  unfold gnsSingleState
  rw [gnsSpatialTransCLM_apply_coe]
  congr 1; simp [gnsLinearSpatialTrans, formalSpatialShift]

theorem gnsSpatialTransCLM_norm_map
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (a : Fin 3 → ℝ) (ψ : GNSCompletedHilbert os) :
    ‖gnsSpatialTransCLM os a ψ‖ = ‖ψ‖ := by
  refine (gnsLinearToCompleted_denseRange os).induction_on ψ ?_ ?_
  · exact isClosed_eq (gnsSpatialTransCLM os a).continuous.norm continuous_norm
  · intro x
    rw [gnsSpatialTransCLM_apply_coe, (gnsLinearToCompleted os).norm_map,
      (gnsLinearSpatialTrans os a).norm_map, (gnsLinearToCompleted os).norm_map]

theorem gnsSpatialTransCLM_zero
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    gnsSpatialTransCLM os 0 = ContinuousLinearMap.id ℂ (GNSCompletedHilbert os) := by
  refine gnsSpatialTransCLM_unique os 0 _ ?_
  ext x
  refine Submodule.Quotient.induction_on _ x fun φ => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    LinearIsometry.coe_toContinuousLinearMap, gnsLinearSpatialTrans,
    LinearIsometry.coe_mk, Submodule.mapQ_apply]
  congr 1; congr 1
  have h_id : formalSpatialShift (G := G) (Curv := Curv) 0 = LinearMap.id := by
    apply Finsupp.lhom_ext; intro f c
    simp [formalSpatialShift, spatialShiftTestData_zero]
  simp [h_id]

theorem gnsSpatialTransCLM_add
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (a b : Fin 3 → ℝ) :
    gnsSpatialTransCLM os (a + b) = (gnsSpatialTransCLM os a).comp (gnsSpatialTransCLM os b) := by
  refine gnsSpatialTransCLM_unique os (a + b) _ ?_
  ext x
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [gnsSpatialTransCLM_apply_coe, gnsSpatialTransCLM_apply_coe]
  refine Submodule.Quotient.induction_on _ x fun φ => ?_
  congr 1; simp only [gnsLinearSpatialTrans, LinearIsometry.coe_mk, Submodule.mapQ_apply]
  congr 1
  have h_comp : formalSpatialShift (G := G) (Curv := Curv) (a + b) =
      (formalSpatialShift a).comp (formalSpatialShift b) := by
    apply Finsupp.lhom_ext; intro f c
    simp [formalSpatialShift, spatialShiftTestData_add]
  simp [h_comp]

theorem gnsSpatialTransCLM_maps_local
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (a : Fin 3 → ℝ) {ψ : GNSCompletedHilbert os} (hψ : ψ ∈ gnsLocalSubmodule os) :
    gnsSpatialTransCLM os a ψ ∈ gnsLocalSubmodule os := by
  let U := gnsSpatialTransCLM os a
  have h_pre : ∀ x ∈ gnsLocalPreSubmodule os, U x ∈ gnsLocalSubmodule os := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y ⟨f, hf, rfl⟩
      rw [gnsSpatialTransCLM_apply_single os a f]
      exact gnsSingleState_mem_localSubmodule os (spatialShiftTestData_isLocal a hf)
    · simp
    · intro x₁ x₂ _ _ h1 h2; rw [map_add]; exact (gnsLocalSubmodule os).add_mem h1 h2
    · intro c x₁ _ h1; rw [map_smul]; exact (gnsLocalSubmodule os).smul_mem c h1
  exact closure_minimal (show (gnsLocalPreSubmodule os : Set (GNSCompletedHilbert os)) ⊆
    U ⁻¹' (gnsLocalSubmodule os : Set (GNSCompletedHilbert os)) from h_pre)
    ((gnsLocalSubmodule_isClosed os).preimage U.continuous) hψ

/-- **Unitary spatial translation group `U(a)` on `GNSLocalHilbert os`**. -/
noncomputable def gnsLocalSpatialTrans
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (a : Fin 3 → ℝ) : GNSLocalHilbert os ≃ₗᵢ[ℂ] GNSLocalHilbert os where
  toFun ψ := ⟨gnsSpatialTransCLM os a ψ.1, gnsSpatialTransCLM_maps_local os a ψ.2⟩
  invFun ψ := ⟨gnsSpatialTransCLM os (-a) ψ.1, gnsSpatialTransCLM_maps_local os (-a) ψ.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)
  left_inv ψ := by
    apply Subtype.ext
    change ((gnsSpatialTransCLM os (-a)).comp (gnsSpatialTransCLM os a)) ψ.1 = ψ.1
    rw [← gnsSpatialTransCLM_add, neg_add_cancel, gnsSpatialTransCLM_zero]; rfl
  right_inv ψ := by
    apply Subtype.ext
    change ((gnsSpatialTransCLM os a).comp (gnsSpatialTransCLM os (-a))) ψ.1 = ψ.1
    rw [← gnsSpatialTransCLM_add, add_neg_cancel, gnsSpatialTransCLM_zero]; rfl
  norm_map' ψ := gnsSpatialTransCLM_norm_map os a ψ.1

theorem gnsLocalSpatialTrans_zero
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (ψ : GNSLocalHilbert os) :
    gnsLocalSpatialTrans os 0 ψ = ψ :=
  Subtype.ext (congrArg (fun T => T ψ.1) (gnsSpatialTransCLM_zero os))

theorem gnsLocalSpatialTrans_add
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (a b : Fin 3 → ℝ) (ψ : GNSLocalHilbert os) :
    gnsLocalSpatialTrans os (a + b) ψ = gnsLocalSpatialTrans os a (gnsLocalSpatialTrans os b ψ) :=
  Subtype.ext (congrArg (fun T => T ψ.1) (gnsSpatialTransCLM_add os a b))

theorem gnsLocalSpatialTrans_neg
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (a : Fin 3 → ℝ) (ψ : GNSLocalHilbert os) :
    gnsLocalSpatialTrans os (-a) ψ = (gnsLocalSpatialTrans os a).symm ψ := rfl

theorem gnsLocalSpatialTrans_inner_map_map
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (a : Fin 3 → ℝ) (φ ψ : GNSLocalHilbert os) :
    inner ℂ (gnsLocalSpatialTrans os a φ) (gnsLocalSpatialTrans os a ψ) = inner ℂ φ ψ :=
  (gnsLocalSpatialTrans os a).inner_map_map φ ψ

theorem gnsLocalSpatialTrans_adjoint
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (a : Fin 3 → ℝ) (φ ψ : GNSLocalHilbert os) :
    inner ℂ (gnsLocalSpatialTrans os a φ) ψ = inner ℂ φ (gnsLocalSpatialTrans os (-a) ψ) := by
  have h := gnsLocalSpatialTrans_inner_map_map os (-a) (gnsLocalSpatialTrans os a φ) ψ
  have hcancel : gnsLocalSpatialTrans os (-a) (gnsLocalSpatialTrans os a φ) = φ := by
    rw [← gnsLocalSpatialTrans_add, neg_add_cancel, gnsLocalSpatialTrans_zero]
  rw [hcancel] at h
  exact h.symm

theorem gnsLocalSpatialTrans_vacuum
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (a : Fin 3 → ℝ) :
    gnsLocalSpatialTrans os a (gnsLocalVacuum os) = gnsLocalVacuum os := by
  apply Subtype.ext
  change gnsSpatialTransCLM os a (gnsSingleState os (vacuumTestData G Curv)) =
    gnsSingleState os (vacuumTestData G Curv)
  rw [gnsSpatialTransCLM_apply_single, spatialShiftTestData_vacuum]

theorem gnsLocalSpatialTrans_comm_semigroup
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (a : Fin 3 → ℝ) (t : ℝ) (ht : 0 ≤ t) (ψ : GNSLocalHilbert os) :
    gnsLocalSpatialTrans os a (gnsLocalSemigroup os t ht ψ) =
      gnsLocalSemigroup os t ht (gnsLocalSpatialTrans os a ψ) := by
  apply Subtype.ext
  have h_eq : (gnsSpatialTransCLM os a).comp (gnsCompletedSemigroup os t ht) =
      (gnsCompletedSemigroup os t ht).comp (gnsSpatialTransCLM os a) := by
    have h1 : gnsSpatialTransCLM os a = gnsSpatialTransCLM os a := rfl
    refine ContinuousLinearMap.ext fun y => ?_
    refine (gnsLinearToCompleted_denseRange os).induction_on y ?_ ?_
    · exact isClosed_eq
        ((gnsSpatialTransCLM os a).comp (gnsCompletedSemigroup os t ht)).continuous
        ((gnsCompletedSemigroup os t ht).comp (gnsSpatialTransCLM os a)).continuous
    · intro x
      refine Submodule.Quotient.induction_on _ x fun φ => ?_
      refine Finsupp.induction_linear φ ?_ ?_ ?_
      · simp
      · intro u v hu hv
        simp only [Submodule.Quotient.mk_add, map_add] at hu hv ⊢
        rw [hu, hv]
      · intro f cf
        have h_smul : (Finsupp.single f cf : FormalPosTimeState G Curv) =
            cf • Finsupp.single f 1 := by simp
        rw [h_smul, Submodule.Quotient.mk_smul, map_smul, map_smul, map_smul]
        congr 1
        change gnsSpatialTransCLM os a (gnsCompletedSemigroup os t ht (gnsSingleState os f)) =
          gnsCompletedSemigroup os t ht (gnsSpatialTransCLM os a (gnsSingleState os f))
        rw [gnsCompletedSemigroup_apply_single, gnsSpatialTransCLM_apply_single,
          gnsSpatialTransCLM_apply_single, gnsCompletedSemigroup_apply_single,
          spatialShiftTestData_comm_timeShift]
  exact congrArg (fun T => T ψ.1) h_eq

theorem gnsLocalSpatialTrans_apply_single
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (a : Fin 3 → ℝ) (n : ℕ) (ops : Fin n → Curv.Poly)
    (X : Fin n → EuclideanSpace4) (hX : StrictlyTimeOrderedPos X) :
    gnsLocalSpatialTrans os a (gnsLocalSingleState os n ops X hX) =
      gnsLocalSingleState os n ops (fun i => X i + spatialVec a)
        (spatialShiftTestData a (mkLocalTestData n ops X hX)).h_order := by
  apply Subtype.ext
  exact gnsSpatialTransCLM_apply_single os a (mkLocalTestData n ops X hX)

/-- **Strong continuity of the unitary spatial translation group `U(a)`** on
    `GNSLocalHilbert os` (proved from `os.schwinger_continuousOn` and unitarity). -/
theorem gnsLocalSpatialTrans_continuous
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (ψ : GNSLocalHilbert os) :
    Continuous (fun a : Fin 3 → ℝ => gnsLocalSpatialTrans os a ψ) := by
  -- First prove continuity at 0 on all of `GNSLocalHilbert os`
  have h_single : ∀ (f : PositiveTimeTestData G Curv) (hf : isLocalTestData f),
      Continuous (fun a : Fin 3 → ℝ =>
        gnsLocalSpatialTrans os a ⟨gnsSingleState os f, gnsSingleState_mem_localSubmodule os hf⟩) := by
    intro f hf
    have ⟨P, hP⟩ : ∃ P : Fin f.deg → Curv.Poly, ∀ i, f.ops i = .localCurv (P i) :=
      Classical.axiomOfChoice hf
    have hf_eq : f = mkLocalTestData f.deg P f.X f.h_order := by
      cases f with | mk d ops X hpos hord =>
      dsimp at P hP; unfold mkLocalTestData; congr 1; funext i; exact hP i
    rw [continuous_iff_continuousAt]
    intro a0
    let shift : (Fin 3 → ℝ) → {Z : Fin f.deg → EuclideanSpace4 // StrictlyTimeOrderedPos Z} :=
      fun a => ⟨fun i => f.X i + spatialVec a, (spatialShiftTestData a f).h_order⟩
    have h_shift_cont : Continuous shift := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun i => continuous_const.add ?_
      have : Continuous (fun a : Fin 3 → ℝ => (WithLp.equiv 2 (Fin 4 → ℝ)) (spatialVec a)) := by
        refine continuous_pi fun μ => ?_
        fin_cases μ
        · exact continuous_const
        · exact continuous_apply 0
        · exact continuous_apply 1
        · exact continuous_apply 2
      exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp this
    have h_comp := (gnsSingleState_local_continuousOn os f.deg P (shift a0).1 (shift a0).2).comp
      h_shift_cont.continuousAt.tendsto
    have h_fun : (fun a : Fin 3 → ℝ =>
        gnsLocalSpatialTrans os a ⟨gnsSingleState os f, gnsSingleState_mem_localSubmodule os hf⟩) =
        fun a => gnsLocalSingleState os f.deg P (shift a).1 (shift a).2 := by
      funext a; apply Subtype.ext
      change gnsSpatialTransCLM os a (gnsSingleState os f) =
        gnsSingleState os (mkLocalTestData f.deg P (shift a).1 (shift a).2)
      rw [gnsSpatialTransCLM_apply_single os a f]
      exact congrArg (fun g => gnsSingleState os (spatialShiftTestData a g)) hf_eq
    rw [ContinuousAt, congrFun h_fun a0]
    exact h_comp.congr fun a => (congrFun h_fun a).symm
  have h_pre : ∀ x (hx : x ∈ gnsLocalPreSubmodule os),
      Continuous (fun a : Fin 3 → ℝ => gnsLocalSpatialTrans os a ⟨x, Submodule.le_topologicalClosure _ hx⟩) := by
    intro x hx
    exact Submodule.span_induction
      (p := fun y hy => Continuous fun a : Fin 3 → ℝ =>
        gnsLocalSpatialTrans os a ⟨y, Submodule.le_topologicalClosure _ hy⟩)
      (fun y ⟨f, hf, heq⟩ => by subst heq; exact h_single f hf)
      (by
        change Continuous fun a : Fin 3 → ℝ => gnsLocalSpatialTrans os a 0
        simp_rw [map_zero]; exact continuous_const)
      (fun x₁ x₂ hx₁ hx₂ h1 h2 =>
        (h1.add h2).congr fun a =>
          (map_add (gnsLocalSpatialTrans os a)
            ⟨x₁, Submodule.le_topologicalClosure _ hx₁⟩
            ⟨x₂, Submodule.le_topologicalClosure _ hx₂⟩).symm)
      (fun c x₁ hx₁ h1 =>
        (h1.const_smul c).congr fun a =>
          (map_smul (gnsLocalSpatialTrans os a) c
            ⟨x₁, Submodule.le_topologicalClosure _ hx₁⟩).symm)
      hx
  rw [continuous_iff_continuousAt]
  intro a0
  rw [Metric.continuousAt_iff]
  intro ε hε
  have h_mem_cl : ψ.1 ∈ closure (gnsLocalPreSubmodule os : Set (GNSCompletedHilbert os)) := ψ.2
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp h_mem_cl (ε / 3) (by linarith)
  let y_loc : GNSLocalHilbert os := ⟨y, Submodule.le_topologicalClosure _ hy⟩
  have h_y_cont : ContinuousAt (fun a : Fin 3 → ℝ => gnsLocalSpatialTrans os a y_loc) a0 :=
    (h_pre y hy).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp h_y_cont (ε / 3) (by linarith)
  refine ⟨δ, hδ_pos, fun a ha => ?_⟩
  have h_ny : ‖ψ - y_loc‖ < ε / 3 := by simpa [dist_eq_norm] using hdist
  have h_mid : ‖gnsLocalSpatialTrans os a y_loc - gnsLocalSpatialTrans os a0 y_loc‖ < ε / 3 := by
    simpa [dist_eq_norm] using hδ ha
  rw [dist_eq_norm]
  calc ‖gnsLocalSpatialTrans os a ψ - gnsLocalSpatialTrans os a0 ψ‖
      = ‖(gnsLocalSpatialTrans os a (ψ - y_loc) +
          (gnsLocalSpatialTrans os a y_loc - gnsLocalSpatialTrans os a0 y_loc)) +
          gnsLocalSpatialTrans os a0 (y_loc - ψ)‖ := by
        simp only [map_sub]; abel_nf
    _ ≤ ‖gnsLocalSpatialTrans os a (ψ - y_loc)‖ +
          ‖gnsLocalSpatialTrans os a y_loc - gnsLocalSpatialTrans os a0 y_loc‖ +
          ‖gnsLocalSpatialTrans os a0 (y_loc - ψ)‖ := by
        linarith [norm_add_le
            (gnsLocalSpatialTrans os a (ψ - y_loc) +
              (gnsLocalSpatialTrans os a y_loc - gnsLocalSpatialTrans os a0 y_loc))
            (gnsLocalSpatialTrans os a0 (y_loc - ψ)),
          norm_add_le (gnsLocalSpatialTrans os a (ψ - y_loc))
            (gnsLocalSpatialTrans os a y_loc - gnsLocalSpatialTrans os a0 y_loc)]
    _ = ‖ψ - y_loc‖ + ‖gnsLocalSpatialTrans os a y_loc - gnsLocalSpatialTrans os a0 y_loc‖ +
          ‖ψ - y_loc‖ := by
        rw [(gnsLocalSpatialTrans os a).norm_map, (gnsLocalSpatialTrans os a0).norm_map, norm_sub_rev]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-! ============================================================================
    SECTION 4: COMMUTING SYMMETRIC MOMENTUM GENERATORS `P₁, P₂, P₃` & JOINT CORE
    ============================================================================ -/

/-- Standard unit vector along spatial axis `k : Fin 3`. -/
def spatialBasis (k : Fin 3) : Fin 3 → ℝ := Pi.single k 1

/-- 1-parameter spatial translation curve `s ↦ U(s e_k) ψ`. -/
noncomputable def gnsMomentumCurve
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (k : Fin 3) (ψ : GNSLocalHilbert os) (s : ℝ) : GNSLocalHilbert os :=
  gnsLocalSpatialTrans os (s • spatialBasis k) ψ

theorem gnsMomentumCurve_continuous
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (k : Fin 3) (ψ : GNSLocalHilbert os) :
    Continuous (gnsMomentumCurve os k ψ) :=
  (gnsLocalSpatialTrans_continuous os ψ).comp (continuous_id.smul continuous_const)

/-- Exact derivative domain `Dom(P_k)` of the `k`-th spatial momentum generator,
    matching the PR #7636 sign convention `d/ds|_{s=0} U(s e_k) ψ = i P_k ψ`. -/
def gnsMomentumDom
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (k : Fin 3) : Submodule ℂ (GNSLocalHilbert os) where
  carrier := {ψ | ∃ Pψ : GNSLocalHilbert os,
    HasDerivAt (gnsMomentumCurve os k ψ) (Complex.I • Pψ) 0}
  zero_mem' := by
    refine ⟨0, ?_⟩
    have h_eq : gnsMomentumCurve os k 0 = fun _ => 0 := by ext s; simp [gnsMomentumCurve]
    rw [h_eq, smul_zero]; exact hasDerivAt_const 0 0
  add_mem' := by
    rintro φ ψ ⟨Pφ, hφ⟩ ⟨Pψ, hψ⟩
    refine ⟨Pφ + Pψ, ?_⟩
    have h_eq : gnsMomentumCurve os k (φ + ψ) =
        fun s => gnsMomentumCurve os k φ s + gnsMomentumCurve os k ψ s := by
      ext s; simp [gnsMomentumCurve, map_add]
    rw [h_eq, smul_add]; exact hφ.add hψ
  smul_mem' := by
    rintro c ψ ⟨Pψ, hψ⟩
    refine ⟨c • Pψ, ?_⟩
    have h_eq : gnsMomentumCurve os k (c • ψ) =
        fun s => c • gnsMomentumCurve os k ψ s := by
      ext s; simp [gnsMomentumCurve, map_smul]
    rw [h_eq, smul_comm]; exact hψ.const_smul c

theorem gnsMomentum_deriv_unique
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    {k : Fin 3} {ψ P₁ P₂ : GNSLocalHilbert os}
    (h₁ : HasDerivAt (gnsMomentumCurve os k ψ) (Complex.I • P₁) 0)
    (h₂ : HasDerivAt (gnsMomentumCurve os k ψ) (Complex.I • P₂) 0) :
    P₁ = P₂ := by
  have heq := h₁.unique h₂
  have h := congrArg (fun v => (-Complex.I) • v) heq
  simpa [smul_smul, Complex.I_mul_I] using h

/-- The `k`-th spatial momentum generator `P_k : Dom(P_k) →ₗ[ℂ] GNSLocalHilbert os`. -/
noncomputable def gnsMomentum
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3) :
    gnsMomentumDom os k →ₗ[ℂ] GNSLocalHilbert os where
  toFun ψ := Classical.choose ψ.2
  map_add' φ ψ := by
    have h_sum : HasDerivAt (gnsMomentumCurve os k (φ.1 + ψ.1))
        (Complex.I • (Classical.choose φ.2 + Classical.choose ψ.2)) 0 := by
      have h_eq : gnsMomentumCurve os k (φ.1 + ψ.1) =
          fun s => gnsMomentumCurve os k φ.1 s + gnsMomentumCurve os k ψ.1 s := by
        ext s; simp [gnsMomentumCurve, map_add]
      rw [h_eq, smul_add]; exact (Classical.choose_spec φ.2).add (Classical.choose_spec ψ.2)
    exact gnsMomentum_deriv_unique os (Classical.choose_spec (φ + ψ).2) h_sum
  map_smul' c ψ := by
    have h_sm : HasDerivAt (gnsMomentumCurve os k (c • ψ.1))
        (Complex.I • (c • Classical.choose ψ.2)) 0 := by
      have h_eq : gnsMomentumCurve os k (c • ψ.1) =
          fun s => c • gnsMomentumCurve os k ψ.1 s := by
        ext s; simp [gnsMomentumCurve, map_smul]
      rw [h_eq, smul_comm]; exact (Classical.choose_spec ψ.2).const_smul c
    exact gnsMomentum_deriv_unique os (Classical.choose_spec (c • ψ).2) h_sm

theorem gnsMomentum_hasDerivAt
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3) (ψ : gnsMomentumDom os k) :
    HasDerivAt (gnsMomentumCurve os k ψ.1) (Complex.I • gnsMomentum os k ψ) 0 :=
  Classical.choose_spec ψ.2

theorem gnsMomentum_eq_of_hasDerivAt
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3) (ψ : gnsMomentumDom os k)
    {v : GNSLocalHilbert os}
    (hv : HasDerivAt (gnsMomentumCurve os k ψ.1) (Complex.I • v) 0) :
    gnsMomentum os k ψ = v :=
  gnsMomentum_deriv_unique os (gnsMomentum_hasDerivAt os k ψ) hv

theorem gnsLocalVacuum_mem_momentumDom
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3) :
    gnsLocalVacuum os ∈ gnsMomentumDom os k := by
  refine ⟨0, ?_⟩
  have h_eq : gnsMomentumCurve os k (gnsLocalVacuum os) = fun _ => gnsLocalVacuum os := by
    ext s; exact congrArg Subtype.val (gnsLocalSpatialTrans_vacuum os _)
  rw [h_eq, smul_zero]; exact hasDerivAt_const 0 _

theorem gnsMomentum_vacuum
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3) :
    gnsMomentum os k ⟨gnsLocalVacuum os, gnsLocalVacuum_mem_momentumDom os k⟩ = 0 := by
  refine gnsMomentum_eq_of_hasDerivAt os k _ ?_
  have h_eq : gnsMomentumCurve os k (gnsLocalVacuum os) = fun _ => gnsLocalVacuum os := by
    ext s; exact congrArg Subtype.val (gnsLocalSpatialTrans_vacuum os _)
  rw [h_eq, smul_zero]; exact hasDerivAt_const 0 _

/-- **Symmetry of `gnsMomentum os k` on `Dom(P_k)`**: `⟪P_k φ, ψ⟫ = ⟪φ, P_k ψ⟫`. -/
theorem gnsMomentum_symmetric
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3)
    (φ ψ : gnsMomentumDom os k) :
    inner ℂ (gnsMomentum os k φ) ψ.1 = inner ℂ φ.1 (gnsMomentum os k ψ) := by
  have hφ := gnsMomentum_hasDerivAt os k φ
  have hψ := gnsMomentum_hasDerivAt os k ψ
  let Lψ : GNSLocalHilbert os →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ ψ.1).restrictScalars ℝ)
  let Lφ : GNSLocalHilbert os →L[ℝ] ℂ := (innerSL ℂ φ.1).restrictScalars ℝ
  have h_lhs : HasDerivAt (fun s : ℝ => Lψ (gnsMomentumCurve os k φ.1 s))
      (Lψ (Complex.I • gnsMomentum os k φ)) 0 :=
    Lψ.hasFDerivAt.comp_hasDerivAt 0 hφ
  have h_rhs : HasDerivAt (fun s : ℝ => Lφ (gnsMomentumCurve os k ψ.1 s))
      (Lφ (Complex.I • gnsMomentum os k ψ)) 0 :=
    Lφ.hasFDerivAt.comp_hasDerivAt 0 hψ
  have h_neg : HasDerivAt (fun s : ℝ => Lψ (gnsMomentumCurve os k φ.1 (-s)))
      (-Lψ (Complex.I • gnsMomentum os k φ)) 0 := by
    have h_l0 : HasDerivAt (fun s : ℝ => Lψ (gnsMomentumCurve os k φ.1 s))
        (Lψ (Complex.I • gnsMomentum os k φ)) (-(0 : ℝ)) := by simpa using h_lhs
    have h := h_l0.scomp 0 (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using h
  have h_eq_fun : (fun s : ℝ => Lφ (gnsMomentumCurve os k ψ.1 s)) =
      fun s : ℝ => Lψ (gnsMomentumCurve os k φ.1 (-s)) := by
    funext s
    change inner ℂ φ.1.1 (gnsLocalSpatialTrans os (s • spatialBasis k) ψ.1).1 =
      starRingEnd ℂ (inner ℂ ψ.1.1 (gnsLocalSpatialTrans os ((-s) • spatialBasis k) φ.1).1)
    rw [inner_conj_symm]
    change inner ℂ φ.1 (gnsLocalSpatialTrans os (s • spatialBasis k) ψ.1) =
      inner ℂ (gnsLocalSpatialTrans os ((-s) • spatialBasis k) φ.1) ψ.1
    rw [neg_smul, gnsLocalSpatialTrans_adjoint, neg_neg]
  rw [h_eq_fun] at h_rhs
  have heq := h_rhs.unique h_neg
  change inner ℂ φ.1.1 (Complex.I • gnsMomentum os k ψ).1 =
    -(starRingEnd ℂ (inner ℂ ψ.1.1 (Complex.I • gnsMomentum os k φ).1)) at heq
  change inner ℂ φ.1.1 (Complex.I • (gnsMomentum os k ψ).1) =
    -(starRingEnd ℂ (inner ℂ ψ.1.1 (Complex.I • (gnsMomentum os k φ).1))) at heq
  rw [inner_smul_right, inner_smul_right, map_mul, Complex.conj_I, inner_conj_symm] at heq
  have heq' : Complex.I * inner ℂ φ.1.1 (gnsMomentum os k ψ).1 =
      Complex.I * inner ℂ (gnsMomentum os k φ).1 ψ.1.1 := by
    simpa [neg_mul] using heq
  exact (mul_left_cancel₀ Complex.I_ne_zero heq').symm

theorem gnsMomentum_comm_spatialTrans
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3) (a : Fin 3 → ℝ)
    (ψ : gnsMomentumDom os k) :
    ∃ h_mem : gnsLocalSpatialTrans os a ψ.1 ∈ gnsMomentumDom os k,
      gnsMomentum os k ⟨gnsLocalSpatialTrans os a ψ.1, h_mem⟩ =
        gnsLocalSpatialTrans os a (gnsMomentum os k ψ) := by
  let U : GNSLocalHilbert os →L[ℝ] GNSLocalHilbert os :=
    (gnsLocalSpatialTrans os a).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have h_eq : gnsMomentumCurve os k (gnsLocalSpatialTrans os a ψ.1) =
      fun s => U (gnsMomentumCurve os k ψ.1 s) := by
    funext s
    change gnsLocalSpatialTrans os (s • spatialBasis k) (gnsLocalSpatialTrans os a ψ.1) =
      gnsLocalSpatialTrans os a (gnsLocalSpatialTrans os (s • spatialBasis k) ψ.1)
    rw [← gnsLocalSpatialTrans_add, ← gnsLocalSpatialTrans_add, add_comm]
  have hd : HasDerivAt (gnsMomentumCurve os k (gnsLocalSpatialTrans os a ψ.1))
      (Complex.I • gnsLocalSpatialTrans os a (gnsMomentum os k ψ)) 0 := by
    rw [h_eq]
    have h := U.hasFDerivAt.comp_hasDerivAt 0 (gnsMomentum_hasDerivAt os k ψ)
    exact h.congr_deriv (map_smul (gnsLocalSpatialTrans os a) Complex.I (gnsMomentum os k ψ))
  exact ⟨⟨_, hd⟩, gnsMomentum_eq_of_hasDerivAt os k _ hd⟩

theorem gnsMomentum_comm_semigroup
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3) (t : ℝ) (ht : 0 ≤ t)
    (ψ : gnsMomentumDom os k) :
    ∃ h_mem : gnsLocalSemigroup os t ht ψ.1 ∈ gnsMomentumDom os k,
      gnsMomentum os k ⟨gnsLocalSemigroup os t ht ψ.1, h_mem⟩ =
        gnsLocalSemigroup os t ht (gnsMomentum os k ψ) := by
  let T : GNSLocalHilbert os →L[ℝ] GNSLocalHilbert os := (gnsLocalSemigroup os t ht).restrictScalars ℝ
  have h_eq : gnsMomentumCurve os k (gnsLocalSemigroup os t ht ψ.1) =
      fun s => T (gnsMomentumCurve os k ψ.1 s) := by
    funext s
    exact gnsLocalSpatialTrans_comm_semigroup os (s • spatialBasis k) t ht ψ.1
  have hd : HasDerivAt (gnsMomentumCurve os k (gnsLocalSemigroup os t ht ψ.1))
      (Complex.I • gnsLocalSemigroup os t ht (gnsMomentum os k ψ)) 0 := by
    rw [h_eq]
    have h := T.hasFDerivAt.comp_hasDerivAt 0 (gnsMomentum_hasDerivAt os k ψ)
    exact h.congr_deriv (map_smul (gnsLocalSemigroup os t ht) Complex.I (gnsMomentum os k ψ))
  exact ⟨⟨_, hd⟩, gnsMomentum_eq_of_hasDerivAt os k _ hd⟩

theorem gnsLocalHamiltonian_comm_spatialTrans
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (a : Fin 3 → ℝ)
    (ψ : gnsLocalHamiltonianDom os) :
    ∃ h_mem : gnsLocalSpatialTrans os a ψ.1 ∈ gnsLocalHamiltonianDom os,
      gnsLocalHamiltonian os ⟨gnsLocalSpatialTrans os a ψ.1, h_mem⟩ =
        gnsLocalSpatialTrans os a (gnsLocalHamiltonian os ψ) := by
  let U : GNSLocalHilbert os →L[ℝ] GNSLocalHilbert os :=
    (gnsLocalSpatialTrans os a).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have h_eq : gnsLocalSemigroupCurve os (gnsLocalSpatialTrans os a ψ.1) =
      fun t => U (gnsLocalSemigroupCurve os ψ.1 t) := by
    funext t; unfold gnsLocalSemigroupCurve; split_ifs with ht
    · exact (gnsLocalSpatialTrans_comm_semigroup os a t ht ψ.1).symm
    · rfl
  have hd : HasDerivWithinAt (gnsLocalSemigroupCurve os (gnsLocalSpatialTrans os a ψ.1))
      (-(gnsLocalSpatialTrans os a (gnsLocalHamiltonian os ψ))) (Set.Ici 0) 0 := by
    rw [h_eq]
    have h := U.hasFDerivAt.comp_hasDerivWithinAt 0 (gnsLocalHamiltonian_hasDerivWithinAt os ψ)
    exact h.congr_deriv (map_neg (gnsLocalSpatialTrans os a) (gnsLocalHamiltonian os ψ))
  exact ⟨⟨_, hd⟩, gnsLocalHamiltonian_eq_of_hasDerivWithinAt os _ hd⟩

/-! ### Factorized `C_c^∞` Joint Invariant Core for `(H, P₁, P₂, P₃)` -/

/-- A compactly supported smooth real test function on `ℝ` (`C_c^∞(ℝ)`). -/
structure SmoothCompactTest where
  f : ℝ → ℝ
  contDiff : ContDiff ℝ (⊤ : ℕ∞) f
  compactSupport : HasCompactSupport f

private theorem contDiff_top_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ f x 1) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  exact h

/-- Derivative of a `SmoothCompactTest` is again a `SmoothCompactTest`. -/
noncomputable def SmoothCompactTest.derivTest (g : SmoothCompactTest) : SmoothCompactTest where
  f := deriv g.f
  contDiff := contDiff_top_deriv g.contDiff
  compactSupport := g.compactSupport.deriv

/-- A compactly supported smooth real test function supported in `(0, ∞)` (`C_c^∞((0, ∞))`). -/
structure SmoothPosTest extends SmoothCompactTest where
  support_pos : tsupport f ⊆ Set.Ioi 0

noncomputable def SmoothPosTest.derivTest (g : SmoothPosTest) : SmoothPosTest where
  toSmoothCompactTest := g.toSmoothCompactTest.derivTest
  support_pos := by
    change tsupport (deriv g.f) ⊆ Set.Ioi 0
    exact (tsupport_deriv_subset (f := g.f)).trans g.support_pos

/-- 1D spatial smearing `∫ a : ℝ, g(a) • U(a e_k) ψ`. -/
noncomputable def smearAxis
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3)
    (g : SmoothCompactTest) (ψ : GNSLocalHilbert os) : GNSLocalHilbert os :=
  ∫ a : ℝ, g.f a • gnsMomentumCurve os k ψ a

/-- 1D Euclidean time smearing `∫ t : ℝ, g(t) • T(t) ψ` (for `g ∈ C_c^∞((0, ∞))`). -/
noncomputable def smearTime
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (g : SmoothPosTest) (ψ : GNSLocalHilbert os) : GNSLocalHilbert os :=
  ∫ t : ℝ, g.f t • gnsLocalSemigroupCurve os ψ t

private theorem smearAxis_integrable
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3)
    (g : SmoothCompactTest) (ψ : GNSLocalHilbert os) :
    Integrable (fun a : ℝ => g.f a • gnsMomentumCurve os k ψ a) volume :=
  ((g.contDiff.continuous).smul (gnsMomentumCurve_continuous os k ψ)).integrable_of_hasCompactSupport
    (g.compactSupport.smul_right)

private theorem smearTime_integrable
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (g : SmoothPosTest) (ψ : GNSLocalHilbert os) :
    Integrable (fun t : ℝ => g.f t • gnsLocalSemigroupCurve os ψ t) volume := by
  have h_cont : Continuous (fun t : ℝ => g.f t • gnsLocalSemigroupCurve os ψ t) := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : 0 < t
    · have h_loc : ContinuousAt (gnsLocalSemigroupCurve os ψ) t :=
        (gnsLocalSemigroup_continuousOn os ψ).continuousAt (Ici_mem_nhds ht)
      exact g.contDiff.continuous.continuousAt.smul h_loc
    · have h_not : t ∉ tsupport g.f := fun hm => ht (g.support_pos hm)
      have h_ev : (fun u => g.f u • gnsLocalSemigroupCurve os ψ u) =ᶠ[nhds t] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport g.f).isOpen_compl.mem_nhds h_not] with u hu
        simp [image_eq_zero_of_notMem_tsupport hu]
      exact (continuousAt_const (y := (0 : GNSLocalHilbert os))).congr h_ev.symm
  exact h_cont.integrable_of_hasCompactSupport (g.compactSupport.smul_right)

private theorem smearAxis_comm_spatialTrans
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3)
    (g : SmoothCompactTest) (a : Fin 3 → ℝ) (ψ : GNSLocalHilbert os) :
    gnsLocalSpatialTrans os a (smearAxis os k g ψ) =
      smearAxis os k g (gnsLocalSpatialTrans os a ψ) := by
  let U : GNSLocalHilbert os →L[ℝ] GNSLocalHilbert os :=
    ((gnsLocalSpatialTrans os a).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
  unfold smearAxis
  change U (∫ s : ℝ, g.f s • gnsMomentumCurve os k ψ s) = _
  rw [← U.integral_comp_comm (smearAxis_integrable os k g ψ)]
  congr 1; funext s
  rw [map_smul]
  congr 1
  change gnsLocalSpatialTrans os a (gnsLocalSpatialTrans os (s • spatialBasis k) ψ) =
    gnsLocalSpatialTrans os (s • spatialBasis k) (gnsLocalSpatialTrans os a ψ)
  rw [← gnsLocalSpatialTrans_add, ← gnsLocalSpatialTrans_add, add_comm]

private theorem smearAxis_comm_semigroup
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3)
    (g : SmoothCompactTest) (t : ℝ) (ht : 0 ≤ t) (ψ : GNSLocalHilbert os) :
    gnsLocalSemigroup os t ht (smearAxis os k g ψ) =
      smearAxis os k g (gnsLocalSemigroup os t ht ψ) := by
  let T : GNSLocalHilbert os →L[ℝ] GNSLocalHilbert os :=
    (gnsLocalSemigroup os t ht).restrictScalars ℝ
  unfold smearAxis
  change T (∫ s : ℝ, g.f s • gnsMomentumCurve os k ψ s) = _
  rw [← T.integral_comp_comm (smearAxis_integrable os k g ψ)]
  congr 1; funext s
  rw [map_smul]
  congr 1
  exact (gnsLocalSpatialTrans_comm_semigroup os (s • spatialBasis k) t ht ψ).symm

private theorem smearTime_comm_spatialTrans
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (g : SmoothPosTest) (a : Fin 3 → ℝ) (ψ : GNSLocalHilbert os) :
    gnsLocalSpatialTrans os a (smearTime os g ψ) =
      smearTime os g (gnsLocalSpatialTrans os a ψ) := by
  let U : GNSLocalHilbert os →L[ℝ] GNSLocalHilbert os :=
    ((gnsLocalSpatialTrans os a).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
  unfold smearTime
  change U (∫ t : ℝ, g.f t • gnsLocalSemigroupCurve os ψ t) = _
  rw [← U.integral_comp_comm (smearTime_integrable os g ψ)]
  congr 1; funext t
  rw [map_smul]
  congr 1
  unfold gnsLocalSemigroupCurve; split_ifs with ht
  · exact gnsLocalSpatialTrans_comm_semigroup os a t ht ψ
  · rfl

private theorem smearTime_comm_semigroup
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (g : SmoothPosTest) (s : ℝ) (hs : 0 ≤ s) (ψ : GNSLocalHilbert os) :
    gnsLocalSemigroup os s hs (smearTime os g ψ) =
      smearTime os g (gnsLocalSemigroup os s hs ψ) := by
  let T : GNSLocalHilbert os →L[ℝ] GNSLocalHilbert os :=
    (gnsLocalSemigroup os s hs).restrictScalars ℝ
  unfold smearTime
  change T (∫ t : ℝ, g.f t • gnsLocalSemigroupCurve os ψ t) = _
  rw [← T.integral_comp_comm (smearTime_integrable os g ψ)]
  congr 1; funext t
  rw [map_smul]
  congr 1
  unfold gnsLocalSemigroupCurve; split_ifs with ht
  · have h1 := ContinuousLinearMap.ext_iff.mp (gnsLocalSemigroup_add os s t hs ht) ψ
    have h2 := ContinuousLinearMap.ext_iff.mp (gnsLocalSemigroup_add os t s ht hs) ψ
    have heq := ContinuousLinearMap.ext_iff.mp
      (gnsLocalSemigroup_eq_of_eq os (add_comm s t) (add_nonneg hs ht) (add_nonneg ht hs)) ψ
    exact h1.symm.trans (heq.trans h2)
  · rfl

private theorem hasDerivAt_shifted_compact_test
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : SmoothCompactTest) (v : ℝ → E) (hv_cont : Continuous v)
    (hv_bd : ∀ a : ℝ, ‖v a‖ ≤ M) (hM : 0 ≤ M) :
    HasDerivAt (fun s : ℝ => ∫ a : ℝ, g.f (a - s) • v a)
      (-(∫ a : ℝ, deriv g.f a • v a)) 0 := by
  have h_diff_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖deriv g.f x‖ ≤ C := by
    have h_cs : HasCompactSupport (deriv g.f) := g.compactSupport.deriv
    have h_cont : Continuous (deriv g.f) := g.contDiff.continuous_deriv (by simp)
    obtain ⟨C, hC⟩ := h_cs.exists_bound_of_continuous h_cont
    exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩
  obtain ⟨C, hC_nn, hC_bd⟩ := h_diff_bd
  -- Second derivative bound for Taylor remainder on `g.f`
  have h_d2_bd : ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ x : ℝ, ‖deriv (deriv g.f) x‖ ≤ C2 := by
    have h_cs : HasCompactSupport (deriv (deriv g.f)) := g.compactSupport.deriv.deriv
    have h_cont : Continuous (deriv (deriv g.f)) :=
      (contDiff_top_deriv g.contDiff).continuous_deriv (by simp)
    obtain ⟨C2, hC2⟩ := h_cs.exists_bound_of_continuous h_cont
    exact ⟨max C2 0, le_max_right _ _, fun x => (hC2 x).trans (le_max_left _ _)⟩
  obtain ⟨C2, hC2_nn, hC2_bd⟩ := h_d2_bd
  have h_lip_deriv : ∀ x y : ℝ, |deriv g.f x - deriv g.f y| ≤ C2 * |x - y| := by
    intro x y
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := deriv g.f)
      (fun z _ => (contDiff_top_deriv g.contDiff).differentiable (by simp) z)
      (fun z _ => hC2_bd z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs] using h
  have h_taylor : ∀ (a s : ℝ), |g.f (a - s) - g.f a + s * deriv g.f a| ≤ C2 * s ^ 2 := by
    intro a s
    let h : ℝ → ℝ := fun t => g.f (a - t) + t * deriv g.f a
    have h_hd : ∀ t : ℝ, HasDerivAt h (deriv g.f a - deriv g.f (a - t)) t := by
      intro t
      have h1 : HasDerivAt (fun u => g.f (a - u)) (-deriv g.f (a - t)) t := by
        have hg := (g.contDiff.differentiable (by simp) (a - t)).hasDerivAt
        have hs := (hasDerivAt_id t).const_sub a
        have hcomp : HasDerivAt (g.f ∘ fun u => a - u) (deriv g.f (a - t) * -1) t :=
          HasDerivAt.comp t hg hs
        simpa [Function.comp_def] using hcomp
      have h2 : HasDerivAt (fun u => u * deriv g.f a) (deriv g.f a) t := by
        simpa using (hasDerivAt_id t).mul_const (deriv g.f a)
      have hadd : HasDerivAt (fun u => g.f (a - u) + u * deriv g.f a)
          (-deriv g.f (a - t) + deriv g.f a) t := h1.add h2
      have heq : -deriv g.f (a - t) + deriv g.f a = deriv g.f a - deriv g.f (a - t) := by ring
      rwa [heq] at hadd
    have h_bd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := h)
      (f' := fun t => deriv g.f a - deriv g.f (a - t))
      (fun t _ => (h_hd t).hasDerivWithinAt)
      (s := Set.uIcc 0 s)
      (C := C2 * |s|)
      (fun t ht => by
        rw [Real.norm_eq_abs]
        calc |deriv g.f a - deriv g.f (a - t)|
            ≤ C2 * |a - (a - t)| := h_lip_deriv a (a - t)
          _ = C2 * |t| := by ring_nf
          _ ≤ C2 * |s| := by
            refine mul_le_mul_of_nonneg_left ?_ hC2_nn
            rw [Set.mem_uIcc] at ht
            rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2)]; exact h2
            · rw [abs_of_nonpos h2, abs_of_nonpos (le_trans h1 h2)]; linarith)
      (convex_uIcc 0 s) (Set.left_mem_uIcc) (Set.right_mem_uIcc)
    have h_lhs : h s - h 0 = g.f (a - s) - g.f a + s * deriv g.f a := by
      dsimp [h]; ring_nf
    rw [h_lhs, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h_bd
    calc |g.f (a - s) - g.f a + s * deriv g.f a|
        ≤ C2 * |s| * |s| := h_bd
      _ = C2 * s ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  -- Support of `g.f` sits inside `[-R, R]`
  obtain ⟨R, hR⟩ := g.compactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R0 : ℝ := max R 0 + 1
  have hR0_pos : 0 < R0 := by dsimp [R0]; linarith [le_max_right R 0]
  have h_supp_in : ∀ x : ℝ, R0 - 1 < |x| → g.f x = 0 ∧ deriv g.f x = 0 := by
    intro x hx
    have h_not : x ∉ tsupport g.f := by
      intro hm
      have hb := hR hm
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hb
      have : R ≤ R0 - 1 := by dsimp [R0]; linarith [le_max_left R 0]
      linarith
    exact ⟨image_eq_zero_of_notMem_tsupport h_not,
           image_eq_zero_of_notMem_tsupport (fun hm => h_not (tsupport_deriv_subset hm))⟩
  have h_int_shift : ∀ s : ℝ, Integrable (fun a : ℝ => g.f (a - s) • v a) volume := fun s =>
    ((g.contDiff.continuous.comp (continuous_id.sub continuous_const)).smul hv_cont).integrable_of_hasCompactSupport
      ((g.compactSupport.comp_homeomorph (Homeomorph.subRight s)).smul_right)
  have h_int_deriv : Integrable (fun a : ℝ => deriv g.f a • v a) volume :=
    ((g.contDiff.continuous_deriv (by simp)).smul hv_cont).integrable_of_hasCompactSupport
      g.compactSupport.deriv.smul_right
  rw [hasDerivAt_iff_tendsto_slope]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K : ℝ := (2 * (R0 + 1)) * (C2 * M) + 1
  have hK_pos : 0 < K := by positivity
  let δ : ℝ := min 1 (ε / K)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hK_pos)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ_pos), self_mem_nhdsWithin] with s hs hs_ne
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  have hs1 : |s| < 1 := lt_of_lt_of_le hs (min_le_left _ _)
  have hsε : |s| < ε / K := lt_of_lt_of_le hs (min_le_right _ _)
  have hs_ne0 : s ≠ 0 := by simpa using hs_ne
  rw [dist_eq_norm, slope_def_module, sub_zero]
  simp only [sub_zero]
  have h_eq : s⁻¹ • ((∫ a : ℝ, g.f (a - s) • v a) - ∫ a : ℝ, g.f a • v a) -
      -(∫ a : ℝ, deriv g.f a • v a) =
      ∫ a : ℝ, (s⁻¹ * (g.f (a - s) - g.f a + s * deriv g.f a)) • v a := by
    have h1 := (integral_sub (h_int_shift s) (by simpa using h_int_shift 0)).symm
    have h2 : ∫ a : ℝ, (g.f (a - s) • v a - g.f a • v a) =
        ∫ a : ℝ, (g.f (a - s) - g.f a) • v a := by
      congr 1; funext a; rw [sub_smul]
    rw [h1, h2, ← integral_smul]
    have h3 : -(-(∫ a : ℝ, deriv g.f a • v a)) = ∫ a : ℝ, deriv g.f a • v a := neg_neg _
    rw [sub_eq_add_neg, h3]
    have h_i1 : Integrable (fun a : ℝ => s⁻¹ • ((g.f (a - s) - g.f a) • v a)) volume :=
      ((h_int_shift s).sub (by simpa using h_int_shift 0)).smul s⁻¹ |>.congr
        (Eventually.of_forall fun a => by simp [sub_smul])
    rw [← integral_add h_i1 h_int_deriv]
    congr 1; funext a
    rw [smul_smul, ← add_smul]
    congr 1
    field_simp [hs_ne0]
  rw [h_eq]
  have h_bd_int : ∀ a : ℝ,
      ‖(s⁻¹ * (g.f (a - s) - g.f a + s * deriv g.f a)) • v a‖ ≤
        (Set.Icc (-(R0 + 1)) (R0 + 1)).indicator (fun _ => |s| * (C2 * M)) a := by
    intro a
    by_cases ha : a ∈ Set.Icc (-(R0 + 1)) (R0 + 1)
    · rw [Set.indicator_of_mem ha, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv]
      have ht := h_taylor a s
      have h_mul : |s|⁻¹ * |g.f (a - s) - g.f a + s * deriv g.f a| ≤ |s| * C2 := by
        calc |s|⁻¹ * |g.f (a - s) - g.f a + s * deriv g.f a|
            ≤ |s|⁻¹ * (C2 * s ^ 2) := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (abs_nonneg s))
          _ = |s| * C2 := by
            rw [← sq_abs s]; field_simp [abs_ne_zero.mpr hs_ne0]
      calc |s|⁻¹ * |g.f (a - s) - g.f a + s * deriv g.f a| * ‖v a‖
          ≤ (|s| * C2) * M := mul_le_mul h_mul (hv_bd a) (norm_nonneg _) (by positivity)
        _ = |s| * (C2 * M) := by ring
    · rw [Set.indicator_of_notMem ha]
      have ha_abs : R0 + 1 < |a| := by
        rw [Set.mem_Icc] at ha; push Not at ha
        by_cases h0 : 0 ≤ a
        · rw [abs_of_nonneg h0]; exact ha (by linarith)
        · rw [abs_of_neg (lt_of_not_ge h0)]
          by_contra hle; push Not at hle; linarith [ha (by linarith)]
      have h1 := h_supp_in a (by linarith)
      have h2 := h_supp_in (a - s) (by
        have := abs_sub_abs_le_abs_sub a s
        have := abs_lt.mp hs1
        have htri : |a| - |s| ≤ |a - s| := by
          have := norm_sub_norm_le a s
          simpa [Real.norm_eq_abs] using this
        linarith)
      simp [h1.1, h1.2, h2.1]
  have h_rhs_int : Integrable
      ((Set.Icc (-(R0 + 1)) (R0 + 1)).indicator fun _ => |s| * (C2 * M)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))
  calc ‖∫ a : ℝ, (s⁻¹ * (g.f (a - s) - g.f a + s * deriv g.f a)) • v a‖
      ≤ ∫ a : ℝ, (Set.Icc (-(R0 + 1)) (R0 + 1)).indicator (fun _ => |s| * (C2 * M)) a :=
        norm_integral_le_of_norm_le h_rhs_int (Eventually.of_forall h_bd_int)
    _ = (2 * (R0 + 1)) * (|s| * (C2 * M)) := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const,
          Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
        ring
    _ = |s| * ((2 * (R0 + 1)) * (C2 * M)) := by ring
    _ ≤ |s| * K := mul_le_mul_of_nonneg_left (by dsimp [K]; linarith) (abs_nonneg s)
    _ < (ε / K) * K := mul_lt_mul_of_pos_right hsε hK_pos
    _ = ε := div_mul_cancel₀ ε hK_pos.ne'

/-- `smearAxis os k g ψ ∈ Dom(P_k)` with `i P_k (smearAxis os k g ψ) = -smearAxis os k g' ψ`. -/
theorem smearAxis_mem_momentumDom
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3)
    (g : SmoothCompactTest) (ψ : GNSLocalHilbert os) :
    ∃ h_mem : smearAxis os k g ψ ∈ gnsMomentumDom os k,
      gnsMomentum os k ⟨smearAxis os k g ψ, h_mem⟩ =
        Complex.I • smearAxis os k g.derivTest ψ := by
  have h_shift : ∀ s : ℝ, gnsMomentumCurve os k (smearAxis os k g ψ) s =
      ∫ a : ℝ, g.f (a - s) • gnsMomentumCurve os k ψ a := by
    intro s
    let U : GNSLocalHilbert os →L[ℝ] GNSLocalHilbert os :=
      ((gnsLocalSpatialTrans os (s • spatialBasis k)).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
    change U (∫ a : ℝ, g.f a • gnsMomentumCurve os k ψ a) = _
    rw [← U.integral_comp_comm (smearAxis_integrable os k g ψ)]
    have h_eq : (fun a : ℝ => U (g.f a • gnsMomentumCurve os k ψ a)) =
        fun a => g.f a • gnsMomentumCurve os k ψ (a + s) := by
      funext a
      rw [map_smul]
      congr 1
      change gnsLocalSpatialTrans os (s • spatialBasis k)
          (gnsLocalSpatialTrans os (a • spatialBasis k) ψ) =
        gnsLocalSpatialTrans os ((a + s) • spatialBasis k) ψ
      rw [← gnsLocalSpatialTrans_add, add_smul, add_comm]
    rw [h_eq]
    simpa [sub_eq_add_neg] using
      integral_add_right_eq_self (μ := volume)
        (fun a : ℝ => g.f (a - s) • gnsMomentumCurve os k ψ a) s
  have hd := hasDerivAt_shifted_compact_test g (gnsMomentumCurve os k ψ)
    (gnsMomentumCurve_continuous os k ψ)
    (fun a => by simp [gnsMomentumCurve, (gnsLocalSpatialTrans os _).norm_map])
    (norm_nonneg ψ)
  have hd' : HasDerivAt (gnsMomentumCurve os k (smearAxis os k g ψ))
      (Complex.I • (Complex.I • smearAxis os k g.derivTest ψ)) 0 := by
    rw [show gnsMomentumCurve os k (smearAxis os k g ψ) =
      fun s => ∫ a : ℝ, g.f (a - s) • gnsMomentumCurve os k ψ a from funext h_shift]
    have h_eq : Complex.I • (Complex.I • smearAxis os k g.derivTest ψ) =
        -(∫ a : ℝ, deriv g.f a • gnsMomentumCurve os k ψ a) := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]; rfl
    rw [h_eq]; exact hd
  exact ⟨⟨_, hd'⟩, gnsMomentum_eq_of_hasDerivAt os k _ hd'⟩

/-- `smearTime os g ψ ∈ Dom(H_loc)` with `H_loc (smearTime os g ψ) = smearTime os g' ψ`. -/
theorem smearTime_mem_hamiltonianDom
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (g : SmoothPosTest) (ψ : GNSLocalHilbert os) :
    ∃ h_mem : smearTime os g ψ ∈ gnsLocalHamiltonianDom os,
      gnsLocalHamiltonian os ⟨smearTime os g ψ, h_mem⟩ = smearTime os g.derivTest ψ := by
  let v : ℝ → GNSLocalHilbert os := fun t => if 0 ≤ t then gnsLocalSemigroupCurve os ψ t else ψ
  have hv_cont : Continuous v := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : 0 < t
    · exact ((gnsLocalSemigroup_continuousOn os ψ).continuousAt (Ici_mem_nhds ht)).congr
        (by
          filter_upwards [Ioi_mem_nhds ht] with u hu
          have h0 : 0 ≤ u := le_of_lt (show 0 < u from hu)
          change gnsLocalSemigroupCurve os ψ u = if 0 ≤ u then gnsLocalSemigroupCurve os ψ u else ψ
          rw [ite_eq_left h0])
    · by_cases ht0 : t = 0
      · subst ht0
        rw [ContinuousAt]
        refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
        have h_right : ContinuousWithinAt (gnsLocalSemigroupCurve os ψ) (Set.Ici 0) 0 :=
          gnsLocalSemigroup_continuousOn os ψ 0 (Set.mem_Ici.mpr le_rfl)
        have h_left : Tendsto (fun u => ‖v u - v 0‖) (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
          have : (fun u => ‖v u - v 0‖) =ᶠ[nhdsWithin 0 (Set.Iio 0)] fun _ => 0 := by
            filter_upwards [self_mem_nhdsWithin] with u hu
            have hu' : ¬(0 ≤ u) := not_le_of_gt hu
            have hv0 : v 0 = ψ := by
              simp [v, gnsLocalSemigroupCurve, gnsLocalSemigroup_zero]
            simp [v, hu', hv0]
          exact tendsto_const_nhds.congr' this.symm
        have h_r : Tendsto (fun u => ‖v u - v 0‖) (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
          have h := tendsto_iff_norm_sub_tendsto_zero.mp h_right.tendsto
          refine h.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with u hu
          have hv0 : v 0 = gnsLocalSemigroupCurve os ψ 0 := by simp [v]
          have hvu : v u = gnsLocalSemigroupCurve os ψ u := ite_eq_left hu
          rw [hvu, hv0]
        have h_univ : nhds (0 : ℝ) = nhdsWithin 0 (Set.Iio 0) ⊔ nhdsWithin 0 (Set.Ici 0) := by
          rw [← nhdsWithin_union, Set.Iio_union_Ici, nhdsWithin_univ]
        change Tendsto (fun u => ‖v u - v 0‖) (nhds 0) (nhds 0)
        nth_rw 1 [h_univ]
        exact tendsto_sup.mpr ⟨h_left, h_r⟩
      · have hlt : t < 0 := lt_of_le_of_ne (not_lt.mp ht) ht0
        exact (continuousAt_const (y := ψ)).congr
          (by
            filter_upwards [Iio_mem_nhds hlt] with u hu
            have hu' : ¬(0 ≤ u) := not_le_of_gt (hu : u < 0)
            simp [v, hu'])
  have hv_bd : ∀ t : ℝ, ‖v t‖ ≤ ‖ψ‖ := by
    intro t; dsimp [v]; split_ifs with ht
    · simp only [gnsLocalSemigroupCurve, dite_eq_left ht]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_right (gnsLocalSemigroup_norm_le_one os t ht)
          (norm_nonneg ψ)).trans_eq (one_mul _))
    · exact le_rfl
  obtain ⟨R, hR⟩ := g.compactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have h_pos_min : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, t < ε → t ∉ tsupport g.f := by
    by_cases hne : (tsupport g.f).Nonempty
    · obtain ⟨t0, ht0_mem, ht0_min⟩ := g.compactSupport.isCompact.exists_isMinOn hne continuous_id.continuousOn
      have ht0_pos : 0 < t0 := g.support_pos ht0_mem
      exact ⟨t0, ht0_pos, fun t ht hm => not_lt_of_ge (ht0_min hm) ht⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun t _ hm => by simp [hne] at hm⟩
  obtain ⟨ε, hε_pos, hε_supp⟩ := h_pos_min
  have h_eq_v : ∀ s : ℝ, 0 ≤ s → s < ε →
      gnsLocalSemigroupCurve os (smearTime os g ψ) s = ∫ t : ℝ, g.f (t - s) • v t := by
    intro s hs hsε
    simp only [gnsLocalSemigroupCurve, dite_eq_left hs]
    let T : GNSLocalHilbert os →L[ℝ] GNSLocalHilbert os :=
      (gnsLocalSemigroup os s hs).restrictScalars ℝ
    unfold smearTime
    change T (∫ t : ℝ, g.f t • gnsLocalSemigroupCurve os ψ t) = _
    rw [← T.integral_comp_comm (smearTime_integrable os g ψ)]
    have h1 : (fun t : ℝ => T (g.f t • gnsLocalSemigroupCurve os ψ t)) =
        fun t => g.f t • v (t + s) := by
      funext t
      by_cases ht : t ∈ tsupport g.f
      · have ht_pos : 0 < t := g.support_pos ht
        have hts_nn : 0 ≤ t + s := by linarith
        rw [map_smul]
        congr 1
        simp only [v, gnsLocalSemigroupCurve, dite_eq_left ht_pos.le, ite_eq_left hts_nn,
          dite_eq_left hts_nn]
        have h_add := ContinuousLinearMap.ext_iff.mp (gnsLocalSemigroup_add os s t hs ht_pos.le) ψ
        have h_eq_st := ContinuousLinearMap.ext_iff.mp
          (gnsLocalSemigroup_eq_of_eq os (add_comm s t) (add_nonneg hs ht_pos.le) hts_nn) ψ
        exact h_add.symm.trans h_eq_st
      · simp [image_eq_zero_of_notMem_tsupport ht]
    rw [h1]
    simpa [sub_eq_add_neg] using
      integral_add_right_eq_self (μ := volume) (fun t : ℝ => g.f (t - s) • v t) s
  have hd_v := hasDerivAt_shifted_compact_test g.toSmoothCompactTest v hv_cont hv_bd (norm_nonneg ψ)
  have h_deriv_eq : -(∫ t : ℝ, deriv g.f t • v t) = -smearTime os g.derivTest ψ := by
    congr 1; unfold smearTime SmoothPosTest.derivTest SmoothCompactTest.derivTest
    congr 1; funext t
    by_cases ht : t ∈ tsupport (deriv g.f)
    · have ht_pos : 0 < t := g.support_pos (tsupport_deriv_subset ht)
      simp [v, ht_pos.le]
    · simp [image_eq_zero_of_notMem_tsupport ht]
  rw [h_deriv_eq] at hd_v
  have hd_w : HasDerivWithinAt (gnsLocalSemigroupCurve os (smearTime os g ψ))
      (-smearTime os g.derivTest ψ) (Set.Ici 0) 0 := by
    refine hd_v.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hε_pos), self_mem_nhdsWithin] with s hsε hs
      exact h_eq_v s hs hsε
    · exact h_eq_v 0 le_rfl hε_pos
  exact ⟨⟨_, hd_w⟩, gnsLocalHamiltonian_eq_of_hasDerivWithinAt os _ hd_w⟩

/-- Factorized 4D `C_c^∞` smearing `smearTime g0 (smearAxis 0 g1 (smearAxis 1 g2 (smearAxis 2 g3 ψ)))`. -/
noncomputable def smear4D
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (g0 : SmoothPosTest) (g1 g2 g3 : SmoothCompactTest)
    (ψ : GNSLocalHilbert os) : GNSLocalHilbert os :=
  smearTime os g0 (smearAxis os 0 g1 (smearAxis os 1 g2 (smearAxis os 2 g3 ψ)))

theorem smearAxis_comm_axis
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (j k : Fin 3)
    (g : SmoothCompactTest) (h : SmoothCompactTest) (ψ : GNSLocalHilbert os) :
    smearAxis os j g (smearAxis os k h ψ) = smearAxis os k h (smearAxis os j g ψ) := by
  have h_prod : Integrable
      (fun p : ℝ × ℝ => (g.f p.1 * h.f p.2) •
        gnsLocalSpatialTrans os (p.1 • spatialBasis j + p.2 • spatialBasis k) ψ)
      (volume.prod volume) := by
    have hc : Continuous (fun p : ℝ × ℝ => (g.f p.1 * h.f p.2) •
        gnsLocalSpatialTrans os (p.1 • spatialBasis j + p.2 • spatialBasis k) ψ) :=
      ((g.contDiff.continuous.comp continuous_fst).mul
        (h.contDiff.continuous.comp continuous_snd)).smul
        ((gnsLocalSpatialTrans_continuous os ψ).comp
          ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)))
    have hcs : HasCompactSupport (fun p : ℝ × ℝ => (g.f p.1 * h.f p.2) •
        gnsLocalSpatialTrans os (p.1 • spatialBasis j + p.2 • spatialBasis k) ψ) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (g.compactSupport.isCompact.prod h.compactSupport.isCompact) ?_
      intro p hp
      rw [Function.mem_support] at hp
      have hm : g.f p.1 * h.f p.2 ≠ 0 := fun h0 => hp (by simp [h0])
      exact ⟨subset_tsupport g.f (left_ne_zero_of_mul hm),
             subset_tsupport h.f (right_ne_zero_of_mul hm)⟩
    exact hc.integrable_of_hasCompactSupport hcs
  have h_lhs : smearAxis os j g (smearAxis os k h ψ) =
      ∫ a : ℝ, ∫ b : ℝ, (g.f a * h.f b) •
        gnsLocalSpatialTrans os (a • spatialBasis j + b • spatialBasis k) ψ := by
    unfold smearAxis
    congr 1; funext a
    change g.f a • gnsLocalSpatialTrans os (a • spatialBasis j) (smearAxis os k h ψ) = _
    rw [smearAxis_comm_spatialTrans os k h (a • spatialBasis j) ψ]
    let U : GNSLocalHilbert os →L[ℝ] GNSLocalHilbert os :=
      ((gnsLocalSpatialTrans os (a • spatialBasis j)).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
    have hU := U.integral_comp_comm (smearAxis_integrable os k h ψ)
    have h_step : g.f a • smearAxis os k h (gnsLocalSpatialTrans os (a • spatialBasis j) ψ) =
        g.f a • U (smearAxis os k h ψ) := by
      rw [← smearAxis_comm_spatialTrans os k h (a • spatialBasis j) ψ]; rfl
    rw [h_step]
    unfold smearAxis
    rw [← hU, ← integral_smul]
    congr 1; funext b
    change g.f a • U (h.f b • gnsLocalSpatialTrans os (b • spatialBasis k) ψ) = _
    rw [map_smul]
    change g.f a • h.f b • gnsLocalSpatialTrans os (a • spatialBasis j)
      (gnsLocalSpatialTrans os (b • spatialBasis k) ψ) = _
    rw [← gnsLocalSpatialTrans_add, smul_smul]
  have h_rhs : smearAxis os k h (smearAxis os j g ψ) =
      ∫ b : ℝ, ∫ a : ℝ, (g.f a * h.f b) •
        gnsLocalSpatialTrans os (a • spatialBasis j + b • spatialBasis k) ψ := by
    unfold smearAxis
    congr 1; funext b
    change h.f b • gnsLocalSpatialTrans os (b • spatialBasis k) (smearAxis os j g ψ) = _
    let U : GNSLocalHilbert os →L[ℝ] GNSLocalHilbert os :=
      ((gnsLocalSpatialTrans os (b • spatialBasis k)).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
    have hU := U.integral_comp_comm (smearAxis_integrable os j g ψ)
    change h.f b • U (∫ a : ℝ, g.f a • gnsMomentumCurve os j ψ a) = _
    rw [← hU, ← integral_smul]
    congr 1; funext a
    change h.f b • U (g.f a • gnsLocalSpatialTrans os (a • spatialBasis j) ψ) = _
    rw [map_smul]
    change h.f b • g.f a • gnsLocalSpatialTrans os (b • spatialBasis k)
      (gnsLocalSpatialTrans os (a • spatialBasis j) ψ) = _
    rw [← gnsLocalSpatialTrans_add, smul_smul, mul_comm (h.f b),
        add_comm (b • spatialBasis k)]
  rw [h_lhs, h_rhs]
  exact integral_integral_swap h_prod

private theorem smearTime_comm_axis
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3)
    (g0 : SmoothPosTest) (gk : SmoothCompactTest) (ψ : GNSLocalHilbert os) :
    smearTime os g0 (smearAxis os k gk ψ) = smearAxis os k gk (smearTime os g0 ψ) := by
  have h_prod : Integrable
      (fun p : ℝ × ℝ => (g0.f p.1 * gk.f p.2) •
        gnsLocalSpatialTrans os (p.2 • spatialBasis k) (gnsLocalSemigroupCurve os ψ p.1))
      (volume.prod volume) := by
    have hc : Continuous (fun p : ℝ × ℝ => (g0.f p.1 * gk.f p.2) •
        gnsLocalSpatialTrans os (p.2 • spatialBasis k) (gnsLocalSemigroupCurve os ψ p.1)) := by
      rw [continuous_iff_continuousAt]
      intro p
      by_cases ht : 0 < p.1
      · have h_t : ContinuousAt (fun q : ℝ × ℝ => gnsLocalSemigroupCurve os ψ q.1) p :=
          ((gnsLocalSemigroup_continuousOn os ψ).continuousAt (Ici_mem_nhds ht)).comp continuous_fst.continuousAt
        have h_u : ContinuousAt (fun q : ℝ × ℝ =>
            gnsLocalSpatialTrans os (q.2 • spatialBasis k) (gnsLocalSemigroupCurve os ψ q.1)) p := by
          rw [Metric.continuousAt_iff]
          intro ε hε
          let v0 := gnsLocalSemigroupCurve os ψ p.1
          have h_uc : ContinuousAt (fun q : ℝ × ℝ => gnsLocalSpatialTrans os (q.2 • spatialBasis k) v0) p :=
            (gnsMomentumCurve_continuous os k v0).continuousAt.comp continuous_snd.continuousAt
          obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.continuousAt_iff.mp h_uc (ε / 2) (half_pos hε)
          obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.continuousAt_iff.mp h_t (ε / 2) (half_pos hε)
          refine ⟨min δ1 δ2, lt_min hδ1_pos hδ2_pos, fun q hq => ?_⟩
          rw [dist_eq_norm]
          have h1 : ‖gnsLocalSpatialTrans os (q.2 • spatialBasis k) (gnsLocalSemigroupCurve os ψ q.1 - v0)‖ < ε / 2 := by
            rw [(gnsLocalSpatialTrans os _).norm_map]
            simpa [dist_eq_norm, v0] using hδ2 (lt_of_lt_of_le hq (min_le_right _ _))
          have h2 : ‖gnsLocalSpatialTrans os (q.2 • spatialBasis k) v0 -
              gnsLocalSpatialTrans os (p.2 • spatialBasis k) v0‖ < ε / 2 := by
            simpa [dist_eq_norm] using hδ1 (lt_of_lt_of_le hq (min_le_left _ _))
          calc ‖gnsLocalSpatialTrans os (q.2 • spatialBasis k) (gnsLocalSemigroupCurve os ψ q.1) -
                  gnsLocalSpatialTrans os (p.2 • spatialBasis k) v0‖
              = ‖gnsLocalSpatialTrans os (q.2 • spatialBasis k) (gnsLocalSemigroupCurve os ψ q.1 - v0) +
                  (gnsLocalSpatialTrans os (q.2 • spatialBasis k) v0 -
                    gnsLocalSpatialTrans os (p.2 • spatialBasis k) v0)‖ := by
                rw [map_sub]; abel_nf
            _ ≤ ‖gnsLocalSpatialTrans os (q.2 • spatialBasis k) (gnsLocalSemigroupCurve os ψ q.1 - v0)‖ +
                  ‖gnsLocalSpatialTrans os (q.2 • spatialBasis k) v0 -
                    gnsLocalSpatialTrans os (p.2 • spatialBasis k) v0‖ := norm_add_le _ _
            _ < ε / 2 + ε / 2 := add_lt_add h1 h2
            _ = ε := add_halves ε
        exact ((g0.contDiff.continuous.comp continuous_fst).mul
          (gk.contDiff.continuous.comp continuous_snd)).continuousAt.smul h_u
      · have h_not : p.1 ∉ tsupport g0.f := fun hm => ht (g0.support_pos hm)
        have h_ev : (fun q : ℝ × ℝ => (g0.f q.1 * gk.f q.2) •
            gnsLocalSpatialTrans os (q.2 • spatialBasis k) (gnsLocalSemigroupCurve os ψ q.1))
            =ᶠ[nhds p] fun _ => 0 := by
          filter_upwards [((isClosed_tsupport g0.f).isOpen_compl.preimage continuous_fst).mem_nhds h_not] with q hq
          simp [image_eq_zero_of_notMem_tsupport hq]
        exact (continuousAt_const (y := (0 : GNSLocalHilbert os))).congr h_ev.symm
    have hcs : HasCompactSupport (fun p : ℝ × ℝ => (g0.f p.1 * gk.f p.2) •
        gnsLocalSpatialTrans os (p.2 • spatialBasis k) (gnsLocalSemigroupCurve os ψ p.1)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (g0.compactSupport.isCompact.prod gk.compactSupport.isCompact) ?_
      intro p hp
      rw [Function.mem_support] at hp
      have hm : g0.f p.1 * gk.f p.2 ≠ 0 := fun h0 => hp (by simp [h0])
      exact ⟨subset_tsupport g0.f (left_ne_zero_of_mul hm),
             subset_tsupport gk.f (right_ne_zero_of_mul hm)⟩
    exact hc.integrable_of_hasCompactSupport hcs
  have h_lhs : smearTime os g0 (smearAxis os k gk ψ) =
      ∫ t : ℝ, ∫ a : ℝ, (g0.f t * gk.f a) •
        gnsLocalSpatialTrans os (a • spatialBasis k) (gnsLocalSemigroupCurve os ψ t) := by
    unfold smearTime
    congr 1; funext t
    by_cases ht : t ∈ tsupport g0.f
    · have ht_pos : 0 < t := g0.support_pos ht
      simp only [gnsLocalSemigroupCurve, dite_eq_left ht_pos.le]
      rw [smearAxis_comm_semigroup os k gk t ht_pos.le ψ]
      unfold smearAxis
      rw [← integral_smul]; congr 1; funext a
      rw [smul_smul]; rfl
    · simp [image_eq_zero_of_notMem_tsupport ht]
  have h_rhs : smearAxis os k gk (smearTime os g0 ψ) =
      ∫ a : ℝ, ∫ t : ℝ, (g0.f t * gk.f a) •
        gnsLocalSpatialTrans os (a • spatialBasis k) (gnsLocalSemigroupCurve os ψ t) := by
    unfold smearAxis
    congr 1; funext a
    change gk.f a • gnsLocalSpatialTrans os (a • spatialBasis k) (smearTime os g0 ψ) = _
    rw [smearTime_comm_spatialTrans]
    unfold smearTime
    rw [← integral_smul]; congr 1; funext t
    have h_comm : gnsLocalSemigroupCurve os (gnsLocalSpatialTrans os (a • spatialBasis k) ψ) t =
        gnsLocalSpatialTrans os (a • spatialBasis k) (gnsLocalSemigroupCurve os ψ t) := by
      unfold gnsLocalSemigroupCurve; split_ifs with ht
      · exact (gnsLocalSpatialTrans_comm_semigroup os _ t ht ψ).symm
      · rfl
    rw [h_comm, smul_smul, mul_comm]
  rw [h_lhs, h_rhs]
  exact integral_integral_swap h_prod

/-- The dense joint invariant `C_c^∞` core domain `gnsJointCoreDom os ⊆ GNSLocalHilbert os`,
    invariant under `T(t)`, `U(a)`, `H_loc`, and all `P_k` (`k : Fin 3`). -/
noncomputable def gnsJointCoreDom
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    Submodule ℂ (GNSLocalHilbert os) :=
  Submodule.span ℂ {φ : GNSLocalHilbert os |
    ∃ (g0 : SmoothPosTest) (g1 g2 g3 : SmoothCompactTest) (ψ : GNSLocalHilbert os),
      φ = smear4D os g0 g1 g2 g3 ψ}

theorem smear4D_mem_core
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (g0 : SmoothPosTest) (g1 g2 g3 : SmoothCompactTest) (ψ : GNSLocalHilbert os) :
    smear4D os g0 g1 g2 g3 ψ ∈ gnsJointCoreDom os :=
  Submodule.subset_span ⟨g0, g1, g2, g3, ψ, rfl⟩

theorem smear4D_mem_H_and_eq
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (g0 : SmoothPosTest) (g1 g2 g3 : SmoothCompactTest) (ψ : GNSLocalHilbert os) :
    ∃ h_mem : smear4D os g0 g1 g2 g3 ψ ∈ gnsLocalHamiltonianDom os,
      gnsLocalHamiltonian os ⟨smear4D os g0 g1 g2 g3 ψ, h_mem⟩ =
        smear4D os g0.derivTest g1 g2 g3 ψ :=
  smearTime_mem_hamiltonianDom os g0 _

theorem smear4D_mem_P_and_eq
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3)
    (g0 : SmoothPosTest) (g1 g2 g3 : SmoothCompactTest) (ψ : GNSLocalHilbert os) :
    ∃ h_mem : smear4D os g0 g1 g2 g3 ψ ∈ gnsMomentumDom os k,
      gnsMomentum os k ⟨smear4D os g0 g1 g2 g3 ψ, h_mem⟩ =
        match k with
        | 0 => Complex.I • smear4D os g0 g1.derivTest g2 g3 ψ
        | 1 => Complex.I • smear4D os g0 g1 g2.derivTest g3 ψ
        | 2 => Complex.I • smear4D os g0 g1 g2 g3.derivTest ψ := by
  fin_cases k
  · have h_eq : smear4D os g0 g1 g2 g3 ψ =
        smearAxis os 0 g1 (smearTime os g0 (smearAxis os 1 g2 (smearAxis os 2 g3 ψ))) := by
      unfold smear4D; exact smearTime_comm_axis os 0 g0 g1 _
    obtain ⟨h_mem, h_P⟩ := smearAxis_mem_momentumDom os 0 g1
      (smearTime os g0 (smearAxis os 1 g2 (smearAxis os 2 g3 ψ)))
    rw [← h_eq] at h_mem
    refine ⟨h_mem, ?_⟩
    have h_eq' : (⟨smear4D os g0 g1 g2 g3 ψ, h_mem⟩ : gnsMomentumDom os 0) =
        ⟨smearAxis os 0 g1 (smearTime os g0 (smearAxis os 1 g2 (smearAxis os 2 g3 ψ))), by rwa [← h_eq]⟩ :=
      Subtype.ext h_eq
    change gnsMomentum os 0 ⟨smear4D os g0 g1 g2 g3 ψ, h_mem⟩ =
      Complex.I • smear4D os g0 g1.derivTest g2 g3 ψ
    rw [h_eq', h_P]
    refine congrArg (Complex.I • ·) ?_
    unfold smear4D; exact (smearTime_comm_axis os 0 g0 g1.derivTest _).symm
  · have h_eq : smear4D os g0 g1 g2 g3 ψ =
        smearAxis os 1 g2 (smearTime os g0 (smearAxis os 0 g1 (smearAxis os 2 g3 ψ))) := by
      unfold smear4D
      rw [smearAxis_comm_axis os 0 1 g1 g2, smearTime_comm_axis os 1 g0 g2]
    obtain ⟨h_mem, h_P⟩ := smearAxis_mem_momentumDom os 1 g2
      (smearTime os g0 (smearAxis os 0 g1 (smearAxis os 2 g3 ψ)))
    rw [← h_eq] at h_mem
    refine ⟨h_mem, ?_⟩
    have h_eq' : (⟨smear4D os g0 g1 g2 g3 ψ, h_mem⟩ : gnsMomentumDom os 1) =
        ⟨smearAxis os 1 g2 (smearTime os g0 (smearAxis os 0 g1 (smearAxis os 2 g3 ψ))), by rwa [← h_eq]⟩ :=
      Subtype.ext h_eq
    change gnsMomentum os 1 ⟨smear4D os g0 g1 g2 g3 ψ, h_mem⟩ =
      Complex.I • smear4D os g0 g1 g2.derivTest g3 ψ
    rw [h_eq', h_P]
    refine congrArg (Complex.I • ·) ?_
    unfold smear4D
    rw [smearAxis_comm_axis os 0 1 g1 g2.derivTest, smearTime_comm_axis os 1 g0 g2.derivTest]
  · have h_eq : smear4D os g0 g1 g2 g3 ψ =
        smearAxis os 2 g3 (smearTime os g0 (smearAxis os 0 g1 (smearAxis os 1 g2 ψ))) := by
      unfold smear4D
      rw [smearAxis_comm_axis os 1 2 g2 g3, smearAxis_comm_axis os 0 2 g1 g3,
        smearTime_comm_axis os 2 g0 g3]
    obtain ⟨h_mem, h_P⟩ := smearAxis_mem_momentumDom os 2 g3
      (smearTime os g0 (smearAxis os 0 g1 (smearAxis os 1 g2 ψ)))
    rw [← h_eq] at h_mem
    refine ⟨h_mem, ?_⟩
    have h_eq' : (⟨smear4D os g0 g1 g2 g3 ψ, h_mem⟩ : gnsMomentumDom os 2) =
        ⟨smearAxis os 2 g3 (smearTime os g0 (smearAxis os 0 g1 (smearAxis os 1 g2 ψ))), by rwa [← h_eq]⟩ :=
      Subtype.ext h_eq
    change gnsMomentum os 2 ⟨smear4D os g0 g1 g2 g3 ψ, h_mem⟩ =
      Complex.I • smear4D os g0 g1 g2 g3.derivTest ψ
    rw [h_eq', h_P]
    refine congrArg (Complex.I • ·) ?_
    unfold smear4D
    rw [smearAxis_comm_axis os 1 2 g2 g3.derivTest, smearAxis_comm_axis os 0 2 g1 g3.derivTest,
      smearTime_comm_axis os 2 g0 g3.derivTest]

theorem gnsJointCoreDom_le_hamiltonianDom
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    gnsJointCoreDom os ≤ gnsLocalHamiltonianDom os := by
  intro φ hφ
  refine Submodule.span_induction ?_ (gnsLocalHamiltonianDom os).zero_mem
    (fun _ _ _ _ => (gnsLocalHamiltonianDom os).add_mem)
    (fun c _ _ => (gnsLocalHamiltonianDom os).smul_mem c) hφ
  rintro _ ⟨g0, g1, g2, g3, ψ, rfl⟩
  exact (smear4D_mem_H_and_eq os g0 g1 g2 g3 ψ).1

theorem gnsJointCoreDom_le_momentumDom
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3) :
    gnsJointCoreDom os ≤ gnsMomentumDom os k := by
  intro φ hφ
  refine Submodule.span_induction ?_ (gnsMomentumDom os k).zero_mem
    (fun _ _ _ _ => (gnsMomentumDom os k).add_mem)
    (fun c _ _ => (gnsMomentumDom os k).smul_mem c) hφ
  rintro _ ⟨g0, g1, g2, g3, ψ, rfl⟩
  exact (smear4D_mem_P_and_eq os k g0 g1 g2 g3 ψ).1

theorem gnsJointCoreDom_H_mem
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (φ : gnsJointCoreDom os) :
    gnsLocalHamiltonian os ⟨φ.1, gnsJointCoreDom_le_hamiltonianDom os φ.2⟩ ∈ gnsJointCoreDom os := by
  refine Submodule.span_induction
    (p := fun y hy => gnsLocalHamiltonian os ⟨y, gnsJointCoreDom_le_hamiltonianDom os hy⟩ ∈ gnsJointCoreDom os)
    ?_ ?_ ?_ ?_ φ.2
  · rintro _ ⟨g0, g1, g2, g3, ψ, rfl⟩
    rw [(smear4D_mem_H_and_eq os g0 g1 g2 g3 ψ).2]
    exact smear4D_mem_core os g0.derivTest g1 g2 g3 ψ
  · change gnsLocalHamiltonian os 0 ∈ _; rw [map_zero]; exact (gnsJointCoreDom os).zero_mem
  · intro x y hx hy ihx ihy
    have h := map_add (gnsLocalHamiltonian os)
      ⟨x, gnsJointCoreDom_le_hamiltonianDom os hx⟩ ⟨y, gnsJointCoreDom_le_hamiltonianDom os hy⟩
    rw [show (⟨x + y, _⟩ : gnsLocalHamiltonianDom os) =
        ⟨x, gnsJointCoreDom_le_hamiltonianDom os hx⟩ + ⟨y, gnsJointCoreDom_le_hamiltonianDom os hy⟩ from rfl,
      h]
    exact (gnsJointCoreDom os).add_mem ihx ihy
  · intro c x hx ihx
    have h := map_smul (gnsLocalHamiltonian os) c ⟨x, gnsJointCoreDom_le_hamiltonianDom os hx⟩
    rw [show (⟨c • x, _⟩ : gnsLocalHamiltonianDom os) =
        c • ⟨x, gnsJointCoreDom_le_hamiltonianDom os hx⟩ from rfl, h]
    exact (gnsJointCoreDom os).smul_mem c ihx

theorem gnsJointCoreDom_P_mem
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3) (φ : gnsJointCoreDom os) :
    gnsMomentum os k ⟨φ.1, gnsJointCoreDom_le_momentumDom os k φ.2⟩ ∈ gnsJointCoreDom os := by
  refine Submodule.span_induction
    (p := fun y hy => gnsMomentum os k ⟨y, gnsJointCoreDom_le_momentumDom os k hy⟩ ∈ gnsJointCoreDom os)
    ?_ ?_ ?_ ?_ φ.2
  · rintro _ ⟨g0, g1, g2, g3, ψ, rfl⟩
    rw [(smear4D_mem_P_and_eq os k g0 g1 g2 g3 ψ).2]
    fin_cases k
    · exact (gnsJointCoreDom os).smul_mem _ (smear4D_mem_core os g0 g1.derivTest g2 g3 ψ)
    · exact (gnsJointCoreDom os).smul_mem _ (smear4D_mem_core os g0 g1 g2.derivTest g3 ψ)
    · exact (gnsJointCoreDom os).smul_mem _ (smear4D_mem_core os g0 g1 g2 g3.derivTest ψ)
  · change gnsMomentum os k 0 ∈ _; rw [map_zero]; exact (gnsJointCoreDom os).zero_mem
  · intro x y hx hy ihx ihy
    have h := map_add (gnsMomentum os k)
      ⟨x, gnsJointCoreDom_le_momentumDom os k hx⟩ ⟨y, gnsJointCoreDom_le_momentumDom os k hy⟩
    rw [show (⟨x + y, _⟩ : gnsMomentumDom os k) =
        ⟨x, gnsJointCoreDom_le_momentumDom os k hx⟩ + ⟨y, gnsJointCoreDom_le_momentumDom os k hy⟩ from rfl, h]
    exact (gnsJointCoreDom os).add_mem ihx ihy
  · intro c x hx ihx
    have h := map_smul (gnsMomentum os k) c ⟨x, gnsJointCoreDom_le_momentumDom os k hx⟩
    rw [show (⟨c • x, _⟩ : gnsMomentumDom os k) =
        c • ⟨x, gnsJointCoreDom_le_momentumDom os k hx⟩ from rfl, h]
    exact (gnsJointCoreDom os).smul_mem c ihx

/-- **Strong commutativity of spatial momentum generators on the joint core**:
    `P_j (P_k φ) = P_k (P_j φ)`. -/
theorem gnsMomentum_comm_on_core
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (j k : Fin 3) (φ : gnsJointCoreDom os) :
    gnsMomentum os j ⟨gnsMomentum os k ⟨φ.1, gnsJointCoreDom_le_momentumDom os k φ.2⟩,
      gnsJointCoreDom_le_momentumDom os j (gnsJointCoreDom_P_mem os k φ)⟩ =
    gnsMomentum os k ⟨gnsMomentum os j ⟨φ.1, gnsJointCoreDom_le_momentumDom os j φ.2⟩,
      gnsJointCoreDom_le_momentumDom os k (gnsJointCoreDom_P_mem os j φ)⟩ := by
  have h_gen : ∀ (g0 : SmoothPosTest) (g1 g2 g3 : SmoothCompactTest) (ψ : GNSLocalHilbert os),
      gnsMomentum os j ⟨gnsMomentum os k ⟨smear4D os g0 g1 g2 g3 ψ, (smear4D_mem_P_and_eq os k g0 g1 g2 g3 ψ).1⟩,
        gnsJointCoreDom_le_momentumDom os j (gnsJointCoreDom_P_mem os k ⟨smear4D os g0 g1 g2 g3 ψ, smear4D_mem_core os g0 g1 g2 g3 ψ⟩)⟩ =
      gnsMomentum os k ⟨gnsMomentum os j ⟨smear4D os g0 g1 g2 g3 ψ, (smear4D_mem_P_and_eq os j g0 g1 g2 g3 ψ).1⟩,
        gnsJointCoreDom_le_momentumDom os k (gnsJointCoreDom_P_mem os j ⟨smear4D os g0 g1 g2 g3 ψ, smear4D_mem_core os g0 g1 g2 g3 ψ⟩)⟩ := by
    intro g0 g1 g2 g3 ψ
    have h_p0 : ∀ a b c d (h : smear4D os a b c d ψ ∈ gnsMomentumDom os 0),
        gnsMomentum os 0 ⟨smear4D os a b c d ψ, h⟩ = Complex.I • smear4D os a b.derivTest c d ψ :=
      fun a b c d _ => (smear4D_mem_P_and_eq os 0 a b c d ψ).2
    have h_p1 : ∀ a b c d (h : smear4D os a b c d ψ ∈ gnsMomentumDom os 1),
        gnsMomentum os 1 ⟨smear4D os a b c d ψ, h⟩ = Complex.I • smear4D os a b c.derivTest d ψ :=
      fun a b c d _ => (smear4D_mem_P_and_eq os 1 a b c d ψ).2
    have h_p2 : ∀ a b c d (h : smear4D os a b c d ψ ∈ gnsMomentumDom os 2),
        gnsMomentum os 2 ⟨smear4D os a b c d ψ, h⟩ = Complex.I • smear4D os a b c d.derivTest ψ :=
      fun a b c d _ => (smear4D_mem_P_and_eq os 2 a b c d ψ).2
    have h_eqP : ∀ (m : Fin 3) {x y : GNSLocalHilbert os}
        (hx : x ∈ gnsMomentumDom os m) (hy : y ∈ gnsMomentumDom os m),
        x = y → gnsMomentum os m ⟨x, hx⟩ = gnsMomentum os m ⟨y, hy⟩ := by
      intro m x y hx hy h; subst h; rfl
    have h_smul : ∀ (m : Fin 3) (c : ℂ) (x : GNSLocalHilbert os) (hx : x ∈ gnsMomentumDom os m)
        (hcx : c • x ∈ gnsMomentumDom os m),
        gnsMomentum os m ⟨c • x, hcx⟩ = c • gnsMomentum os m ⟨x, hx⟩ :=
      fun m c x hx _ => map_smul (gnsMomentum os m) c ⟨x, hx⟩
    fin_cases j <;> fin_cases k
    · rfl
    · calc gnsMomentum os 0 ⟨gnsMomentum os 1 ⟨smear4D os g0 g1 g2 g3 ψ, _⟩, _⟩
          = gnsMomentum os 0 ⟨Complex.I • smear4D os g0 g1 g2.derivTest g3 ψ,
              (gnsMomentumDom os 0).smul_mem _ (smear4D_mem_P_and_eq os 0 _ _ _ _ _).1⟩ :=
            h_eqP 0 _ _ (h_p1 _ _ _ _ _)
        _ = Complex.I • (Complex.I • smear4D os g0 g1.derivTest g2.derivTest g3 ψ) := by
            rw [h_smul 0 _ _ (smear4D_mem_P_and_eq os 0 _ _ _ _ _).1, h_p0]
        _ = gnsMomentum os 1 ⟨Complex.I • smear4D os g0 g1.derivTest g2 g3 ψ,
              (gnsMomentumDom os 1).smul_mem _ (smear4D_mem_P_and_eq os 1 _ _ _ _ _).1⟩ := by
            rw [h_smul 1 _ _ (smear4D_mem_P_and_eq os 1 _ _ _ _ _).1, h_p1]
        _ = gnsMomentum os 1 ⟨gnsMomentum os 0 ⟨smear4D os g0 g1 g2 g3 ψ, _⟩, _⟩ :=
            h_eqP 1 _ _ (h_p0 _ _ _ _ _).symm
    · calc gnsMomentum os 0 ⟨gnsMomentum os 2 ⟨smear4D os g0 g1 g2 g3 ψ, _⟩, _⟩
          = gnsMomentum os 0 ⟨Complex.I • smear4D os g0 g1 g2 g3.derivTest ψ,
              (gnsMomentumDom os 0).smul_mem _ (smear4D_mem_P_and_eq os 0 _ _ _ _ _).1⟩ :=
            h_eqP 0 _ _ (h_p2 _ _ _ _ _)
        _ = Complex.I • (Complex.I • smear4D os g0 g1.derivTest g2 g3.derivTest ψ) := by
            rw [h_smul 0 _ _ (smear4D_mem_P_and_eq os 0 _ _ _ _ _).1, h_p0]
        _ = gnsMomentum os 2 ⟨Complex.I • smear4D os g0 g1.derivTest g2 g3 ψ,
              (gnsMomentumDom os 2).smul_mem _ (smear4D_mem_P_and_eq os 2 _ _ _ _ _).1⟩ := by
            rw [h_smul 2 _ _ (smear4D_mem_P_and_eq os 2 _ _ _ _ _).1, h_p2]
        _ = gnsMomentum os 2 ⟨gnsMomentum os 0 ⟨smear4D os g0 g1 g2 g3 ψ, _⟩, _⟩ :=
            h_eqP 2 _ _ (h_p0 _ _ _ _ _).symm
    · calc gnsMomentum os 1 ⟨gnsMomentum os 0 ⟨smear4D os g0 g1 g2 g3 ψ, _⟩, _⟩
          = gnsMomentum os 1 ⟨Complex.I • smear4D os g0 g1.derivTest g2 g3 ψ,
              (gnsMomentumDom os 1).smul_mem _ (smear4D_mem_P_and_eq os 1 _ _ _ _ _).1⟩ :=
            h_eqP 1 _ _ (h_p0 _ _ _ _ _)
        _ = Complex.I • (Complex.I • smear4D os g0 g1.derivTest g2.derivTest g3 ψ) := by
            rw [h_smul 1 _ _ (smear4D_mem_P_and_eq os 1 _ _ _ _ _).1, h_p1]
        _ = gnsMomentum os 0 ⟨Complex.I • smear4D os g0 g1 g2.derivTest g3 ψ,
              (gnsMomentumDom os 0).smul_mem _ (smear4D_mem_P_and_eq os 0 _ _ _ _ _).1⟩ := by
            rw [h_smul 0 _ _ (smear4D_mem_P_and_eq os 0 _ _ _ _ _).1, h_p0]
        _ = gnsMomentum os 0 ⟨gnsMomentum os 1 ⟨smear4D os g0 g1 g2 g3 ψ, _⟩, _⟩ :=
            h_eqP 0 _ _ (h_p1 _ _ _ _ _).symm
    · rfl
    · calc gnsMomentum os 1 ⟨gnsMomentum os 2 ⟨smear4D os g0 g1 g2 g3 ψ, _⟩, _⟩
          = gnsMomentum os 1 ⟨Complex.I • smear4D os g0 g1 g2 g3.derivTest ψ,
              (gnsMomentumDom os 1).smul_mem _ (smear4D_mem_P_and_eq os 1 _ _ _ _ _).1⟩ :=
            h_eqP 1 _ _ (h_p2 _ _ _ _ _)
        _ = Complex.I • (Complex.I • smear4D os g0 g1 g2.derivTest g3.derivTest ψ) := by
            rw [h_smul 1 _ _ (smear4D_mem_P_and_eq os 1 _ _ _ _ _).1, h_p1]
        _ = gnsMomentum os 2 ⟨Complex.I • smear4D os g0 g1 g2.derivTest g3 ψ,
              (gnsMomentumDom os 2).smul_mem _ (smear4D_mem_P_and_eq os 2 _ _ _ _ _).1⟩ := by
            rw [h_smul 2 _ _ (smear4D_mem_P_and_eq os 2 _ _ _ _ _).1, h_p2]
        _ = gnsMomentum os 2 ⟨gnsMomentum os 1 ⟨smear4D os g0 g1 g2 g3 ψ, _⟩, _⟩ :=
            h_eqP 2 _ _ (h_p1 _ _ _ _ _).symm
    · calc gnsMomentum os 2 ⟨gnsMomentum os 0 ⟨smear4D os g0 g1 g2 g3 ψ, _⟩, _⟩
          = gnsMomentum os 2 ⟨Complex.I • smear4D os g0 g1.derivTest g2 g3 ψ,
              (gnsMomentumDom os 2).smul_mem _ (smear4D_mem_P_and_eq os 2 _ _ _ _ _).1⟩ :=
            h_eqP 2 _ _ (h_p0 _ _ _ _ _)
        _ = Complex.I • (Complex.I • smear4D os g0 g1.derivTest g2 g3.derivTest ψ) := by
            rw [h_smul 2 _ _ (smear4D_mem_P_and_eq os 2 _ _ _ _ _).1, h_p2]
        _ = gnsMomentum os 0 ⟨Complex.I • smear4D os g0 g1 g2 g3.derivTest ψ,
              (gnsMomentumDom os 0).smul_mem _ (smear4D_mem_P_and_eq os 0 _ _ _ _ _).1⟩ := by
            rw [h_smul 0 _ _ (smear4D_mem_P_and_eq os 0 _ _ _ _ _).1, h_p0]
        _ = gnsMomentum os 0 ⟨gnsMomentum os 2 ⟨smear4D os g0 g1 g2 g3 ψ, _⟩, _⟩ :=
            h_eqP 0 _ _ (h_p2 _ _ _ _ _).symm
    · calc gnsMomentum os 2 ⟨gnsMomentum os 1 ⟨smear4D os g0 g1 g2 g3 ψ, _⟩, _⟩
          = gnsMomentum os 2 ⟨Complex.I • smear4D os g0 g1 g2.derivTest g3 ψ,
              (gnsMomentumDom os 2).smul_mem _ (smear4D_mem_P_and_eq os 2 _ _ _ _ _).1⟩ :=
            h_eqP 2 _ _ (h_p1 _ _ _ _ _)
        _ = Complex.I • (Complex.I • smear4D os g0 g1 g2.derivTest g3.derivTest ψ) := by
            rw [h_smul 2 _ _ (smear4D_mem_P_and_eq os 2 _ _ _ _ _).1, h_p2]
        _ = gnsMomentum os 1 ⟨Complex.I • smear4D os g0 g1 g2 g3.derivTest ψ,
              (gnsMomentumDom os 1).smul_mem _ (smear4D_mem_P_and_eq os 1 _ _ _ _ _).1⟩ := by
            rw [h_smul 1 _ _ (smear4D_mem_P_and_eq os 1 _ _ _ _ _).1, h_p1]
        _ = gnsMomentum os 1 ⟨gnsMomentum os 2 ⟨smear4D os g0 g1 g2 g3 ψ, _⟩, _⟩ :=
            h_eqP 1 _ _ (h_p2 _ _ _ _ _).symm
    · rfl
  refine Submodule.span_induction
    (p := fun y hy =>
      gnsMomentum os j ⟨gnsMomentum os k ⟨y, gnsJointCoreDom_le_momentumDom os k hy⟩,
        gnsJointCoreDom_le_momentumDom os j (gnsJointCoreDom_P_mem os k ⟨y, hy⟩)⟩ =
      gnsMomentum os k ⟨gnsMomentum os j ⟨y, gnsJointCoreDom_le_momentumDom os j hy⟩,
        gnsJointCoreDom_le_momentumDom os k (gnsJointCoreDom_P_mem os j ⟨y, hy⟩)⟩)
    ?_ ?_ ?_ ?_ φ.2
  · rintro _ ⟨g0, g1, g2, g3, ψ, rfl⟩; exact h_gen g0 g1 g2 g3 ψ
  · change gnsMomentum os j ⟨gnsMomentum os k 0, _⟩ = gnsMomentum os k ⟨gnsMomentum os j 0, _⟩
    have hz : ∀ (m : Fin 3) (h0 : (0 : GNSLocalHilbert os) ∈ gnsMomentumDom os m),
        gnsMomentum os m ⟨0, h0⟩ = 0 := fun m _ => map_zero (gnsMomentum os m)
    simp only [map_zero, hz]
  · intro x y hx hy ihx ihy
    have h1 := map_add (gnsMomentum os k)
      ⟨x, gnsJointCoreDom_le_momentumDom os k hx⟩ ⟨y, gnsJointCoreDom_le_momentumDom os k hy⟩
    have h2 := map_add (gnsMomentum os j)
      ⟨x, gnsJointCoreDom_le_momentumDom os j hx⟩ ⟨y, gnsJointCoreDom_le_momentumDom os j hy⟩
    have hl : (⟨gnsMomentum os k ⟨x + y, gnsJointCoreDom_le_momentumDom os k (Submodule.add_mem _ hx hy)⟩,
        gnsJointCoreDom_le_momentumDom os j (gnsJointCoreDom_P_mem os k ⟨x + y, Submodule.add_mem _ hx hy⟩)⟩ : gnsMomentumDom os j) =
      ⟨gnsMomentum os k ⟨x, gnsJointCoreDom_le_momentumDom os k hx⟩,
        gnsJointCoreDom_le_momentumDom os j (gnsJointCoreDom_P_mem os k ⟨x, hx⟩)⟩ +
      ⟨gnsMomentum os k ⟨y, gnsJointCoreDom_le_momentumDom os k hy⟩,
        gnsJointCoreDom_le_momentumDom os j (gnsJointCoreDom_P_mem os k ⟨y, hy⟩)⟩ := Subtype.ext h1
    have hr : (⟨gnsMomentum os j ⟨x + y, gnsJointCoreDom_le_momentumDom os j (Submodule.add_mem _ hx hy)⟩,
        gnsJointCoreDom_le_momentumDom os k (gnsJointCoreDom_P_mem os j ⟨x + y, Submodule.add_mem _ hx hy⟩)⟩ : gnsMomentumDom os k) =
      ⟨gnsMomentum os j ⟨x, gnsJointCoreDom_le_momentumDom os j hx⟩,
        gnsJointCoreDom_le_momentumDom os k (gnsJointCoreDom_P_mem os j ⟨x, hx⟩)⟩ +
      ⟨gnsMomentum os j ⟨y, gnsJointCoreDom_le_momentumDom os j hy⟩,
        gnsJointCoreDom_le_momentumDom os k (gnsJointCoreDom_P_mem os j ⟨y, hy⟩)⟩ := Subtype.ext h2
    rw [hl, hr, map_add, map_add, ihx, ihy]
  · intro c x hx ihx
    have h1 := map_smul (gnsMomentum os k) c ⟨x, gnsJointCoreDom_le_momentumDom os k hx⟩
    have h2 := map_smul (gnsMomentum os j) c ⟨x, gnsJointCoreDom_le_momentumDom os j hx⟩
    have hl : (⟨gnsMomentum os k ⟨c • x, gnsJointCoreDom_le_momentumDom os k (Submodule.smul_mem _ c hx)⟩,
        gnsJointCoreDom_le_momentumDom os j (gnsJointCoreDom_P_mem os k ⟨c • x, Submodule.smul_mem _ c hx⟩)⟩ : gnsMomentumDom os j) =
      c • ⟨gnsMomentum os k ⟨x, gnsJointCoreDom_le_momentumDom os k hx⟩,
        gnsJointCoreDom_le_momentumDom os j (gnsJointCoreDom_P_mem os k ⟨x, hx⟩)⟩ := Subtype.ext h1
    have hr : (⟨gnsMomentum os j ⟨c • x, gnsJointCoreDom_le_momentumDom os j (Submodule.smul_mem _ c hx)⟩,
        gnsJointCoreDom_le_momentumDom os k (gnsJointCoreDom_P_mem os j ⟨c • x, Submodule.smul_mem _ c hx⟩)⟩ : gnsMomentumDom os k) =
      c • ⟨gnsMomentum os j ⟨x, gnsJointCoreDom_le_momentumDom os j hx⟩,
        gnsJointCoreDom_le_momentumDom os k (gnsJointCoreDom_P_mem os j ⟨x, hx⟩)⟩ := Subtype.ext h2
    rw [hl, hr, map_smul, map_smul, ihx]

/-- **Strong commutativity of `H_loc` and `P_k` on the joint core**:
    `H_loc (P_k φ) = P_k (H_loc φ)`. -/
theorem gnsHamiltonian_comm_momentum_on_core
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3) (φ : gnsJointCoreDom os) :
    gnsLocalHamiltonian os ⟨gnsMomentum os k ⟨φ.1, gnsJointCoreDom_le_momentumDom os k φ.2⟩,
      gnsJointCoreDom_le_hamiltonianDom os (gnsJointCoreDom_P_mem os k φ)⟩ =
    gnsMomentum os k ⟨gnsLocalHamiltonian os ⟨φ.1, gnsJointCoreDom_le_hamiltonianDom os φ.2⟩,
      gnsJointCoreDom_le_momentumDom os k (gnsJointCoreDom_H_mem os φ)⟩ := by
  have h_gen : ∀ (g0 : SmoothPosTest) (g1 g2 g3 : SmoothCompactTest) (ψ : GNSLocalHilbert os),
      gnsLocalHamiltonian os ⟨gnsMomentum os k ⟨smear4D os g0 g1 g2 g3 ψ, (smear4D_mem_P_and_eq os k g0 g1 g2 g3 ψ).1⟩,
        gnsJointCoreDom_le_hamiltonianDom os (gnsJointCoreDom_P_mem os k ⟨smear4D os g0 g1 g2 g3 ψ, smear4D_mem_core os g0 g1 g2 g3 ψ⟩)⟩ =
      gnsMomentum os k ⟨gnsLocalHamiltonian os ⟨smear4D os g0 g1 g2 g3 ψ, (smear4D_mem_H_and_eq os g0 g1 g2 g3 ψ).1⟩,
        gnsJointCoreDom_le_momentumDom os k (gnsJointCoreDom_H_mem os ⟨smear4D os g0 g1 g2 g3 ψ, smear4D_mem_core os g0 g1 g2 g3 ψ⟩)⟩ := by
    intro g0 g1 g2 g3 ψ
    have h_H : ∀ a b c d (h : smear4D os a b c d ψ ∈ gnsLocalHamiltonianDom os),
        gnsLocalHamiltonian os ⟨smear4D os a b c d ψ, h⟩ = smear4D os a.derivTest b c d ψ :=
      fun a b c d _ => (smear4D_mem_H_and_eq os a b c d ψ).2
    have h_p0 : ∀ a b c d (h : smear4D os a b c d ψ ∈ gnsMomentumDom os 0),
        gnsMomentum os 0 ⟨smear4D os a b c d ψ, h⟩ = Complex.I • smear4D os a b.derivTest c d ψ :=
      fun a b c d _ => (smear4D_mem_P_and_eq os 0 a b c d ψ).2
    have h_p1 : ∀ a b c d (h : smear4D os a b c d ψ ∈ gnsMomentumDom os 1),
        gnsMomentum os 1 ⟨smear4D os a b c d ψ, h⟩ = Complex.I • smear4D os a b c.derivTest d ψ :=
      fun a b c d _ => (smear4D_mem_P_and_eq os 1 a b c d ψ).2
    have h_p2 : ∀ a b c d (h : smear4D os a b c d ψ ∈ gnsMomentumDom os 2),
        gnsMomentum os 2 ⟨smear4D os a b c d ψ, h⟩ = Complex.I • smear4D os a b c d.derivTest ψ :=
      fun a b c d _ => (smear4D_mem_P_and_eq os 2 a b c d ψ).2
    have h_eqH : ∀ {x y : GNSLocalHilbert os}
        (hx : x ∈ gnsLocalHamiltonianDom os) (hy : y ∈ gnsLocalHamiltonianDom os),
        x = y → gnsLocalHamiltonian os ⟨x, hx⟩ = gnsLocalHamiltonian os ⟨y, hy⟩ := by
      intro x y hx hy h; subst h; rfl
    have h_eqP : ∀ (m : Fin 3) {x y : GNSLocalHilbert os}
        (hx : x ∈ gnsMomentumDom os m) (hy : y ∈ gnsMomentumDom os m),
        x = y → gnsMomentum os m ⟨x, hx⟩ = gnsMomentum os m ⟨y, hy⟩ := by
      intro m x y hx hy h; subst h; rfl
    have h_H_smul : ∀ (c : ℂ) (x : GNSLocalHilbert os) (hx : x ∈ gnsLocalHamiltonianDom os)
        (hcx : c • x ∈ gnsLocalHamiltonianDom os),
        gnsLocalHamiltonian os ⟨c • x, hcx⟩ = c • gnsLocalHamiltonian os ⟨x, hx⟩ :=
      fun c x hx _ => map_smul (gnsLocalHamiltonian os) c ⟨x, hx⟩
    fin_cases k
    · calc gnsLocalHamiltonian os ⟨gnsMomentum os 0 ⟨smear4D os g0 g1 g2 g3 ψ, _⟩, _⟩
          = gnsLocalHamiltonian os ⟨Complex.I • smear4D os g0 g1.derivTest g2 g3 ψ,
              (gnsLocalHamiltonianDom os).smul_mem _ (smear4D_mem_H_and_eq os _ _ _ _ _).1⟩ :=
            h_eqH _ _ (h_p0 _ _ _ _ _)
        _ = Complex.I • smear4D os g0.derivTest g1.derivTest g2 g3 ψ := by
            rw [h_H_smul _ _ (smear4D_mem_H_and_eq os _ _ _ _ _).1, h_H]
        _ = gnsMomentum os 0 ⟨smear4D os g0.derivTest g1 g2 g3 ψ,
              (smear4D_mem_P_and_eq os 0 _ _ _ _ _).1⟩ := (h_p0 _ _ _ _ _).symm
        _ = gnsMomentum os 0 ⟨gnsLocalHamiltonian os ⟨smear4D os g0 g1 g2 g3 ψ, _⟩, _⟩ :=
            h_eqP 0 _ _ (h_H _ _ _ _ _).symm
    · calc gnsLocalHamiltonian os ⟨gnsMomentum os 1 ⟨smear4D os g0 g1 g2 g3 ψ, _⟩, _⟩
          = gnsLocalHamiltonian os ⟨Complex.I • smear4D os g0 g1 g2.derivTest g3 ψ,
              (gnsLocalHamiltonianDom os).smul_mem _ (smear4D_mem_H_and_eq os _ _ _ _ _).1⟩ :=
            h_eqH _ _ (h_p1 _ _ _ _ _)
        _ = Complex.I • smear4D os g0.derivTest g1 g2.derivTest g3 ψ := by
            rw [h_H_smul _ _ (smear4D_mem_H_and_eq os _ _ _ _ _).1, h_H]
        _ = gnsMomentum os 1 ⟨smear4D os g0.derivTest g1 g2 g3 ψ,
              (smear4D_mem_P_and_eq os 1 _ _ _ _ _).1⟩ := (h_p1 _ _ _ _ _).symm
        _ = gnsMomentum os 1 ⟨gnsLocalHamiltonian os ⟨smear4D os g0 g1 g2 g3 ψ, _⟩, _⟩ :=
            h_eqP 1 _ _ (h_H _ _ _ _ _).symm
    · calc gnsLocalHamiltonian os ⟨gnsMomentum os 2 ⟨smear4D os g0 g1 g2 g3 ψ, _⟩, _⟩
          = gnsLocalHamiltonian os ⟨Complex.I • smear4D os g0 g1 g2 g3.derivTest ψ,
              (gnsLocalHamiltonianDom os).smul_mem _ (smear4D_mem_H_and_eq os _ _ _ _ _).1⟩ :=
            h_eqH _ _ (h_p2 _ _ _ _ _)
        _ = Complex.I • smear4D os g0.derivTest g1 g2 g3.derivTest ψ := by
            rw [h_H_smul _ _ (smear4D_mem_H_and_eq os _ _ _ _ _).1, h_H]
        _ = gnsMomentum os 2 ⟨smear4D os g0.derivTest g1 g2 g3 ψ,
              (smear4D_mem_P_and_eq os 2 _ _ _ _ _).1⟩ := (h_p2 _ _ _ _ _).symm
        _ = gnsMomentum os 2 ⟨gnsLocalHamiltonian os ⟨smear4D os g0 g1 g2 g3 ψ, _⟩, _⟩ :=
            h_eqP 2 _ _ (h_H _ _ _ _ _).symm
  refine Submodule.span_induction
    (p := fun y hy =>
      gnsLocalHamiltonian os ⟨gnsMomentum os k ⟨y, gnsJointCoreDom_le_momentumDom os k hy⟩,
        gnsJointCoreDom_le_hamiltonianDom os (gnsJointCoreDom_P_mem os k ⟨y, hy⟩)⟩ =
      gnsMomentum os k ⟨gnsLocalHamiltonian os ⟨y, gnsJointCoreDom_le_hamiltonianDom os hy⟩,
        gnsJointCoreDom_le_momentumDom os k (gnsJointCoreDom_H_mem os ⟨y, hy⟩)⟩)
    ?_ ?_ ?_ ?_ φ.2
  · rintro _ ⟨g0, g1, g2, g3, ψ, rfl⟩; exact h_gen g0 g1 g2 g3 ψ
  · have hzH : ∀ (h0 : (0 : GNSLocalHilbert os) ∈ gnsLocalHamiltonianDom os),
        gnsLocalHamiltonian os ⟨0, h0⟩ = 0 := fun _ => map_zero (gnsLocalHamiltonian os)
    have hzP : ∀ (h0 : (0 : GNSLocalHilbert os) ∈ gnsMomentumDom os k),
        gnsMomentum os k ⟨0, h0⟩ = 0 := fun _ => map_zero (gnsMomentum os k)
    simp only [hzH, hzP]
  · intro x y hx hy ihx ihy
    have h1 := map_add (gnsMomentum os k)
      ⟨x, gnsJointCoreDom_le_momentumDom os k hx⟩ ⟨y, gnsJointCoreDom_le_momentumDom os k hy⟩
    have h2 := map_add (gnsLocalHamiltonian os)
      ⟨x, gnsJointCoreDom_le_hamiltonianDom os hx⟩ ⟨y, gnsJointCoreDom_le_hamiltonianDom os hy⟩
    have hl : (⟨gnsMomentum os k ⟨x + y, gnsJointCoreDom_le_momentumDom os k (Submodule.add_mem _ hx hy)⟩,
        gnsJointCoreDom_le_hamiltonianDom os (gnsJointCoreDom_P_mem os k ⟨x + y, Submodule.add_mem _ hx hy⟩)⟩ : gnsLocalHamiltonianDom os) =
      ⟨gnsMomentum os k ⟨x, gnsJointCoreDom_le_momentumDom os k hx⟩,
        gnsJointCoreDom_le_hamiltonianDom os (gnsJointCoreDom_P_mem os k ⟨x, hx⟩)⟩ +
      ⟨gnsMomentum os k ⟨y, gnsJointCoreDom_le_momentumDom os k hy⟩,
        gnsJointCoreDom_le_hamiltonianDom os (gnsJointCoreDom_P_mem os k ⟨y, hy⟩)⟩ := Subtype.ext h1
    have hr : (⟨gnsLocalHamiltonian os ⟨x + y, gnsJointCoreDom_le_hamiltonianDom os (Submodule.add_mem _ hx hy)⟩,
        gnsJointCoreDom_le_momentumDom os k (gnsJointCoreDom_H_mem os ⟨x + y, Submodule.add_mem _ hx hy⟩)⟩ : gnsMomentumDom os k) =
      ⟨gnsLocalHamiltonian os ⟨x, gnsJointCoreDom_le_hamiltonianDom os hx⟩,
        gnsJointCoreDom_le_momentumDom os k (gnsJointCoreDom_H_mem os ⟨x, hx⟩)⟩ +
      ⟨gnsLocalHamiltonian os ⟨y, gnsJointCoreDom_le_hamiltonianDom os hy⟩,
        gnsJointCoreDom_le_momentumDom os k (gnsJointCoreDom_H_mem os ⟨y, hy⟩)⟩ := Subtype.ext h2
    rw [hl, hr, map_add, map_add, ihx, ihy]
  · intro c x hx ihx
    have h1 := map_smul (gnsMomentum os k) c ⟨x, gnsJointCoreDom_le_momentumDom os k hx⟩
    have h2 := map_smul (gnsLocalHamiltonian os) c ⟨x, gnsJointCoreDom_le_hamiltonianDom os hx⟩
    have hl : (⟨gnsMomentum os k ⟨c • x, gnsJointCoreDom_le_momentumDom os k (Submodule.smul_mem _ c hx)⟩,
        gnsJointCoreDom_le_hamiltonianDom os (gnsJointCoreDom_P_mem os k ⟨c • x, Submodule.smul_mem _ c hx⟩)⟩ : gnsLocalHamiltonianDom os) =
      c • ⟨gnsMomentum os k ⟨x, gnsJointCoreDom_le_momentumDom os k hx⟩,
        gnsJointCoreDom_le_hamiltonianDom os (gnsJointCoreDom_P_mem os k ⟨x, hx⟩)⟩ := Subtype.ext h1
    have hr : (⟨gnsLocalHamiltonian os ⟨c • x, gnsJointCoreDom_le_hamiltonianDom os (Submodule.smul_mem _ c hx)⟩,
        gnsJointCoreDom_le_momentumDom os k (gnsJointCoreDom_H_mem os ⟨c • x, Submodule.smul_mem _ c hx⟩)⟩ : gnsMomentumDom os k) =
      c • ⟨gnsLocalHamiltonian os ⟨x, gnsJointCoreDom_le_hamiltonianDom os hx⟩,
        gnsJointCoreDom_le_momentumDom os k (gnsJointCoreDom_H_mem os ⟨x, hx⟩)⟩ := Subtype.ext h2
    rw [hl, hr, map_smul, map_smul, ihx]

/-- Standard normalized smooth bump function on `(0, δ)` (`∫ = 1`, `C_c^∞`, `tsupport ⊆ (0, δ)`). -/
private theorem exists_norm_smooth_pos_bump {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : SmoothPosTest, (∀ t, 0 ≤ g.f t) ∧ (tsupport g.f ⊆ Set.Icc (δ / 4) (3 * δ / 4)) ∧
      (∫ t : ℝ, g.f t = 1) := by
  let b : ContDiffBump (δ / 2) := ⟨δ / 8, δ / 4, by linarith, by linarith⟩
  have h_pos : 0 < ∫ t : ℝ, b t := b.integral_pos
  let g : SmoothPosTest :=
    { f := fun t => (∫ u : ℝ, b u)⁻¹ * b t
      contDiff := contDiff_const.mul b.contDiff
      compactSupport := b.hasCompactSupport.mul_left
      support_pos := by
        intro t ht
        have hb_mem : t ∈ tsupport b :=
          tsupport_mul_subset_right ht
        rw [b.tsupport_eq] at hb_mem
        rw [Metric.mem_closedBall, Real.dist_eq] at hb_mem
        dsimp [b] at hb_mem
        show 0 < t
        linarith [(abs_le.mp hb_mem).1] }
  refine ⟨g, fun t => mul_nonneg (inv_nonneg.mpr h_pos.le) (b.nonneg' t), ?_, ?_⟩
  · intro t ht
    have hb_mem : t ∈ tsupport b := tsupport_mul_subset_right ht
    rw [b.tsupport_eq] at hb_mem
    rw [Metric.mem_closedBall, Real.dist_eq] at hb_mem
    dsimp [b] at hb_mem
    have := abs_le.mp hb_mem
    exact ⟨by linarith, by linarith⟩
  · dsimp [g]; rw [integral_const_mul, inv_mul_cancel₀ h_pos.ne']

/-- Standard normalized smooth bump function on `(-δ, δ)` (`∫ = 1`, `C_c^∞`, `tsupport ⊆ [-δ, δ]`). -/
private theorem exists_norm_smooth_bump {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : SmoothCompactTest, (∀ a, 0 ≤ g.f a) ∧ (tsupport g.f ⊆ Set.Icc (-δ) δ) ∧
      (∫ a : ℝ, g.f a = 1) := by
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by linarith, by linarith⟩
  have h_pos : 0 < ∫ t : ℝ, b t := b.integral_pos
  let g : SmoothCompactTest :=
    { f := fun t => (∫ u : ℝ, b u)⁻¹ * b t
      contDiff := contDiff_const.mul b.contDiff
      compactSupport := b.hasCompactSupport.mul_left }
  refine ⟨g, fun t => mul_nonneg (inv_nonneg.mpr h_pos.le) (b.nonneg' t), ?_, ?_⟩
  · intro t ht
    have hb_mem : t ∈ tsupport b := tsupport_mul_subset_right ht
    rw [b.tsupport_eq] at hb_mem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hb_mem
    dsimp [b] at hb_mem
    exact abs_le.mp hb_mem
  · dsimp [g]; rw [integral_const_mul, inv_mul_cancel₀ h_pos.ne']

private theorem norm_smearAxis_sub_le
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) (k : Fin 3)
    (g : SmoothCompactTest) (hg_nn : ∀ a, 0 ≤ g.f a) (hg_int : ∫ a, g.f a = 1)
    {δ η : ℝ} (hg_supp : tsupport g.f ⊆ Set.Icc (-δ) δ)
    (ψ : GNSLocalHilbert os)
    (h_bd : ∀ a ∈ Set.Icc (-δ) δ, ‖gnsMomentumCurve os k ψ a - ψ‖ ≤ η) :
    ‖smearAxis os k g ψ - ψ‖ ≤ η := by
  have h_diff : smearAxis os k g ψ - ψ =
      ∫ a : ℝ, g.f a • (gnsMomentumCurve os k ψ a - ψ) := by
    have h_gi : Integrable g.f volume := g.contDiff.continuous.integrable_of_hasCompactSupport g.compactSupport
    have h_c : ∫ a : ℝ, g.f a • ψ = ψ := by
      rw [integral_smul_const, hg_int, one_smul]
    calc smearAxis os k g ψ - ψ
        = (∫ a : ℝ, g.f a • gnsMomentumCurve os k ψ a) - ∫ a : ℝ, g.f a • ψ := by
          unfold smearAxis; rw [h_c]
      _ = ∫ a : ℝ, (g.f a • gnsMomentumCurve os k ψ a - g.f a • ψ) :=
          (integral_sub (smearAxis_integrable os k g ψ) (h_gi.smul_const ψ)).symm
      _ = ∫ a : ℝ, g.f a • (gnsMomentumCurve os k ψ a - ψ) := by
          congr 1; funext a; rw [smul_sub]
  have h_gi : Integrable g.f volume := g.contDiff.continuous.integrable_of_hasCompactSupport g.compactSupport
  rw [h_diff]
  calc ‖∫ a : ℝ, g.f a • (gnsMomentumCurve os k ψ a - ψ)‖
      ≤ ∫ a : ℝ, g.f a * η := by
        refine norm_integral_le_of_norm_le (h_gi.mul_const η) (Eventually.of_forall fun a => ?_)
        rw [norm_smul, Real.norm_of_nonneg (hg_nn a)]
        by_cases ha : a ∈ tsupport g.f
        · exact mul_le_mul_of_nonneg_left (h_bd a (hg_supp ha)) (hg_nn a)
        · simp [image_eq_zero_of_notMem_tsupport ha]
    _ = (∫ a : ℝ, g.f a) * η := integral_mul_const η g.f
    _ = η := by rw [hg_int, one_mul]

private theorem norm_smearTime_sub_le
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv)
    (g : SmoothPosTest) (hg_nn : ∀ t, 0 ≤ g.f t) (hg_int : ∫ t, g.f t = 1)
    {δ η : ℝ} (hg_supp : tsupport g.f ⊆ Set.Icc (δ / 4) (3 * δ / 4))
    (ψ : GNSLocalHilbert os)
    (h_bd : ∀ t ∈ Set.Icc (δ / 4) (3 * δ / 4), ‖gnsLocalSemigroupCurve os ψ t - ψ‖ ≤ η) :
    ‖smearTime os g ψ - ψ‖ ≤ η := by
  have h_gi : Integrable g.f volume := g.contDiff.continuous.integrable_of_hasCompactSupport g.compactSupport
  have h_diff : smearTime os g ψ - ψ =
      ∫ t : ℝ, g.f t • (gnsLocalSemigroupCurve os ψ t - ψ) := by
    have h_c : ∫ t : ℝ, g.f t • ψ = ψ := by
      rw [integral_smul_const, hg_int, one_smul]
    calc smearTime os g ψ - ψ
        = (∫ t : ℝ, g.f t • gnsLocalSemigroupCurve os ψ t) - ∫ t : ℝ, g.f t • ψ := by
          unfold smearTime; rw [h_c]
      _ = ∫ t : ℝ, (g.f t • gnsLocalSemigroupCurve os ψ t - g.f t • ψ) :=
          (integral_sub (smearTime_integrable os g ψ) (h_gi.smul_const ψ)).symm
      _ = ∫ t : ℝ, g.f t • (gnsLocalSemigroupCurve os ψ t - ψ) := by
          congr 1; funext t; rw [smul_sub]
  rw [h_diff]
  calc ‖∫ t : ℝ, g.f t • (gnsLocalSemigroupCurve os ψ t - ψ)‖
      ≤ ∫ t : ℝ, g.f t * η := by
        refine norm_integral_le_of_norm_le (h_gi.mul_const η) (Eventually.of_forall fun t => ?_)
        rw [norm_smul, Real.norm_of_nonneg (hg_nn t)]
        by_cases ht : t ∈ tsupport g.f
        · exact mul_le_mul_of_nonneg_left (h_bd t (hg_supp ht)) (hg_nn t)
        · simp [image_eq_zero_of_notMem_tsupport ht]
    _ = (∫ t : ℝ, g.f t) * η := integral_mul_const η g.f
    _ = η := by rw [hg_int, one_mul]

/-- **Density of the joint invariant `C_c^∞` core domain `gnsJointCoreDom os`**. -/
theorem gnsJointCoreDom_dense
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    Dense (gnsJointCoreDom os : Set (GNSLocalHilbert os)) := by
  rw [Metric.dense_iff]
  intro ψ r hr
  have hr4 : 0 < r / 5 := by linarith
  have h_t_cont : ContinuousWithinAt (gnsLocalSemigroupCurve os ψ) (Set.Ici 0) 0 :=
    gnsLocalSemigroup_continuousOn os ψ 0 (Set.mem_Ici.mpr le_rfl)
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.continuousWithinAt_iff.mp h_t_cont (r / 5) hr4
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.continuousAt_iff.mp
    (gnsMomentumCurve_continuous os 0 ψ).continuousAt (r / 5) hr4
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.continuousAt_iff.mp
    (gnsMomentumCurve_continuous os 1 ψ).continuousAt (r / 5) hr4
  obtain ⟨δ3, hδ3_pos, hδ3⟩ := Metric.continuousAt_iff.mp
    (gnsMomentumCurve_continuous os 2 ψ).continuousAt (r / 5) hr4
  obtain ⟨g0, hg0_nn, hg0_s, hg0_i⟩ := exists_norm_smooth_pos_bump hδ0_pos
  obtain ⟨g1, hg1_nn, hg1_s, hg1_i⟩ := exists_norm_smooth_bump (half_pos hδ1_pos)
  obtain ⟨g2, hg2_nn, hg2_s, hg2_i⟩ := exists_norm_smooth_bump (half_pos hδ2_pos)
  obtain ⟨g3, hg3_nn, hg3_s, hg3_i⟩ := exists_norm_smooth_bump (half_pos hδ3_pos)
  have h_n0 : ‖smearTime os g0 ψ - ψ‖ ≤ r / 5 :=
    norm_smearTime_sub_le os g0 hg0_nn hg0_i hg0_s ψ fun t ht => by
      have hd : dist t 0 < δ0 := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
      have h := hδ0 (Set.mem_Ici.mpr (by linarith [ht.1])) hd
      rw [dist_eq_norm, show gnsLocalSemigroupCurve os ψ 0 = ψ by
        unfold gnsLocalSemigroupCurve; simp [gnsLocalSemigroup_zero]] at h
      exact h.le
  have h_n_axis : ∀ (k : Fin 3) (g : SmoothCompactTest) (hg_nn : ∀ a, 0 ≤ g.f a)
      (hg_i : ∫ a, g.f a = 1) (δ : ℝ) (hδ_pos : 0 < δ)
      (hg_s : tsupport g.f ⊆ Set.Icc (-(δ / 2)) (δ / 2))
      (hδ : ∀ a, dist a 0 < δ → dist (gnsMomentumCurve os k ψ a) (gnsMomentumCurve os k ψ 0) < r / 5),
      ‖smearAxis os k g ψ - ψ‖ ≤ r / 5 := by
    intro k g hg_nn hg_i δ hδ_pos hg_s hδ
    exact norm_smearAxis_sub_le os k g hg_nn hg_i hg_s ψ fun a ha => by
      have hd : dist a 0 < δ := by
        rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt (abs_le.mpr ha) (by linarith)
      have h := hδ a hd
      rw [dist_eq_norm, show gnsMomentumCurve os k ψ 0 = ψ by
        simp [gnsMomentumCurve, gnsLocalSpatialTrans_zero]] at h
      exact h.le
  have h_n1 := h_n_axis 0 g1 hg1_nn hg1_i δ1 hδ1_pos hg1_s hδ1
  have h_n2 := h_n_axis 1 g2 hg2_nn hg2_i δ2 hδ2_pos hg2_s hδ2
  have h_n3 := h_n_axis 2 g3 hg3_nn hg3_i δ3 hδ3_pos hg3_s hδ3
  have h_norm_smearTime : ∀ (v : GNSLocalHilbert os), ‖smearTime os g0 v‖ ≤ ‖v‖ := by
    intro v
    have h_gi : Integrable g0.f volume := g0.contDiff.continuous.integrable_of_hasCompactSupport g0.compactSupport
    calc ‖smearTime os g0 v‖
        ≤ ∫ t : ℝ, g0.f t * ‖v‖ := norm_integral_le_of_norm_le (h_gi.mul_const ‖v‖)
          (Eventually.of_forall fun t => by
            rw [norm_smul, Real.norm_of_nonneg (hg0_nn t)]
            refine mul_le_mul_of_nonneg_left ?_ (hg0_nn t)
            unfold gnsLocalSemigroupCurve; split_ifs with ht
            · exact (ContinuousLinearMap.le_opNorm _ _).trans
                ((mul_le_mul_of_nonneg_right (gnsLocalSemigroup_norm_le_one os t ht) (norm_nonneg _)).trans_eq (one_mul _))
            · exact le_rfl)
      _ = ‖v‖ := by rw [integral_mul_const, hg0_i, one_mul]
  have h_norm_smearAxis : ∀ (k : Fin 3) (g : SmoothCompactTest) (hg_nn : ∀ a, 0 ≤ g.f a)
      (hg_i : ∫ a, g.f a = 1) (v : GNSLocalHilbert os), ‖smearAxis os k g v‖ ≤ ‖v‖ := by
    intro k g hg_nn hg_i v
    have h_gi : Integrable g.f volume := g.contDiff.continuous.integrable_of_hasCompactSupport g.compactSupport
    calc ‖smearAxis os k g v‖
        ≤ ∫ a : ℝ, g.f a * ‖v‖ := norm_integral_le_of_norm_le (h_gi.mul_const ‖v‖)
          (Eventually.of_forall fun a => by
            rw [norm_smul, Real.norm_of_nonneg (hg_nn a)]
            simp [gnsMomentumCurve, (gnsLocalSpatialTrans os _).norm_map])
      _ = ‖v‖ := by rw [integral_mul_const, hg_i, one_mul]
  have h_sub_time : ∀ u v : GNSLocalHilbert os, smearTime os g0 (u - v) = smearTime os g0 u - smearTime os g0 v := by
    intro u v; unfold smearTime
    rw [← integral_sub (smearTime_integrable os g0 u) (smearTime_integrable os g0 v)]
    congr 1; funext t
    rw [show gnsLocalSemigroupCurve os (u - v) t =
        gnsLocalSemigroupCurve os u t - gnsLocalSemigroupCurve os v t by
      unfold gnsLocalSemigroupCurve; split_ifs <;> simp, smul_sub]
  have h_sub_axis : ∀ (k : Fin 3) (g : SmoothCompactTest) (u v : GNSLocalHilbert os),
      smearAxis os k g (u - v) = smearAxis os k g u - smearAxis os k g v := by
    intro k g u v; unfold smearAxis
    rw [← integral_sub (smearAxis_integrable os k g u) (smearAxis_integrable os k g v)]
    congr 1; funext a
    simp only [gnsMomentumCurve, map_sub, smul_sub]
  refine ⟨smear4D os g0 g1 g2 g3 ψ, ?_, smear4D_mem_core os g0 g1 g2 g3 ψ⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have h_tel : smear4D os g0 g1 g2 g3 ψ - ψ =
      smearTime os g0 (smearAxis os 0 g1 (smearAxis os 1 g2 (smearAxis os 2 g3 ψ - ψ))) +
      smearTime os g0 (smearAxis os 0 g1 (smearAxis os 1 g2 ψ - ψ)) +
      smearTime os g0 (smearAxis os 0 g1 ψ - ψ) +
      (smearTime os g0 ψ - ψ) := by
    unfold smear4D
    simp only [h_sub_time, h_sub_axis]
    abel
  rw [h_tel]
  have h1 : ‖smearTime os g0 (smearAxis os 0 g1 (smearAxis os 1 g2 (smearAxis os 2 g3 ψ - ψ)))‖ ≤ r / 5 :=
    (h_norm_smearTime _).trans ((h_norm_smearAxis 0 g1 hg1_nn hg1_i _).trans
      ((h_norm_smearAxis 1 g2 hg2_nn hg2_i _).trans h_n3))
  have h2 : ‖smearTime os g0 (smearAxis os 0 g1 (smearAxis os 1 g2 ψ - ψ))‖ ≤ r / 5 :=
    (h_norm_smearTime _).trans ((h_norm_smearAxis 0 g1 hg1_nn hg1_i _).trans h_n2)
  have h3 : ‖smearTime os g0 (smearAxis os 0 g1 ψ - ψ)‖ ≤ r / 5 :=
    (h_norm_smearTime _).trans h_n1
  calc ‖_ + _ + _ + _‖
      ≤ ‖smearTime os g0 (smearAxis os 0 g1 (smearAxis os 1 g2 (smearAxis os 2 g3 ψ - ψ)))‖ +
        ‖smearTime os g0 (smearAxis os 0 g1 (smearAxis os 1 g2 ψ - ψ))‖ +
        ‖smearTime os g0 (smearAxis os 0 g1 ψ - ψ)‖ +
        ‖smearTime os g0 ψ - ψ‖ := by
          linarith [norm_add_le
            (smearTime os g0 (smearAxis os 0 g1 (smearAxis os 1 g2 (smearAxis os 2 g3 ψ - ψ))) +
             smearTime os g0 (smearAxis os 0 g1 (smearAxis os 1 g2 ψ - ψ)) +
             smearTime os g0 (smearAxis os 0 g1 ψ - ψ))
            (smearTime os g0 ψ - ψ),
            norm_add_le
              (smearTime os g0 (smearAxis os 0 g1 (smearAxis os 1 g2 (smearAxis os 2 g3 ψ - ψ))) +
               smearTime os g0 (smearAxis os 0 g1 (smearAxis os 1 g2 ψ - ψ)))
              (smearTime os g0 (smearAxis os 0 g1 ψ - ψ)),
            norm_add_le
              (smearTime os g0 (smearAxis os 0 g1 (smearAxis os 1 g2 (smearAxis os 2 g3 ψ - ψ))))
              (smearTime os g0 (smearAxis os 0 g1 (smearAxis os 1 g2 ψ - ψ)))]
    _ < r := by linarith

/-- **Track 3 Part B Capstone**: Separable `.localCurv` Hilbert space `GNSLocalHilbert os`
    with unitary strongly continuous spatial translation group `U(a)` and three commuting
    symmetric momentum generators `P₁, P₂, P₃` on a dense invariant joint core commuting
    with `H_loc` (which itself retains the clustering gap and `Curv.tr_F_sq` finite-mass witness). -/
theorem track3_partB_spatial_separable_summary
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    TopologicalSpace.SeparableSpace (GNSLocalHilbert os) ∧
    (∀ ψ : GNSLocalHilbert os, Continuous (fun a : Fin 3 → ℝ => gnsLocalSpatialTrans os a ψ)) ∧
    (∀ a : Fin 3 → ℝ, gnsLocalSpatialTrans os a (gnsLocalVacuum os) = gnsLocalVacuum os) ∧
    (∀ (a : Fin 3 → ℝ) (t : ℝ) (ht : 0 ≤ t) (ψ : GNSLocalHilbert os),
      gnsLocalSpatialTrans os a (gnsLocalSemigroup os t ht ψ) =
        gnsLocalSemigroup os t ht (gnsLocalSpatialTrans os a ψ)) ∧
    Dense (gnsJointCoreDom os : Set (GNSLocalHilbert os)) ∧
    (∀ (k : Fin 3) (φ ψ : gnsMomentumDom os k),
      inner ℂ (gnsMomentum os k φ) ψ.1 = inner ℂ φ.1 (gnsMomentum os k ψ)) ∧
    (∀ (k : Fin 3), gnsMomentum os k ⟨gnsLocalVacuum os, gnsLocalVacuum_mem_momentumDom os k⟩ = 0) ∧
    (∀ (j k : Fin 3) (φ : gnsJointCoreDom os),
      gnsMomentum os j ⟨gnsMomentum os k ⟨φ.1, gnsJointCoreDom_le_momentumDom os k φ.2⟩,
        gnsJointCoreDom_le_momentumDom os j (gnsJointCoreDom_P_mem os k φ)⟩ =
      gnsMomentum os k ⟨gnsMomentum os j ⟨φ.1, gnsJointCoreDom_le_momentumDom os j φ.2⟩,
        gnsJointCoreDom_le_momentumDom os k (gnsJointCoreDom_P_mem os j φ)⟩) ∧
    (∀ (k : Fin 3) (φ : gnsJointCoreDom os),
      gnsLocalHamiltonian os ⟨gnsMomentum os k ⟨φ.1, gnsJointCoreDom_le_momentumDom os k φ.2⟩,
        gnsJointCoreDom_le_hamiltonianDom os (gnsJointCoreDom_P_mem os k φ)⟩ =
      gnsMomentum os k ⟨gnsLocalHamiltonian os ⟨φ.1, gnsJointCoreDom_le_hamiltonianDom os φ.2⟩,
        gnsJointCoreDom_le_momentumDom os k (gnsJointCoreDom_H_mem os φ)⟩) :=
  ⟨gnsLocalHilbert_separableSpace os,
   gnsLocalSpatialTrans_continuous os,
   gnsLocalSpatialTrans_vacuum os,
   gnsLocalSpatialTrans_comm_semigroup os,
   gnsJointCoreDom_dense os,
   gnsMomentum_symmetric os,
   gnsMomentum_vacuum os,
   gnsMomentum_comm_on_core os,
   gnsHamiltonian_comm_momentum_on_core os⟩

end YangMills.Track3Spatial
