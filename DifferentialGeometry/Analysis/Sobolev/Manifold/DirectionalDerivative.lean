module

public import Mathlib.Analysis.Normed.Operator.Extend
public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletH1Compl
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

@[expose] public section

open DifferentialGeometry.SmoothRiemannianMetric (abs_metric_inner_le_sqrt_metric_quadratic)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev

open DifferentialGeometry.Analysis.Elliptic.WithBoundary
open DifferentialGeometry.Analysis.Elliptic.WithBoundary

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

abbrev halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

private local instance : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
private local instance : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [T2Space M] [CompactSpace M]

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Operator.WithBoundary
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

noncomputable def directionalDerivativeSmoothScalar
    (q : SmoothRiemannianMetric (halfSpaceModel n) M)
    (Y : Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (halfSpaceModel n) : M → Type _)⟯)
    (v : SmoothScalarDirichlet q) : SmoothScalarDirichlet q where
  toFun := fun x : M => q.inner x (Y x)
    ((gradGWithBoundarySection (I := halfSpaceModel n) q v.smooth v.interior_support :
      Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
        (TangentSpace (halfSpaceModel n) : M → Type _)⟯) x)
  smooth := contMDiff_g_inner_of_smooth_sections (I := halfSpaceModel n) q Y
    (gradGWithBoundarySection (I := halfSpaceModel n) q v.smooth v.interior_support)
  interior_support := by
    refine (closure_minimal ?_ (isClosed_tsupport v.toFun)).trans v.interior_support
    intro x hx
    apply support_grad_g_with_boundary_section_subset
      (I := halfSpaceModel n) q v.smooth v.interior_support
    intro hzero
    apply hx
    change q.inner x (Y x)
      ((gradGWithBoundarySection (I := halfSpaceModel n) q
        v.smooth v.interior_support :
        Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
          (TangentSpace (halfSpaceModel n) : M → Type _)⟯) x) = 0
    rw [hzero]
    exact (q.inner x (Y x)).map_zero

omit [T2Space M] [CompactSpace M] in
private lemma directionalDerivativeSmoothScalar_add
    (q : SmoothRiemannianMetric (halfSpaceModel n) M)
    (Y : Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (halfSpaceModel n) : M → Type _)⟯)
    (v w : SmoothScalarDirichlet q) :
    directionalDerivativeSmoothScalar q Y (v + w) =
      directionalDerivativeSmoothScalar q Y v +
        directionalDerivativeSmoothScalar q Y w := by
  apply InteriorSmoothScalar.ext
  funext x
  change q.inner x (Y x)
      ((gradGWithBoundarySection (I := halfSpaceModel n) q
        (v + w).smooth (v + w).interior_support :
        Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
          (TangentSpace (halfSpaceModel n) : M → Type _)⟯) x) = _
  rw [InteriorSmoothScalar.grad_g_with_boundary_section_add_apply]
  exact (q.inner x (Y x)).map_add _ _

omit [T2Space M] [CompactSpace M] in
private lemma directionalDerivativeSmoothScalar_smul
    (q : SmoothRiemannianMetric (halfSpaceModel n) M)
    (Y : Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (halfSpaceModel n) : M → Type _)⟯)
    (c : ℝ) (v : SmoothScalarDirichlet q) :
    directionalDerivativeSmoothScalar q Y (c • v) =
      c • directionalDerivativeSmoothScalar q Y v := by
  apply InteriorSmoothScalar.ext
  funext x
  change q.inner x (Y x)
      ((gradGWithBoundarySection (I := halfSpaceModel n) q
        (c • v).smooth (c • v).interior_support :
        Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
          (TangentSpace (halfSpaceModel n) : M → Type _)⟯) x) = _
  rw [InteriorSmoothScalar.grad_g_with_boundary_section_smul_apply]
  exact (q.inner x (Y x)).map_smul c _

noncomputable def directionalDerivativeSmooth
    (q : SmoothRiemannianMetric (halfSpaceModel n) M)
    (Y : Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (halfSpaceModel n) : M → Type _)⟯)
    (v : SmoothScalarDirichlet q) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := halfSpaceModel n) (M := M) q) :=
  smoothToLpDirichlet q (directionalDerivativeSmoothScalar q Y v)

theorem directionalDerivativeSmooth_coeFn
    (q : SmoothRiemannianMetric (halfSpaceModel n) M)
    (Y : Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (halfSpaceModel n) : M → Type _)⟯)
    (v : SmoothScalarDirichlet q) :
    (directionalDerivativeSmooth q Y v : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := halfSpaceModel n) (M := M) q]
      fun x : M => q.inner x (Y x)
        ((gradGWithBoundarySection (I := halfSpaceModel n) q
          v.smooth v.interior_support :
          Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (halfSpaceModel n) : M → Type _)⟯) x) :=
  MemLp.coeFn_toLp
    (directionalDerivativeSmoothScalar q Y v).memLp_two

noncomputable def directionalDerivativeSmoothLin
    (q : SmoothRiemannianMetric (halfSpaceModel n) M)
    (Y : Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (halfSpaceModel n) : M → Type _)⟯) :
    SmoothScalarDirichlet q →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := halfSpaceModel n) (M := M) q) where
  toFun := directionalDerivativeSmooth q Y
  map_add' v w := by
    unfold directionalDerivativeSmooth
    rw [directionalDerivativeSmoothScalar_add, map_add]
  map_smul' c v := by
    unfold directionalDerivativeSmooth
    rw [directionalDerivativeSmoothScalar_smul, map_smul]
    rfl

omit [T2Space M] in
lemma exists_directionalDerivativeBound
    (q : SmoothRiemannianMetric (halfSpaceModel n) M)
    (Y : Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (halfSpaceModel n) : M → Type _)⟯) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : M, q.inner x (Y x) (Y x) ≤ B := by
  classical
  have hcont : Continuous (fun x : M => q.inner x (Y x) (Y x)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections
      (I := halfSpaceModel n) q Y Y
  obtain ⟨B₀, hB₀⟩ := ((isCompact_univ (X := M)).image hcont).bddAbove
  refine ⟨max B₀ 0, le_max_right _ _, fun x => ?_⟩
  exact (hB₀ ⟨x, mem_univ _, rfl⟩).trans (le_max_left _ _)

noncomputable def directionalDerivativeBound
    (q : SmoothRiemannianMetric (halfSpaceModel n) M)
    (Y : Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (halfSpaceModel n) : M → Type _)⟯) : ℝ :=
  Classical.choose (exists_directionalDerivativeBound q Y)

omit [T2Space M] in
lemma directionalDerivativeBound_nonneg
    (q : SmoothRiemannianMetric (halfSpaceModel n) M)
    (Y : Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (halfSpaceModel n) : M → Type _)⟯) :
    0 ≤ directionalDerivativeBound q Y :=
  (Classical.choose_spec (exists_directionalDerivativeBound q Y)).1

omit [T2Space M] in
lemma inner_Y_self_le_directionalDerivativeBound
    (q : SmoothRiemannianMetric (halfSpaceModel n) M)
    (Y : Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (halfSpaceModel n) : M → Type _)⟯) (x : M) :
    q.inner x (Y x) (Y x) ≤ directionalDerivativeBound q Y :=
  (Classical.choose_spec (exists_directionalDerivativeBound q Y)).2 x

omit [T2Space M] [CompactSpace M] in
private lemma sq_inner_Y_grad_le
    (q : SmoothRiemannianMetric (halfSpaceModel n) M)
    (Y : Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (halfSpaceModel n) : M → Type _)⟯)
    {B : ℝ} (hY : ∀ x : M, q.inner x (Y x) (Y x) ≤ B)
    (v : SmoothScalarDirichlet q) (x : M) :
    (q.inner x (Y x)
      ((gradGWithBoundarySection (I := halfSpaceModel n) q
        v.smooth v.interior_support :
        Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
          (TangentSpace (halfSpaceModel n) : M → Type _)⟯) x)) ^ 2 ≤
      B * q.inner x
        ((gradGWithBoundarySection (I := halfSpaceModel n) q
          v.smooth v.interior_support :
          Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (halfSpaceModel n) : M → Type _)⟯) x)
        ((gradGWithBoundarySection (I := halfSpaceModel n) q
          v.smooth v.interior_support :
          Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (halfSpaceModel n) : M → Type _)⟯) x) := by
  let Z := (gradGWithBoundarySection (I := halfSpaceModel n) q
    v.smooth v.interior_support :
    Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (halfSpaceModel n) : M → Type _)⟯) x
  have hY0 : 0 ≤ q.inner x (Y x) (Y x) :=
    SmoothRiemannianMetric_inner_self_nonneg q x _
  have hZ0 : 0 ≤ q.inner x Z Z :=
    SmoothRiemannianMetric_inner_self_nonneg q x _
  have hcs := abs_metric_inner_le_sqrt_metric_quadratic
    (I := halfSpaceModel n) (M := M) q x (Y x) Z
  have hsq := mul_self_le_mul_self (abs_nonneg _) hcs
  have habs : |q.inner x (Y x) Z| * |q.inner x (Y x) Z| =
      (q.inner x (Y x) Z) ^ 2 := by rw [← sq, sq_abs]
  have hsqrt :
      (Real.sqrt (q.inner x (Y x) (Y x)) * Real.sqrt (q.inner x Z Z)) *
          (Real.sqrt (q.inner x (Y x) (Y x)) * Real.sqrt (q.inner x Z Z)) =
        q.inner x (Y x) (Y x) * q.inner x Z Z := by
    rw [show (Real.sqrt (q.inner x (Y x) (Y x)) * Real.sqrt (q.inner x Z Z)) *
        (Real.sqrt (q.inner x (Y x) (Y x)) * Real.sqrt (q.inner x Z Z)) =
      (Real.sqrt (q.inner x (Y x) (Y x)) *
        Real.sqrt (q.inner x (Y x) (Y x))) *
      (Real.sqrt (q.inner x Z Z) * Real.sqrt (q.inner x Z Z)) by ring]
    rw [Real.mul_self_sqrt hY0, Real.mul_self_sqrt hZ0]
  rw [habs, hsqrt] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_right (hY x) hZ0)

private lemma norm_directionalDerivativeSmooth_sq_le_of_bound
    (q : SmoothRiemannianMetric (halfSpaceModel n) M)
    (Y : Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (halfSpaceModel n) : M → Type _)⟯)
    {B : ℝ} (hB : 0 ≤ B)
    (hY : ∀ x : M, q.inner x (Y x) (Y x) ≤ B)
    (v : SmoothScalarDirichlet q) :
    ‖directionalDerivativeSmooth q Y v‖ ^ 2 ≤ B * ‖v‖ ^ 2 := by
  let μ := riemannianVolumeMeasure (I := halfSpaceModel n) (M := M) q
  let D := directionalDerivativeSmoothScalar q Y v
  change ‖smoothToLpLinInterior q D‖ ^ 2 ≤ B * ‖v‖ ^ 2
  rw [InteriorSmoothScalar.norm_smoothToLp_sq]
  have hgrad :
      (∫ x, q.inner x
          ((gradGWithBoundarySection (I := halfSpaceModel n) q
            v.smooth v.interior_support :
            Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
              (TangentSpace (halfSpaceModel n) : M → Type _)⟯) x)
          ((gradGWithBoundarySection (I := halfSpaceModel n) q
            v.smooth v.interior_support :
            Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
              (TangentSpace (halfSpaceModel n) : M → Type _)⟯) x) ∂μ) ≤ ‖v‖ ^ 2 := by
    rw [InteriorSmoothScalar.norm_sq_eq_inner_self]
    unfold interiorSmoothScalarH1Inner
    linarith [v.integral_mul_self_nonneg]
  have hlhs : Integrable (fun x : M => D.toFun x * D.toFun x) μ :=
    D.integrable_mul D
  have hgrad_int : Integrable (fun x : M => q.inner x
      ((gradGWithBoundarySection (I := halfSpaceModel n) q
        v.smooth v.interior_support :
        Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
          (TangentSpace (halfSpaceModel n) : M → Type _)⟯) x)
      ((gradGWithBoundarySection (I := halfSpaceModel n) q
        v.smooth v.interior_support :
        Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
          (TangentSpace (halfSpaceModel n) : M → Type _)⟯) x)) μ :=
    v.integrable_inner_grad v
  have hmono := integral_mono_ae hlhs (hgrad_int.const_mul B)
    (Filter.Eventually.of_forall fun x => by
      change (q.inner x (Y x)
        ((gradGWithBoundarySection (I := halfSpaceModel n) q
          v.smooth v.interior_support :
          Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (halfSpaceModel n) : M → Type _)⟯) x)) *
        (q.inner x (Y x)
        ((gradGWithBoundarySection (I := halfSpaceModel n) q
          v.smooth v.interior_support :
          Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (halfSpaceModel n) : M → Type _)⟯) x)) ≤ _
      rw [← sq]
      exact sq_inner_Y_grad_le q Y hY v x)
  rw [integral_const_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left hgrad hB)

lemma norm_directionalDerivativeSmooth_le_of_bound
    (q : SmoothRiemannianMetric (halfSpaceModel n) M)
    (Y : Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (halfSpaceModel n) : M → Type _)⟯)
    {B : ℝ} (hB : 0 ≤ B)
    (hY : ∀ x : M, q.inner x (Y x) (Y x) ≤ B)
    (v : SmoothScalarDirichlet q) :
    ‖directionalDerivativeSmooth q Y v‖ ≤ Real.sqrt B * ‖v‖ := by
  apply abs_le_of_sq_le_sq' _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) |>.2
  rw [mul_pow, Real.sq_sqrt hB]
  exact norm_directionalDerivativeSmooth_sq_le_of_bound q Y hB hY v

noncomputable def directionalDerivativeOnSmooth
    (q : SmoothRiemannianMetric (halfSpaceModel n) M)
    (Y : Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (halfSpaceModel n) : M → Type _)⟯) :
    SmoothScalarDirichlet q →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := halfSpaceModel n) (M := M) q) :=
  (directionalDerivativeSmoothLin q Y).mkContinuous
    (Real.sqrt (directionalDerivativeBound q Y))
    (norm_directionalDerivativeSmooth_le_of_bound q Y
      (directionalDerivativeBound_nonneg q Y)
      (inner_Y_self_le_directionalDerivativeBound q Y))

noncomputable def directionalDerivativeCLM
    (q : SmoothRiemannianMetric (halfSpaceModel n) M)
    (Y : Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (halfSpaceModel n) : M → Type _)⟯) :
    H1ComplDirichlet q →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := halfSpaceModel n) (M := M) q) :=
  ContinuousLinearMap.extend (directionalDerivativeOnSmooth q Y)
    (UniformSpace.Completion.toComplL :
      SmoothScalarDirichlet q →L[ℝ] H1ComplDirichlet q)

theorem directionalDerivativeCLM_smoothToH1ComplDirichlet
    (q : SmoothRiemannianMetric (halfSpaceModel n) M)
    (Y : Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (halfSpaceModel n) : M → Type _)⟯)
    (v : SmoothScalarDirichlet q) :
    directionalDerivativeCLM q Y
        (smoothToH1ComplDirichlet q v) =
      directionalDerivativeSmooth q Y v := by
  unfold directionalDerivativeCLM
  exact ContinuousLinearMap.extend_eq
    (directionalDerivativeOnSmooth q Y)
    (denseRange_smoothToH1ComplDirichlet q)
    (UniformSpace.Completion.isUniformInducing_coe (SmoothScalarDirichlet q)) v

theorem norm_directionalDerivativeCLM_le
    (q : SmoothRiemannianMetric (halfSpaceModel n) M)
    (Y : Cₛ^∞⟮halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (halfSpaceModel n) : M → Type _)⟯)
    {B : ℝ} (hB : 0 ≤ B)
    (hY : ∀ x : M, q.inner x (Y x) (Y x) ≤ B) :
    ‖directionalDerivativeCLM q Y‖ ≤ Real.sqrt B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro u
  refine (denseRange_smoothToH1ComplDirichlet q).induction_on u
    (isClosed_le (directionalDerivativeCLM q Y).continuous.norm
      (continuous_const.mul continuous_norm)) ?_
  intro v
  rw [directionalDerivativeCLM_smoothToH1ComplDirichlet]
  have hnorm : ‖smoothToH1ComplDirichlet q v‖ = ‖v‖ := by
    change ‖(v : UniformSpace.Completion (SmoothScalarDirichlet q))‖ = ‖v‖
    exact UniformSpace.Completion.norm_coe v
  rw [hnorm]
  exact norm_directionalDerivativeSmooth_le_of_bound q Y hB hY v

end Sobolev
end Analysis
end DifferentialGeometry

end
