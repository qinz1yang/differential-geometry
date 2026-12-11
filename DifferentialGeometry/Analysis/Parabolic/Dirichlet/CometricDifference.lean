module

public import DifferentialGeometry.Analysis.FunctionalAnalysis.DenseExtension
public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletForms
public import DifferentialGeometry.Analysis.Integration.L2.Basic
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.CompactIntegral
public import DifferentialGeometry.Analysis.Sobolev.DirichletHs.EnergyDuality
public import DifferentialGeometry.Geometry.Connection.DivergenceCovariantTrace
public import DifferentialGeometry.Geometry.Operator.Divergence
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.MetricComparisonGradient
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Elliptic.WithBoundary
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev.DirichletHs
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

abbrev CometricDifference.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local instance CometricDifference.h1ComplDirichletBilinearSeminormed
    {q : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M} :
    SeminormedAddCommGroup
      (H1ComplDirichlet q →L[ℝ] H1ComplDirichlet q →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toSeminormedAddCommGroup ℝ ℝ
    (H1ComplDirichlet q) (H1ComplDirichlet q →L[ℝ] ℝ)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (RingHom.id ℝ) inferInstance

omit [T2Space M] [CompactSpace M] in
private lemma metricComparisonEndomorphism_gradFun
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    (f : M → ℝ) (x : M) :
    metricComparisonEndomorphism (I := CometricDifference.halfSpaceModel n) q h x
        (gradFun (I := CometricDifference.halfSpaceModel n) q f x) =
      gradFun (I := CometricDifference.halfSpaceModel n) h f x := by
  exact DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.metricComparisonEndomorphism_gradFun q h f x

omit [T2Space M] [CompactSpace M] in
private lemma dirichletCometricDifferenceForm_integrand
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    (u v : SmoothScalarDirichlet q) (x : M) :
    h.inner x (gradFun (I := CometricDifference.halfSpaceModel n) h u.toFun x)
          (gradFun (I := CometricDifference.halfSpaceModel n) h v.toFun x) -
        q.inner x (gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x)
          (gradFun (I := CometricDifference.halfSpaceModel n) q v.toFun x) =
      q.inner x
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := CometricDifference.halfSpaceModel n) q h x
          (gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x))
        (gradFun (I := CometricDifference.halfSpaceModel n) q v.toFun x) := by
  rw [← DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.metricComparisonEndomorphism_gradFun q h u.toFun x,
    ← DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.metricComparisonEndomorphism_gradFun q h v.toFun x]
  rw [h.symm x
    (metricComparisonEndomorphism (I := CometricDifference.halfSpaceModel n) q h x
      (gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x))
    (metricComparisonEndomorphism (I := CometricDifference.halfSpaceModel n) q h x
      (gradFun (I := CometricDifference.halfSpaceModel n) q v.toFun x))]
  rw [metricComparisonEndomorphism_apply, inverseMetricSharpFib_inner,
    cotangentToDualLinear_apply, DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM]
  rw [q.symm x
    (gradFun (I := CometricDifference.halfSpaceModel n) q v.toFun x)
    (metricComparisonEndomorphism (I := CometricDifference.halfSpaceModel n) q h x
      (gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x))]
  rw [metricComparisonEndomorphism_eq_diff_add_id, map_add, add_apply]
  ring

def dirichletCometricDifferenceForm
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    (u v : SmoothScalarDirichlet q) : ℝ :=
  ∫ x, q.inner x
      (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := CometricDifference.halfSpaceModel n) q h x
        (gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x))
      (gradFun (I := CometricDifference.halfSpaceModel n) q v.toFun x)
    ∂(riemannianVolumeMeasure (I := CometricDifference.halfSpaceModel n) (M := M) q)

private lemma dirichletCometricDifferenceForm_integrable
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    (u v : SmoothScalarDirichlet q) :
    Integrable (fun x => q.inner x
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := CometricDifference.halfSpaceModel n) q h x
          (gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x))
        (gradFun (I := CometricDifference.halfSpaceModel n) q v.toFun x))
      (riemannianVolumeMeasure (I := CometricDifference.halfSpaceModel n) (M := M) q) := by
  let uqh := DifferentialGeometry.Geometry.Operator.WithBoundary.gradGWithBoundarySection
    (I := CometricDifference.halfSpaceModel n) h u.smooth u.interior_support
  let vqh := DifferentialGeometry.Geometry.Operator.WithBoundary.gradGWithBoundarySection
    (I := CometricDifference.halfSpaceModel n) h v.smooth v.interior_support
  let uqq := DifferentialGeometry.Geometry.Operator.WithBoundary.gradGWithBoundarySection
    (I := CometricDifference.halfSpaceModel n) q u.smooth u.interior_support
  let vqq := DifferentialGeometry.Geometry.Operator.WithBoundary.gradGWithBoundarySection
    (I := CometricDifference.halfSpaceModel n) q v.smooth v.interior_support
  have hcont : Continuous (fun x : M => h.inner x (uqh x) (vqh x) -
      q.inner x (uqq x) (vqq x)) :=
    (TangentBundle.continuous_g_inner_of_smooth_sections
      (I := CometricDifference.halfSpaceModel n) h uqh vqh).sub
      (TangentBundle.continuous_g_inner_of_smooth_sections
        (I := CometricDifference.halfSpaceModel n) q uqq vqq)
  have hcont' : Continuous (fun x : M =>
      h.inner x (gradFun (I := CometricDifference.halfSpaceModel n) h u.toFun x)
          (gradFun (I := CometricDifference.halfSpaceModel n) h v.toFun x) -
        q.inner x (gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x)
          (gradFun (I := CometricDifference.halfSpaceModel n) q v.toFun x)) := by
    simpa only [uqh, vqh, uqq, vqq,
      DifferentialGeometry.Geometry.Operator.WithBoundary.grad_g_with_boundary_section_apply] using
      hcont
  let _ : IsFiniteMeasure
      (riemannianVolumeMeasure (I := CometricDifference.halfSpaceModel n) (M := M) q) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := CometricDifference.halfSpaceModel n) (M := M) q
  have hint : Integrable (fun x : M =>
      h.inner x (gradFun (I := CometricDifference.halfSpaceModel n) h u.toFun x)
          (gradFun (I := CometricDifference.halfSpaceModel n) h v.toFun x) -
        q.inner x (gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x)
          (gradFun (I := CometricDifference.halfSpaceModel n) q v.toFun x))
      (riemannianVolumeMeasure (I := CometricDifference.halfSpaceModel n) (M := M) q) :=
    hcont'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine hint.congr (Filter.Eventually.of_forall fun x => ?_)
  exact dirichletCometricDifferenceForm_integrand q h u v x

theorem dirichletCometricDifferenceForm_time_cont
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn
      (I := CometricDifference.halfSpaceModel n) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn
      (I := CometricDifference.halfSpaceModel n) (M := M) D G.metric)
    (q : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    {K : Set ℝ} (hK : IsCompact K) (hKreg : K ⊆ D.regular)
    (u v : SmoothScalarDirichlet q) :
    ContinuousOn
      (fun t => dirichletCometricDifferenceForm q (G.metric t) u v) K := by
  let μ := riemannianVolumeMeasure (I := CometricDifference.halfSpaceModel n) (M := M) q
  let _ : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := CometricDifference.halfSpaceModel n) (M := M) q
  let c : ℝ := ∫ x, q.inner x
    (gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x)
    (gradFun (I := CometricDifference.halfSpaceModel n) q v.toFun x) ∂μ
  have hmove : ContinuousOn
      (fun t : ℝ => ∫ x, (G.metric t).inner x
        (gradFun (I := CometricDifference.halfSpaceModel n) (G.metric t) u.toFun x)
        (gradFun (I := CometricDifference.halfSpaceModel n) (G.metric t) v.toFun x) ∂μ) K :=
    Integration.Measure.Parametric.integral_contOn_compact μ
      (fun t x => (G.metric t).inner x
        (gradFun (I := CometricDifference.halfSpaceModel n) (G.metric t) u.toFun x)
        (gradFun (I := CometricDifference.halfSpaceModel n) (G.metric t) v.toFun x)) hK
      (DifferentialGeometry.Geometry.Operator.WithBoundary.gradient_inner_continuousOn_of_tsupport_subset_interior
        hG hKreg u.smooth v.smooth u.interior_support)
  have heq (t : ℝ) :
      dirichletCometricDifferenceForm q (G.metric t) u v =
        (∫ x, (G.metric t).inner x
          (gradFun (I := CometricDifference.halfSpaceModel n) (G.metric t) u.toFun x)
          (gradFun (I := CometricDifference.halfSpaceModel n) (G.metric t) v.toFun x) ∂μ) - c := by
    have hmoveInt : Integrable (fun x : M => (G.metric t).inner x
        (gradFun (I := CometricDifference.halfSpaceModel n) (G.metric t) u.toFun x)
        (gradFun (I := CometricDifference.halfSpaceModel n) (G.metric t) v.toFun x)) μ :=
      (DifferentialGeometry.Geometry.Operator.WithBoundary.continuous_g_inner_gradFun_gradFun
        (G.metric t) u.smooth v.smooth).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hqInt : Integrable (fun x : M => q.inner x
        (gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x)
        (gradFun (I := CometricDifference.halfSpaceModel n) q v.toFun x)) μ :=
      (DifferentialGeometry.Geometry.Operator.WithBoundary.continuous_g_inner_gradFun_gradFun
        q u.smooth v.smooth).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    unfold dirichletCometricDifferenceForm
    change (∫ x, q.inner x
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := CometricDifference.halfSpaceModel n) q (G.metric t) x
          (gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x))
        (gradFun (I := CometricDifference.halfSpaceModel n) q v.toFun x) ∂μ) = _
    rw [show c = ∫ x, q.inner x
      (gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x)
      (gradFun (I := CometricDifference.halfSpaceModel n) q v.toFun x) ∂μ from rfl]
    rw [← integral_sub hmoveInt hqInt]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact (dirichletCometricDifferenceForm_integrand q (G.metric t) u v x).symm
  refine (hmove.sub (continuousOn_const : ContinuousOn (fun _ : ℝ => c) K)).congr ?_
  intro t _
  exact heq t

theorem dirichletCometricDifferenceForm_add_left
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    (u₁ u₂ v : SmoothScalarDirichlet q) :
    dirichletCometricDifferenceForm q h (u₁ + u₂) v =
      dirichletCometricDifferenceForm q h u₁ v +
        dirichletCometricDifferenceForm q h u₂ v := by
  unfold dirichletCometricDifferenceForm
  have hgrad : ∀ x : M,
      gradFun (I := CometricDifference.halfSpaceModel n) q (u₁ + u₂).toFun x =
        gradFun (I := CometricDifference.halfSpaceModel n) q u₁.toFun x +
          gradFun (I := CometricDifference.halfSpaceModel n) q u₂.toFun x := by
    intro x
    exact DifferentialGeometry.Geometry.Connection.gradFun_add (I := CometricDifference.halfSpaceModel n) q
      (u₁.smooth.mdifferentiable (by simp) x)
      (u₂.smooth.mdifferentiable (by simp) x)
  simp_rw [hgrad, map_add, add_apply]
  exact integral_add (dirichletCometricDifferenceForm_integrable q h u₁ v)
    (dirichletCometricDifferenceForm_integrable q h u₂ v)

theorem dirichletCometricDifferenceForm_smul_left
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    (c : ℝ) (u v : SmoothScalarDirichlet q) :
    dirichletCometricDifferenceForm q h (c • u) v =
      c * dirichletCometricDifferenceForm q h u v := by
  unfold dirichletCometricDifferenceForm
  have hgrad : ∀ x : M,
      gradFun (I := CometricDifference.halfSpaceModel n) q (c • u).toFun x =
        c • gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x := by
    intro x
    change gradFun (I := CometricDifference.halfSpaceModel n) q (c • u.toFun) x =
      c • gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x
    exact DifferentialGeometry.Geometry.Operator.gradFun_const_smul (I := CometricDifference.halfSpaceModel n) q c
      (u.smooth.mdifferentiable (by simp) x)
  simp_rw [hgrad, map_smul]
  exact integral_const_mul c _

theorem dirichletCometricDifferenceForm_symm
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    (u v : SmoothScalarDirichlet q) :
    dirichletCometricDifferenceForm q h u v =
      dirichletCometricDifferenceForm q h v u := by
  unfold dirichletCometricDifferenceForm
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change q.inner x
      (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := CometricDifference.halfSpaceModel n) q h x
        (gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x))
      (gradFun (I := CometricDifference.halfSpaceModel n) q v.toFun x) =
    q.inner x
      (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := CometricDifference.halfSpaceModel n) q h x
        (gradFun (I := CometricDifference.halfSpaceModel n) q v.toFun x))
      (gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x)
  rw [DifferentialGeometry.Geometry.Metric.metricComparisonDifferenceEndomorphism_g0_self_adjoint
    (I := CometricDifference.halfSpaceModel n) q h x
    (gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x)
    (gradFun (I := CometricDifference.halfSpaceModel n) q v.toFun x)]
  exact q.symm x _ _

theorem dirichletCometricDifferenceForm_add_right
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    (u v₁ v₂ : SmoothScalarDirichlet q) :
    dirichletCometricDifferenceForm q h u (v₁ + v₂) =
      dirichletCometricDifferenceForm q h u v₁ +
        dirichletCometricDifferenceForm q h u v₂ := by
  rw [dirichletCometricDifferenceForm_symm,
    dirichletCometricDifferenceForm_add_left,
    dirichletCometricDifferenceForm_symm q h v₁ u,
    dirichletCometricDifferenceForm_symm q h v₂ u]

theorem dirichletCometricDifferenceForm_smul_right
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    (c : ℝ) (u v : SmoothScalarDirichlet q) :
    dirichletCometricDifferenceForm q h u (c • v) =
      c * dirichletCometricDifferenceForm q h u v := by
  rw [dirichletCometricDifferenceForm_symm,
    dirichletCometricDifferenceForm_smul_left,
    dirichletCometricDifferenceForm_symm q h v u]

private def dirichletCometricDifferenceFormRoot
    (q : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    (u : SmoothScalarDirichlet q) (x : M) : ℝ :=
  Real.sqrt (q.inner x
    (gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x)
    (gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x))

private lemma dirichletCometricDifferenceFormRoot_memLp
    (q : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    (u : SmoothScalarDirichlet q) :
    MemLp (dirichletCometricDifferenceFormRoot q u) 2
      (riemannianVolumeMeasure (I := CometricDifference.halfSpaceModel n) (M := M) q) := by
  have hcont : Continuous (dirichletCometricDifferenceFormRoot q u) :=
    Real.continuous_sqrt.comp
      (DifferentialGeometry.Geometry.Operator.WithBoundary.continuous_g_inner_gradFun_gradFun
        q u.smooth u.smooth)
  let _ : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (I := CometricDifference.halfSpaceModel n) (M := M) q) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts
      (I := CometricDifference.halfSpaceModel n) (M := M) q
  exact hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [T2Space M] [CompactSpace M] in
private lemma dirichletCometricDifferenceFormRoot_sq
    (q : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    (u : SmoothScalarDirichlet q) (x : M) :
    dirichletCometricDifferenceFormRoot q u x ^ 2 = q.inner x
      (gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x)
      (gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x) := by
  apply Real.sq_sqrt
  exact WithBoundary.SmoothRiemannianMetric_inner_self_nonneg q x _

private lemma eLpNorm_two_toReal_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  let U := hf.toLp f
  have hinner := real_inner_self_eq_norm_sq U
  rw [MeasureTheory.L2.inner_def (𝕜 := ℝ)] at hinner
  have hae : (fun x : α =>
      @inner ℝ _ _ ((U : Lp ℝ 2 μ) x) ((U : Lp ℝ 2 μ) x)) =ᵐ[μ]
      (fun x => f x ^ 2) := by
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, Real.inner_apply, pow_two]
  rw [integral_congr_ae hae,
    show ‖U‖ = (eLpNorm f 2 μ).toReal from Lp.norm_toLp _ hf] at hinner
  exact hinner.symm

private lemma dirichletCometricDifferenceFormRoot_eLpNorm_toReal_le_norm
    (q : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    (u : SmoothScalarDirichlet q) :
    (eLpNorm (dirichletCometricDifferenceFormRoot q u) 2
      (riemannianVolumeMeasure (I := CometricDifference.halfSpaceModel n) (M := M) q)).toReal ≤ ‖u‖ := by
  have hsq : (eLpNorm (dirichletCometricDifferenceFormRoot q u) 2
      (riemannianVolumeMeasure (I := CometricDifference.halfSpaceModel n) (M := M) q)).toReal ^ 2 =
      dirichletEnergy q u u :=
    (eLpNorm_two_toReal_sq (dirichletCometricDifferenceFormRoot_memLp q u)).trans
      (integral_congr_ae
        (Filter.Eventually.of_forall (dirichletCometricDifferenceFormRoot_sq q u)))
  have henergy : dirichletEnergy q u u ≤ ‖u‖ ^ 2 :=
    (le_add_of_nonneg_left (dirichletMass_self_nonneg q u)).trans_eq
      u.norm_sq_eq_inner_self.symm
  exact (abs_le_of_sq_le_sq' (hsq.trans_le henergy) (norm_nonneg u)).2

private lemma abs_integral_le_of_memLp_two
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F f g : α → ℝ} {k U V : ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hk : 0 ≤ k)
    (hF : ∀ x, |F x| ≤ k * (f x * g x))
    (hfU : (eLpNorm f 2 μ).toReal ≤ U)
    (hgV : (eLpNorm g 2 μ).toReal ≤ V) (hU : 0 ≤ U) :
    |∫ x, F x ∂μ| ≤ k * U * V := by
  have hprod : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  calc
    |∫ x, F x ∂μ| ≤ ∫ x, |F x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, k * (f x * g x) ∂μ :=
      integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (hprod.const_mul k) (Filter.Eventually.of_forall hF)
    _ = k * ∫ x, f x * g x ∂μ := integral_const_mul k _
    _ ≤ k * ((eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal) :=
      mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans
          (DifferentialGeometry.Analysis.Integration.L2.abs_integral_mul_le_eLpNorm_two hf hg)) hk
    _ ≤ k * (U * V) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hfU hgV ENNReal.toReal_nonneg hU) hk
    _ = k * U * V := (mul_assoc _ _ _).symm

theorem abs_dirichletCometricDifferenceForm_le_norm
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    {delta : ℝ} (hdelta_lt : delta < 1) (hdelta_nn : 0 ≤ delta)
    (hdelta : metricCauchySchwarzBound (I := CometricDifference.halfSpaceModel n) q
      (fun x => h.inner x - q.inner x) delta)
    (u v : SmoothScalarDirichlet q) :
    |dirichletCometricDifferenceForm q h u v| ≤
      (delta / (1 - delta)) * ‖u‖ * ‖v‖ := by
  refine abs_integral_le_of_memLp_two
    (dirichletCometricDifferenceFormRoot_memLp q u)
    (dirichletCometricDifferenceFormRoot_memLp q v)
    (div_nonneg hdelta_nn (sub_nonneg.mpr hdelta_lt.le)) ?_
    (dirichletCometricDifferenceFormRoot_eLpNorm_toReal_le_norm q u)
    (dirichletCometricDifferenceFormRoot_eLpNorm_toReal_le_norm q v) (norm_nonneg u)
  intro x
  have htie : ∀ (y : M) (a b : TangentSpace (CometricDifference.halfSpaceModel n) y),
      h.inner y a b = q.inner y a b + (h.inner y - q.inner y) a b := by
    intro y a b
    exact ((add_comm (q.inner y a b) (h.inner y a b - q.inner y a b)).trans
      (sub_add_cancel (h.inner y a b) (q.inner y a b))).symm
  exact DifferentialGeometry.Geometry.Metric.abs_inner_metricComparisonDifferenceEndomorphism_le
      q h (fun y => h.inner y - q.inner y) htie
      hdelta_lt hdelta_nn hdelta x
      (gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x)
      (gradFun (I := CometricDifference.halfSpaceModel n) q v.toFun x)

noncomputable def dirichletCometricDifferenceFormSmooth
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    {delta : ℝ} (hdelta_lt : delta < 1) (hdelta_nn : 0 ≤ delta)
    (hdelta : metricCauchySchwarzBound (I := CometricDifference.halfSpaceModel n) q
      (fun x => h.inner x - q.inner x) delta) :
    SmoothScalarDirichlet q →L[ℝ] SmoothScalarDirichlet q →L[ℝ] ℝ := by
  refine LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (dirichletCometricDifferenceForm q h)
      (dirichletCometricDifferenceForm_add_left q h)
      (dirichletCometricDifferenceForm_smul_left q h)
      (dirichletCometricDifferenceForm_add_right q h)
      (dirichletCometricDifferenceForm_smul_right q h))
    (delta / (1 - delta)) ?_
  intro u v
  rw [Real.norm_eq_abs]
  exact abs_dirichletCometricDifferenceForm_le_norm q h
    hdelta_lt hdelta_nn hdelta u v

theorem dirichletCometricDifferenceFormSmooth_apply
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    {delta : ℝ} (hdelta_lt : delta < 1) (hdelta_nn : 0 ≤ delta)
    (hdelta : metricCauchySchwarzBound (I := CometricDifference.halfSpaceModel n) q
      (fun x => h.inner x - q.inner x) delta)
    (u v : SmoothScalarDirichlet q) :
    dirichletCometricDifferenceFormSmooth q h hdelta_lt hdelta_nn hdelta u v =
      dirichletCometricDifferenceForm q h u v := rfl

theorem norm_dirichletCometricDifferenceFormSmooth_le
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    {delta : ℝ} (hdelta_lt : delta < 1) (hdelta_nn : 0 ≤ delta)
    (hdelta : metricCauchySchwarzBound (I := CometricDifference.halfSpaceModel n) q
      (fun x => h.inner x - q.inner x) delta) :
    ‖dirichletCometricDifferenceFormSmooth q h hdelta_lt hdelta_nn hdelta‖ ≤
      delta / (1 - delta) := by
  apply LinearMap.mkContinuous₂_norm_le
  exact div_nonneg hdelta_nn (by linarith)

noncomputable def dirichletCometricDifferenceFormCompl
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    {delta : ℝ} (hdelta_lt : delta < 1) (hdelta_nn : 0 ≤ delta)
    (hdelta : metricCauchySchwarzBound (I := CometricDifference.halfSpaceModel n) q
      (fun x => h.inner x - q.inner x) delta) :
    H1ComplDirichlet q →L[ℝ] H1ComplDirichlet q →L[ℝ] ℝ :=
  DifferentialGeometry.Analysis.bilinearFromCompletion
    (dirichletCometricDifferenceFormSmooth q h hdelta_lt hdelta_nn hdelta)

theorem dirichletCometricDifferenceFormCompl_apply_smooth
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    {delta : ℝ} (hdelta_lt : delta < 1) (hdelta_nn : 0 ≤ delta)
    (hdelta : metricCauchySchwarzBound (I := CometricDifference.halfSpaceModel n) q
      (fun x => h.inner x - q.inner x) delta)
    (u v : SmoothScalarDirichlet q) :
    dirichletCometricDifferenceFormCompl q h hdelta_lt hdelta_nn hdelta
        (smoothToH1ComplDirichlet q u) (smoothToH1ComplDirichlet q v) =
      dirichletCometricDifferenceForm q h u v := by
  change DifferentialGeometry.Analysis.bilinearFromCompletion
      (dirichletCometricDifferenceFormSmooth q h hdelta_lt hdelta_nn hdelta)
      (u : UniformSpace.Completion (SmoothScalarDirichlet q))
      (v : UniformSpace.Completion (SmoothScalarDirichlet q)) = _
  rw [DifferentialGeometry.Analysis.bilinearFromCompletion_apply_coe,
    dirichletCometricDifferenceFormSmooth_apply]

theorem norm_dirichletCometricDifferenceFormCompl_le
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    {delta : ℝ} (hdelta_lt : delta < 1) (hdelta_nn : 0 ≤ delta)
    (hdelta : metricCauchySchwarzBound (I := CometricDifference.halfSpaceModel n) q
      (fun x => h.inner x - q.inner x) delta) :
    ‖dirichletCometricDifferenceFormCompl q h hdelta_lt hdelta_nn hdelta‖ ≤
      delta / (1 - delta) := by
  rw [dirichletCometricDifferenceFormCompl]
  apply DifferentialGeometry.Analysis.norm_bilinearFromCompletion_le
  · exact div_nonneg hdelta_nn (by linarith)
  · intro u v
    rw [dirichletCometricDifferenceFormSmooth_apply, Real.norm_eq_abs]
    exact abs_dirichletCometricDifferenceForm_le_norm q h
      hdelta_lt hdelta_nn hdelta u v

noncomputable def dirichletCometricDifferenceLaplacian
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    {delta : ℝ} (hdelta_lt : delta < 1) (hdelta_nn : 0 ≤ delta)
    (hdelta : metricCauchySchwarzBound (I := CometricDifference.halfSpaceModel n) q
      (fun x => h.inner x - q.inner x) delta) :
    Sobolev.DirichletHs q 1 →L[ℝ] Sobolev.DirichletHs q (-1) :=
  dirichletBilinearFormToHs q
    (-dirichletCometricDifferenceFormCompl q h hdelta_lt hdelta_nn hdelta)

@[simp] theorem dirichletCometricDifferenceLaplacian_apply
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    {delta : ℝ} (hdelta_lt : delta < 1) (hdelta_nn : 0 ≤ delta)
    (hdelta : metricCauchySchwarzBound (I := CometricDifference.halfSpaceModel n) q
      (fun x => h.inner x - q.inner x) delta)
    (u : Sobolev.DirichletHs q 1) :
    dirichletCometricDifferenceLaplacian q h hdelta_lt hdelta_nn hdelta u =
      (dirichletHsNegOneEquivH1Dual q).symm
        (-dirichletCometricDifferenceFormCompl q h hdelta_lt hdelta_nn hdelta
          (dirichletHsOneEquivH1Compl q u)) := rfl

theorem dirichletHsNegOneEquivH1Dual_cometricDifferenceLaplacian
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    {delta : ℝ} (hdelta_lt : delta < 1) (hdelta_nn : 0 ≤ delta)
    (hdelta : metricCauchySchwarzBound (I := CometricDifference.halfSpaceModel n) q
      (fun x => h.inner x - q.inner x) delta)
    (u : Sobolev.DirichletHs q 1) :
    dirichletHsNegOneEquivH1Dual q
        (dirichletCometricDifferenceLaplacian q h
          hdelta_lt hdelta_nn hdelta u) =
      -dirichletCometricDifferenceFormCompl q h hdelta_lt hdelta_nn hdelta
        (dirichletHsOneEquivH1Compl q u) := by
  exact dirichletHsNegOneEquivH1Dual_bilinearFormToHs q
    (-dirichletCometricDifferenceFormCompl q h hdelta_lt hdelta_nn hdelta) u

theorem norm_dirichletCometricDifferenceLaplacian_le
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    {delta : ℝ} (hdelta_lt : delta < 1) (hdelta_nn : 0 ≤ delta)
    (hdelta : metricCauchySchwarzBound (I := CometricDifference.halfSpaceModel n) q
      (fun x => h.inner x - q.inner x) delta) :
    ‖dirichletCometricDifferenceLaplacian q h hdelta_lt hdelta_nn hdelta‖ ≤
      delta / (1 - delta) := by
  calc
    ‖dirichletCometricDifferenceLaplacian q h hdelta_lt hdelta_nn hdelta‖ ≤
        ‖-dirichletCometricDifferenceFormCompl q h hdelta_lt hdelta_nn hdelta‖ := by
      exact dirichletBilinearFormToHs_norm_le q
        (-dirichletCometricDifferenceFormCompl q h hdelta_lt hdelta_nn hdelta)
    _ = ‖dirichletCometricDifferenceFormCompl q h hdelta_lt hdelta_nn hdelta‖ :=
      norm_neg _
    _ ≤ delta / (1 - delta) :=
      norm_dirichletCometricDifferenceFormCompl_le q h
        hdelta_lt hdelta_nn hdelta

theorem dirichletCometricDifferenceForm_eq_neg_integral_divergence
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    (u v : SmoothScalarDirichlet q) :
    dirichletCometricDifferenceForm q h u v =
      -∫ x, u.toFun x * divergence (I := CometricDifference.halfSpaceModel n)
        (leviCivitaConnection (I := CometricDifference.halfSpaceModel n) q)
        (WithBoundary.gradGWithBoundarySection (I := CometricDifference.halfSpaceModel n) h v.smooth v.interior_support -
          WithBoundary.gradGWithBoundarySection (I := CometricDifference.halfSpaceModel n) q v.smooth v.interior_support) x
        ∂riemannianVolumeMeasure (I := CometricDifference.halfSpaceModel n) (M := M) q := by
  let X := WithBoundary.gradGWithBoundarySection (I := CometricDifference.halfSpaceModel n) h v.smooth v.interior_support -
    WithBoundary.gradGWithBoundarySection (I := CometricDifference.halfSpaceModel n) q v.smooth v.interior_support
  have haction (x : M) :
      q.inner x
          (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := CometricDifference.halfSpaceModel n) q h x
            (gradFun (I := CometricDifference.halfSpaceModel n) q v.toFun x))
          (gradFun (I := CometricDifference.halfSpaceModel n) q u.toFun x) =
        DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction
          (I := CometricDifference.halfSpaceModel n) X u.toFun x := by
    rw [WithBoundary.tangentSectionAction_grad_g_with_boundary_eq_inner (I := CometricDifference.halfSpaceModel n) q X x]
    have hgrad : DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := CometricDifference.halfSpaceModel n) q h x
        (gradFun (I := CometricDifference.halfSpaceModel n) q v.toFun x) =
        gradFun (I := CometricDifference.halfSpaceModel n) h v.toFun x - gradFun (I := CometricDifference.halfSpaceModel n) q v.toFun x := by
      have he := DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.metricComparisonEndomorphism_gradFun q h v.toFun x
      rw [metricComparisonEndomorphism_eq_diff_add_id] at he
      exact eq_sub_of_add_eq he
    rw [hgrad]
    rfl
  have hibp :=
    DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.integral_tangentSectionAction_eq_neg_integral_smul_divergence_with_boundary_of_hasCompactSupport
      (I := CometricDifference.halfSpaceModel n) q u.smooth (HasCompactSupport.of_compactSpace _) u.interior_support X
  calc
    dirichletCometricDifferenceForm q h u v = dirichletCometricDifferenceForm q h v u :=
      dirichletCometricDifferenceForm_symm q h u v
    _ = ∫ x, DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction
        (I := CometricDifference.halfSpaceModel n) X u.toFun x
          ∂riemannianVolumeMeasure (I := CometricDifference.halfSpaceModel n) (M := M) q :=
      integral_congr_ae (Filter.Eventually.of_forall haction)
    _ = -∫ x, u.toFun x * DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.divergenceGWithBoundary (I := CometricDifference.halfSpaceModel n) q X x
        ∂riemannianVolumeMeasure (I := CometricDifference.halfSpaceModel n) (M := M) q := hibp
    _ = _ := by
      congr 1
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      change u.toFun x * DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.divergenceGWithBoundary
        (I := CometricDifference.halfSpaceModel n) q X x = u.toFun x * divergence (I := CometricDifference.halfSpaceModel n)
          (leviCivitaConnection (I := CometricDifference.halfSpaceModel n) q) X x
      by_cases hx : u.toFun x = 0
      · simp only [hx, zero_mul]
      · have hxi := u.interior_support (subset_tsupport u.toFun hx)
        rw [DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.divergence_g_with_boundary_eq_divergence_g_of_isInteriorPoint
          (I := CometricDifference.halfSpaceModel n) q X hxi,
          divergence_g_eq_leviCivita_divergence_of_isInteriorPoint (I := CometricDifference.halfSpaceModel n) q X hxi]

theorem dirichletCometricDifferenceFormCompl_apply_smooth_right
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    {delta : ℝ} (hdelta_lt : delta < 1) (hdelta_nn : 0 ≤ delta)
    (hdelta : metricCauchySchwarzBound (I := CometricDifference.halfSpaceModel n) q
      (fun x => h.inner x - q.inner x) delta)
    (u : H1ComplDirichlet q) (v : SmoothScalarDirichlet q) :
    dirichletCometricDifferenceFormCompl q h hdelta_lt hdelta_nn hdelta u
        (smoothToH1ComplDirichlet q v) =
      -∫ x, H1ComplDirichletToLp q u x * divergence (I := CometricDifference.halfSpaceModel n)
        (leviCivitaConnection (I := CometricDifference.halfSpaceModel n) q)
        (WithBoundary.gradGWithBoundarySection (I := CometricDifference.halfSpaceModel n) h v.smooth v.interior_support -
          WithBoundary.gradGWithBoundarySection (I := CometricDifference.halfSpaceModel n) q v.smooth v.interior_support) x
        ∂riemannianVolumeMeasure (I := CometricDifference.halfSpaceModel n) (M := M) q := by
  let X := WithBoundary.gradGWithBoundarySection (I := CometricDifference.halfSpaceModel n) h v.smooth v.interior_support -
    WithBoundary.gradGWithBoundarySection (I := CometricDifference.halfSpaceModel n) q v.smooth v.interior_support
  let c := divergence (I := CometricDifference.halfSpaceModel n) (leviCivitaConnection (I := CometricDifference.halfSpaceModel n) q) X
  let _ : IsFiniteMeasure (riemannianVolumeMeasure (I := CometricDifference.halfSpaceModel n) (M := M) q) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := CometricDifference.halfSpaceModel n) (M := M) q
  have hc : MemLp c 2 (riemannianVolumeMeasure (I := CometricDifference.halfSpaceModel n) (M := M) q) :=
    (leviCivita_divergence_contMDiff q X).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let w := hc.toLp c
  have hpair (U : H1ComplDirichlet q) :
      -inner ℝ (H1ComplDirichletToLp q U) w =
        -∫ x, H1ComplDirichletToLp q U x * c x
          ∂riemannianVolumeMeasure (I := CometricDifference.halfSpaceModel n) (M := M) q := by
    congr 1
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hc.coeFn_toLp] with x hx
    change inner ℝ (H1ComplDirichletToLp q U x) (w x) = _
    rw [Real.inner_apply, hx, mul_comm]
  change _ = -∫ x, H1ComplDirichletToLp q u x * c x
    ∂riemannianVolumeMeasure (I := CometricDifference.halfSpaceModel n) (M := M) q
  rw [← hpair u]
  apply congrFun ((denseRange_smoothToH1ComplDirichlet q).equalizer
    ((dirichletCometricDifferenceFormCompl q h hdelta_lt hdelta_nn hdelta).continuous.clm_apply
      continuous_const)
    (((H1ComplDirichletToLp q).continuous.inner continuous_const).neg) ?_) u
  funext U
  dsimp only [Function.comp_def]
  rw [dirichletCometricDifferenceFormCompl_apply_smooth,
    dirichletCometricDifferenceForm_eq_neg_integral_divergence]
  simp only [Pi.neg_apply]
  rw [hpair]
  congr 1
  apply integral_congr_ae
  filter_upwards [U.memLp_two.coeFn_toLp] with x hx
  rw [H1ComplDirichletToLp_smoothToH1ComplDirichlet]
  change U.toFun x * c x = smoothToLpDirichlet q U x * c x
  change smoothToLpDirichlet q U x = U.toFun x at hx
  rw [hx]

theorem dirichletHsNegOneEquivH1Dual_cometricDifferenceLaplacian_apply_smooth
    (q h : SmoothRiemannianMetric (CometricDifference.halfSpaceModel n) M)
    {delta : ℝ} (hdelta_lt : delta < 1) (hdelta_nn : 0 ≤ delta)
    (hdelta : metricCauchySchwarzBound (I := CometricDifference.halfSpaceModel n) q
      (fun x => h.inner x - q.inner x) delta)
    (u : Sobolev.DirichletHs q 1) (v : SmoothScalarDirichlet q) :
    dirichletHsNegOneEquivH1Dual q
        (dirichletCometricDifferenceLaplacian q h hdelta_lt hdelta_nn hdelta u)
        (smoothToH1ComplDirichlet q v) =
      ∫ x, Sobolev.dirichletHsZeroEquivL2 q
          (Sobolev.dirichletHsInclusion (show (0 : ℝ) ≤ 1 by norm_num) u) x *
        divergence (I := CometricDifference.halfSpaceModel n) (leviCivitaConnection (I := CometricDifference.halfSpaceModel n) q)
          (WithBoundary.gradGWithBoundarySection (I := CometricDifference.halfSpaceModel n) h v.smooth v.interior_support -
            WithBoundary.gradGWithBoundarySection (I := CometricDifference.halfSpaceModel n) q v.smooth v.interior_support) x
        ∂riemannianVolumeMeasure (I := CometricDifference.halfSpaceModel n) (M := M) q := by
  rw [dirichletHsNegOneEquivH1Dual_cometricDifferenceLaplacian]
  change -(dirichletCometricDifferenceFormCompl q h hdelta_lt hdelta_nn hdelta
    (dirichletHsOneEquivH1Compl q u) (smoothToH1ComplDirichlet q v)) = _
  rw [dirichletCometricDifferenceFormCompl_apply_smooth_right, neg_neg,
    H1ComplDirichletToLp_dirichletHsOneEquivH1Compl]

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
