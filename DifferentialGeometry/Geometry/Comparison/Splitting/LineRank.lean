import DifferentialGeometry.Geometry.Comparison.BonnetMyers.SectionalRicci
import DifferentialGeometry.Geometry.Comparison.Splitting.IntrinsicLine
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorVanishing
import DifferentialGeometry.Geometry.Curvature.DimensionThree.SurfaceProductRank

set_option autoImplicit false
noncomputable section

open Bundle Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem curvatureOperatorImageAt_finrank_le_one_of_complete_of_line
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3)
    (hcomplete : RiemannianMetricComplete g)
    (hR : ∀ x,
      metricAlgebraicCurvatureTensorAt g x ∈
        algebraicCurvatureOperatorNonnegativeCone)
    {gamma : ℝ → M}
    (hline : ∀ s t : ℝ,
      riemannianEDistOf g (gamma s) (gamma t) = ENNReal.ofReal |s - t|)
    (x : M) :
    Module.finrank ℝ
      (curvatureOperatorImageAt g x
        (metricAlgebraicCurvatureTensorAt g x)) ≤ 1 := by
  have hsec (p : M) :
      metricRm04At g p ∈ tensor04SectionalNonnegativeCone :=
    (metricRm04At_mem_tensor04SectionalNonnegativeCone_iff g p).mpr fun v w =>
      mem_algebraicSectionalNonnegativeCone.mp
        (algebraicCurvatureOperatorNonnegativeCone_le_sectionalNonnegativeCone
          (hR p)) v w
  have hRic (p : M) (v : TangentSpace I p) :
      0 ≤ ricciTensor g p v v :=
    DifferentialGeometry.Geometry.Riemannian.BonnetMyers.ricci_nonneg_of_sec
      g p (hsec p) v
  obtain ⟨V, hV, N, top, charts, smooth, ht2, hsigma, hconn, h, hcomp,
      Phi, hmetric⟩ :=
    DifferentialGeometry.Geometry.Topology.cheeger_gromoll_splitting
      g hcomplete hRic hline
  let _ : TopologicalSpace N := top
  let _ : ChartedSpace V N := charts
  let _ : IsManifold 𝓘(ℝ, V) ∞ N := smooth
  let _ : T2Space N := ht2
  let _ : SigmaCompactSpace N := hsigma
  let _ : ConnectedSpace N := hconn
  have hdimV : Module.finrank ℝ V = 2 := by omega
  have hprod : Diffeomorph.pullbackMetricCross g Phi =
      h.prod (euclideanMetric (E := ℝ)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro y u v
    rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.prod_inner]
    have hflat : (euclideanMetric (E := ℝ)).inner y.2 u.2 v.2 = u.2 * v.2 :=
      (DifferentialGeometry.euclideanMetric_inner y.2 u.2 v.2).trans
        (by
          change v.2 * u.2 = u.2 * v.2
          exact mul_comm _ _)
    rw [hflat]
    exact hmetric.1 y.1 u.1 v.1 y.2 u.2 v.2
  have hle :=
    DifferentialGeometry.Geometry.Curvature.DimensionThree.curvatureOperatorImageAt_finrank_pullback_prod_real_le_one
      h Phi.symm hdimV x
  rw [Diffeomorph.pullbackMetricCross_symm_eq_iff.mp hprod] at hle
  exact hle

omit [I.Boundaryless] [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem metricRm04At_eq_zero_of_finrank_image_eq_zero
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ E = 3)
    (hzero : Module.finrank ℝ
      (curvatureOperatorImageAt g x (metricAlgebraicCurvatureTensorAt g x)) = 0) :
    metricRm04At g x = 0 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply DifferentialGeometry.Geometry.Curvature.DimensionThree.metricRm04At_eq_zero_of_curvatureOperatorEndomorphismAt_eq_zero
    g x hdim
  let _ : FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
      (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
  have hrange : Module.finrank ℝ
      (curvatureOperatorEndomorphismAt g x
        (metricAlgebraicCurvatureTensorAt g x)).range = 0 := by
    rwa [curvatureOperatorImageAt_eq_range] at hzero
  refine ContinuousLinearMap.ext fun v => ?_
  have hmem : curvatureOperatorEndomorphismAt g x
      (metricAlgebraicCurvatureTensorAt g x) v ∈
      (curvatureOperatorEndomorphismAt g x
        (metricAlgebraicCurvatureTensorAt g x)).range :=
    ⟨v, rfl⟩
  rw [Submodule.finrank_eq_zero.mp hrange] at hmem
  exact hmem

theorem curvatureOperatorImageAt_finrank_eq_one_of_metricRm04At_ne_zero_of_complete_of_line
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3)
    (hcomplete : RiemannianMetricComplete g)
    (hR : ∀ x,
      metricAlgebraicCurvatureTensorAt g x ∈
        algebraicCurvatureOperatorNonnegativeCone)
    {gamma : ℝ → M}
    (hline : ∀ s t : ℝ,
      riemannianEDistOf g (gamma s) (gamma t) = ENNReal.ofReal |s - t|)
    (x : M) (hcurv : metricRm04At g x ≠ 0) :
    Module.finrank ℝ
      (curvatureOperatorImageAt g x
        (metricAlgebraicCurvatureTensorAt g x)) = 1 := by
  have hle := curvatureOperatorImageAt_finrank_le_one_of_complete_of_line
    g hdim hcomplete hR hline x
  by_contra hne
  have hzero : Module.finrank ℝ
      (curvatureOperatorImageAt g x
        (metricAlgebraicCurvatureTensorAt g x)) = 0 := by
    omega
  exact hcurv (metricRm04At_eq_zero_of_finrank_image_eq_zero g x hdim hzero)

end DifferentialGeometry.Geometry.Comparison
