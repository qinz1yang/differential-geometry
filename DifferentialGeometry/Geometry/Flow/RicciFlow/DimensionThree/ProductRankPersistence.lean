module

public import DifferentialGeometry.Geometry.Comparison.Splitting.WarpedProduct
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SurfaceProductRank
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.IsometryComplete
public import DifferentialGeometry.Geometry.Metric.Pullback.ProductReal

public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow

open Set Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

theorem curvatureOperatorImageAt_finrank_le_one_of_initial_product
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I.prod 𝓘(ℝ, ℝ)) (M := M × ℝ))
    (hS : IsSolutionOn S D) (hdim : Module.finrank ℝ E = 2)
    {a₀ a b K : ℝ} (ha : a₀ < a) (hab : a < b)
    (hcarrier : Icc a₀ b ⊆ D.carrier) (hregular : Ioo a₀ b ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc a₀ b, RiemannianMetricComplete (S.metric t))
    (hK : 0 ≤ K)
    (hcurvature : ∀ t ∈ Icc a₀ b, ∀ x : M × ℝ,
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ K)
    (hnonnegative : ∀ t ∈ Icc a b, ∀ x : M × ℝ,
      metricAlgebraicCurvatureTensorAt (S.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I.prod 𝓘(ℝ, ℝ)) (M := M × ℝ))
    (g₀ : SmoothRiemannianMetric I M)
    (hinitial : S.metric a = g₀.prod (euclideanMetric (E := ℝ))) :
    ∀ t ∈ Icc a b, ∀ x : M × ℝ,
      Module.finrank ℝ (curvatureOperatorImageAt (S.metric t) x
        (metricAlgebraicCurvatureTensorAt (S.metric t) x)) ≤ 1 := by
  let : NeZero (Module.finrank ℝ (E × ℝ)) := ⟨by simp [Module.finrank_prod, hdim]⟩
  intro t ht x
  have hcomp₀ := hcomplete a₀ ⟨le_rfl, ha.le.trans hab.le⟩
  have htranslate : ∀ c : ℝ,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t)
        ((Diffeomorph.refl I M ∞).prodCongr (Topology.translateDiffeomorph c)) =
          S.metric t := by
    intro c
    apply pullbackMetricCross_eq_of_initial_isometry_of_complete_bounded_curvature
      S hS ha hab hcarrier hregular hcomp₀ hK hcurvature _ ?_ t ht
    rw [hinitial]
    exact DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_prod_real_translation g₀ c
  have hreflect : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t)
      ((Diffeomorph.refl I M ∞).prodCongr
        (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toContinuousLinearEquiv.toDiffeomorph) =
          S.metric t := by
    apply pullbackMetricCross_eq_of_initial_isometry_of_complete_bounded_curvature
      S hS ha hab hcarrier hregular hcomp₀ hK hcurvature _ ?_ t ht
    rw [hinitial]
    exact DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_prod_real_reflection g₀
  have heq := (S.metric t).eq_prod_scaled_real_of_complete_nonnegative_curvature_symmetries
    (hcomplete t ⟨ha.le.trans ht.1, ht.2⟩) (hnonnegative t ht) htranslate hreflect x.1
  rw [heq]
  exact Geometry.Curvature.DimensionThree.curvatureOperatorImageAt_finrank_prod_scaled_real_le_one
    ((S.metric t).sliceFst 0) hdim ((S.metric t).vertical_inner_pos x.1 0) x

end DifferentialGeometry.RicciFlow
