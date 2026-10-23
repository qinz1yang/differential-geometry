import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.OperatorField.Composition
import DifferentialGeometry.Analysis.Estimates.GeometricTail
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Weak
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.ConnectionDifference
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Regularity.PointwiseDerivative
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.L2JetBound
import DifferentialGeometry.Analysis.Spectral.Intrinsic.ConnectionLaplacianMaximalRegularity
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.CenteredDecomposition
import DifferentialGeometry.Geometry.Collapse.CurvatureRadiusScaling
import DifferentialGeometry.Geometry.Collapse.FiniteSurface.EndpointDirections
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Composition.PartialDiffeomorph
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Existence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.BoundedGeometry
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Cage
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Composition
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.HatBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Framed
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.EndpointInverse
import DifferentialGeometry.Geometry.Comparison.AmbientBufferComparison
import DifferentialGeometry.Geometry.Comparison.Distance.Hessian
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLowerBound
import DifferentialGeometry.Geometry.Comparison.FiniteMetric.MinimizingDirections
import DifferentialGeometry.Geometry.Comparison.FiniteSoul.QuantitativePatch
import DifferentialGeometry.Geometry.Comparison.Soul.DistanceGradient
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Local
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Polar
import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.Ratio
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.Endpoint
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.PartialDiffeomorph
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Functional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricVariation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.AllBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Solution.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.FirstDerivativeNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Frame.Invariant
import Mathlib.Topology.Order.IsLUB
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.Estimate
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Limit.Smooth
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Compactness
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.RicciFromJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Restart.SolutionBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Curvature.ScalarBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Parabolic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.HeatEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.DeTurck.Existence
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.DeTurck.Regularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.DeTurck.VectorFieldFamily
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.GaugeRecovery.FlatInteriorRicciFlowPde
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.FirstOrderPairing
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Time.FirstOrderAffineRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Galerkin.CoordinateSolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing.TopOrderPermutationH4Bounds
import DifferentialGeometry.Geometry.Metric.Approximation.Transport
import DifferentialGeometry.Geometry.Metric.Family.Uhlenbeck
import DifferentialGeometry.Geometry.Metric.Sphere.Polar.Bijection
import DifferentialGeometry.Tensor.Alternating.Bundle.Defs
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Topology.MetricSpace.CalibratedSignedPrefix
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.Evolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.FirstTermBound

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric Filter Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.FiniteSoul

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]
  {r : ℕ∞}

omit [SigmaCompactSpace M] in
theorem exists_endpoint_far_segment
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {z₀ : M} {q : M → ℝ} {δ : ℝ} (hδ : δ < 1 / 4) (hq0 : q z₀ = 0)
    (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hdense : ∀ t ∈ Icc (0 : ℝ) 10, ∃ y ∈ closedBall z₀ 10, |q y - t| ≤ δ) :
    ∃ u : E, g.inner z₀ u u = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) (19 / 2), ∀ t ∈ Icc (0 : ℝ) (19 / 2),
        dist (g.expMap (⟨z₀, s • u⟩ : TangentBundle I M))
          (g.expMap (⟨z₀, t • u⟩ : TangentBundle I M)) = |s - t|) ∧
      g.expMap (⟨z₀, (0 : ℝ) • u⟩ : TangentBundle I M) = z₀ := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ :=
    Bundle.ContMDiffRiemannianMetric.geodesicFlowDomain_eq_univ g hr hnorm
  obtain ⟨y, hyB, hqy⟩ := hdense 10 ⟨by norm_num, le_rfl⟩
  have hz₀ : z₀ ∈ closedBall z₀ 10 := mem_closedBall_self (by norm_num)
  have h1 := abs_le.mp (hdist z₀ hz₀ y hyB)
  rw [hq0, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hqnn y hyB)] at h1
  have h2 := abs_le.mp hqy
  have hfar : 19 / 2 ≤ dist z₀ y := by linarith [h1.2, h2.1]
  obtain ⟨u, hu, hiso, -⟩ := Bundle.ContMDiffRiemannianMetric.exists_unit_segment_expMap g hr hnorm z₀ y
  refine ⟨u, hu, fun s hs t ht => hiso s ⟨hs.1, hs.2.trans hfar⟩ t ⟨ht.1, ht.2.trans hfar⟩, ?_⟩
  have h3 := g.expMap_smul_eq_proj_geodesicFlow hr1 z₀ u 0 (by rw [hD]; exact mem_univ _)
  rw [g.geodesicFlow_zero hr1] at h3
  exact h3

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M] in
theorem expMap_eq_of_mem_finiteMinimizingDirectionsTo_singleton
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    {z₀ x : M} {u : TangentSpace I x} (hu : u ∈ g.finiteMinimizingDirectionsTo {z₀} x) :
    g.inner x u u = 1 ∧ g.expMap (⟨x, dist z₀ x • (u : E)⟩ : TangentBundle I M) = z₀ := by
  obtain ⟨hu1, hend⟩ := hu
  rw [infDist_singleton, dist_comm] at hend
  exact ⟨hu1, hend⟩

theorem inner_neg_lt_of_endpoint_band
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {z₀ : M} {q : M → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 9600) (hq0 : q z₀ = 0)
    (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hdense : ∀ t ∈ Icc (0 : ℝ) 10, ∃ y ∈ closedBall z₀ 10, |q y - t| ≤ δ) {x : M}
    (hx₁ : 1 / 2 ≤ dist z₀ x) (hx₂ : dist z₀ x ≤ 37 / 4) {v v' : TangentSpace I x}
    (hv : v ∈ g.finiteMinimizingDirectionsTo {z₀} x)
    (hv' : v' ∈ g.finiteMinimizingDirectionsTo {z₀} x) :
    g.inner x (-(v : E)) v' < -(7 / 8) := by
  obtain ⟨u, -, hiso, h0⟩ := exists_endpoint_far_segment g hr hnorm (by linarith) hq0 hqnn hdist hdense
  set x' := g.expMap (⟨z₀, (19 / 2 : ℝ) • u⟩ : TangentBundle I M) with hx'def
  have hx' : dist z₀ x' = 19 / 2 := by
    have := hiso 0 ⟨le_rfl, by norm_num⟩ (19 / 2) ⟨by norm_num, le_rfl⟩
    rw [h0] at this
    rw [this]; norm_num
  obtain ⟨w, hw, -, hwx⟩ := Bundle.ContMDiffRiemannianMetric.exists_unit_segment_expMap g hr hnorm x x'
  rw [dist_comm] at hwx
  obtain ⟨hv1, hvz⟩ := expMap_eq_of_mem_finiteMinimizingDirectionsTo_singleton g hv
  obtain ⟨hv'1, hv'z⟩ := expMap_eq_of_mem_finiteMinimizingDirectionsTo_singleton g hv'
  exact inner_neg_lt_of_endpoint_finite g (one_le_two.trans hr) hnorm hsec hδ hδ' hq0 hqnn hdist hx'
    hx₁ hx₂ hv1 hv'1 hw hvz hv'z hwx

theorem sqrt_inner_sub_lt_of_endpoint_band
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {z₀ : M} {q : M → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 1000) (hq0 : q z₀ = 0)
    (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hdense : ∀ t ∈ Icc (0 : ℝ) 10, ∃ y ∈ closedBall z₀ 10, |q y - t| ≤ δ) {x : M}
    (hx₁ : 1 / 2 ≤ dist z₀ x) (hx₂ : dist z₀ x ≤ 37 / 4) {v v' : TangentSpace I x}
    (hv : v ∈ g.finiteMinimizingDirectionsTo {z₀} x)
    (hv' : v' ∈ g.finiteMinimizingDirectionsTo {z₀} x) :
    Real.sqrt (g.inner x ((v : E) - v') ((v : E) - v')) < 2 * Real.sqrt (600 * δ) := by
  obtain ⟨u, -, hiso, h0⟩ := exists_endpoint_far_segment g hr hnorm (by linarith) hq0 hqnn hdist hdense
  set x' := g.expMap (⟨z₀, (19 / 2 : ℝ) • u⟩ : TangentBundle I M) with hx'def
  have hx' : dist z₀ x' = 19 / 2 := by
    have := hiso 0 ⟨le_rfl, by norm_num⟩ (19 / 2) ⟨by norm_num, le_rfl⟩
    rw [h0] at this
    rw [this]; norm_num
  obtain ⟨w, hw, -, hwx⟩ := Bundle.ContMDiffRiemannianMetric.exists_unit_segment_expMap g hr hnorm x x'
  rw [dist_comm] at hwx
  obtain ⟨hv1, hvz⟩ := expMap_eq_of_mem_finiteMinimizingDirectionsTo_singleton g hv
  obtain ⟨hv'1, hv'z⟩ := expMap_eq_of_mem_finiteMinimizingDirectionsTo_singleton g hv'
  exact sqrt_inner_sub_lt_of_endpoint_finite g (one_le_two.trans hr) hnorm hsec hδ hδ' hq0 hqnn
    hdist hx' hx₁ hx₂ hv1 hv'1 hw hvz hv'z hwx

end DifferentialGeometry.Geometry.Collapse
