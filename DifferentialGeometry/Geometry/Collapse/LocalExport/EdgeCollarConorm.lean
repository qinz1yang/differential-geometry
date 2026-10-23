import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.OperatorField.Composition
import DifferentialGeometry.Analysis.Estimates.GeometricTail
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Weak
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.ConnectionDifference
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Regularity.PointwiseDerivative
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.L2JetBound
import DifferentialGeometry.Analysis.Spectral.Intrinsic.ConnectionLaplacianMaximalRegularity
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.CenteredDecomposition
import DifferentialGeometry.Geometry.Collapse.CurvatureRadiusScaling
import DifferentialGeometry.Geometry.Collapse.DistancePerturbationGradient
import DifferentialGeometry.Geometry.Collapse.DistanceSmoothing.LipschitzSmoothing
import DifferentialGeometry.Geometry.Collapse.EdgeReferenceChartRows
import DifferentialGeometry.Geometry.Collapse.LocalExport.EdgeCollarSingularMargin
import DifferentialGeometry.Geometry.Collapse.RankOneValueCoordinates
import DifferentialGeometry.Geometry.Collapse.StrongEdgeFullCollarCover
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
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Local
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Polar
import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.Ratio
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeScaling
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
import DifferentialGeometry.Geometry.Metric.Approximation.RealSplitting
import DifferentialGeometry.Geometry.Metric.Approximation.Transport
import DifferentialGeometry.Geometry.Metric.Family.Uhlenbeck
import DifferentialGeometry.Geometry.Metric.Sphere.Polar.Bijection
import DifferentialGeometry.Tensor.Alternating.Bundle.Defs
import DifferentialGeometry.Topology.LocallyLipschitzOperations
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Topology.MetricSpace.CalibratedSignedPrefix
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.Evolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.FirstTermBound

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

theorem conorm_perturb_EDP6 {T : Type*} (S : Set T) (a b : T → EuclideanSpace ℝ (Fin 2))
    {c ε : ℝ} (ha : ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 → ∃ W ∈ S, c < inner ℝ (a W) ξ)
    (hab : ∀ W ∈ S, ‖b W - a W‖ ≤ ε) (ξ : EuclideanSpace ℝ (Fin 2)) (hξ : ‖ξ‖ = 1) :
    ∃ W ∈ S, c - ε < inner ℝ (b W) ξ := by
  obtain ⟨W, hW, h⟩ := ha ξ hξ
  refine ⟨W, hW, ?_⟩
  have h1 : inner ℝ (b W) ξ = inner ℝ (b W - a W) ξ + inner ℝ (a W) ξ := by
    rw [inner_sub_left]
    ring
  have h2 : |inner ℝ (b W - a W) ξ| ≤ ‖b W - a W‖ := by
    have h3 := abs_real_inner_le_norm (b W - a W) ξ
    rwa [hξ, mul_one] at h3
  have h4 := (abs_le.mp h2).1
  linarith [hab W hW]

theorem surjective_of_conorm_pos_EDP6 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (h : ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 → ∃ W, 0 < inner ℝ (A W) ξ) :
    Function.Surjective A := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  have hK : (LinearMap.range A)ᗮ ≠ ⊥ := by
    rwa [Ne, Submodule.orthogonal_eq_bot_iff]
  obtain ⟨ξ, hξK, hξ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hζ : ‖‖ξ‖⁻¹ • ξ‖ = 1 := norm_smul_inv_norm hξ0
  obtain ⟨W, hW⟩ := h (‖ξ‖⁻¹ • ξ) hζ
  have hζK : ‖ξ‖⁻¹ • ξ ∈ (LinearMap.range A)ᗮ := Submodule.smul_mem _ _ hξK
  have h0 : inner ℝ (A W) (‖ξ‖⁻¹ • ξ) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self A W) hζK
  linarith

theorem edp03_collar_mem_band_EDP6 {Δ η t : ℝ} (hΔ : 0 < Δ) (hη : |η| < 5 * Δ)
    (ht1 : 39 / 10 * Δ < t) (ht2 : t < 41 / 10 * Δ) :
    |η| ≤ 10 * Δ ∧ Δ / 10 ≤ t ∧ t ≤ 10 * Δ :=
  ⟨by linarith, by linarith, by linarith⟩

theorem edp06_band_mem_band_EDP6 {Δ η t h : ℝ} (hΔ : 1 ≤ Δ) (hh : h ≤ 1 / 1000)
    (hη : |η| < 401 / 100 * Δ) (ht : |t - 4 * Δ| < h) :
    |η| ≤ 10 * Δ ∧ Δ / 10 ≤ t ∧ t ≤ 10 * Δ := by
  have h1 := (abs_lt.mp ht).1
  have h2 := (abs_lt.mp ht).2
  exact ⟨by linarith, by linarith, by linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [mM : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem EdgeChart.collar_ratio_EDP6 {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {Δ σ μ b γ β : ℝ} {A : Set M} {ρ F : M → ℝ} (c : EdgeChart g hEnorm Δ σ μ b γ β A ρ F)
    {x : M} (hx : x ∈ ball c.center (100 * Δ)) (hη : |c.coord x| ≤ 10 * Δ)
    (hF1 : Δ / 10 ≤ F x / ρ x) (hF2 : F x / ρ x ≤ 10 * Δ) :
    99 / 100 ≤ ρ x ∧ ρ x ≤ 101 / 100 := by
  obtain ⟨hq, -⟩ := c.collar x hx hη hF1 hF2
  exact hq

theorem EdgeChart.collar_conorm_anchor_EDP6 {g : SmoothRiemannianMetric I M}
    {hEnorm : IsMetricNorm g} {Δ σ μ b γ β : ℝ} {A : Set M} {ρ F : M → ℝ}
    (c : EdgeChart g hEnorm Δ σ μ b γ β A ρ F) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 100)
    (hβ1 : β ≤ 1 / 100000) {x : M} (hx : x ∈ ball c.center (100 * Δ)) (hη : |c.coord x| ≤ 10 * Δ)
    (hF1 : Δ / 10 ≤ F x / ρ x) (hF2 : F x / ρ x ≤ 10 * Δ) {y : M} (hy : y ∈ ball x (100 * ρ x))
    (ξ : EuclideanSpace ℝ (Fin 2)) (hξ : ‖ξ‖ = 1) :
    ∃ W : TangentSpace I y, g.inner y W W = 1 ∧
      (1 - (γ + β)) / ρ x < inner ℝ (mvfderiv (I := I)
        (edgeReferenceCoordinates ![c.coord, fun z => F z / ρ z]) y W) ξ ∧
      9 / 10 < inner ℝ (mvfderiv (I := I)
        (edgeReferenceCoordinates ![c.coord, fun z => F z / ρ z]) y W) ξ := by
  have hq := c.collar_ratio_EDP6 hx hη hF1 hF2
  obtain ⟨W, hW, hlow, -⟩ := c.collar_singular_margin_FAM hγ hγ1 hβ1 hx hη hF1 hF2 hy ξ hξ
  have hρx : 0 < ρ x := by linarith [hq.1]
  have hsc : inner ℝ (ρ x • mvfderiv (I := I)
      (edgeReferenceCoordinates ![c.coord, fun z => F z / ρ z]) y W) ξ =
      ρ x * inner ℝ (mvfderiv (I := I)
        (edgeReferenceCoordinates ![c.coord, fun z => F z / ρ z]) y W) ξ :=
    real_inner_smul_left _ ξ (ρ x)
  rw [hsc] at hlow
  have h1 : (1 - (γ + β)) / ρ x < inner ℝ (mvfderiv (I := I)
      (edgeReferenceCoordinates ![c.coord, fun z => F z / ρ z]) y W) ξ := by
    rw [div_lt_iff₀ hρx]
    linarith
  have h2 : 9 / 10 ≤ (1 - (γ + β)) / ρ x := by
    rw [le_div_iff₀ hρx]
    linarith [hq.2]
  exact ⟨W, hW, h1, by linarith⟩

end DifferentialGeometry.Geometry.Collapse
