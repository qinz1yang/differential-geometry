import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.OperatorField.Composition
import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.NirenbergInterior.EffectiveSourceRegularity
import DifferentialGeometry.Analysis.Estimates.GeometricTail
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.LinearChangeOfVariables
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.ConnectionDifference
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Regularity.PointwiseDerivative
import DifferentialGeometry.Analysis.Sobolev.Solutions.SobolevToCinftyRep
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.L2JetBound
import DifferentialGeometry.Analysis.Spectral.Intrinsic.ConnectionLaplacianMaximalRegularity
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.CenteredDecomposition
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Composition.PartialDiffeomorph
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Existence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.BoundedGeometry
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Cage
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Composition
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.HatBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Framed
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.EndpointInverse
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLowerBound
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Polar
import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.Ratio
import DifferentialGeometry.Geometry.Coordinates.RadialPairing
import DifferentialGeometry.Geometry.Metric.Family.Uhlenbeck
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Inequality
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA4
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA5Gauge
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricNormalization
import DifferentialGeometry.Topology.LocallyLipschitzOperations
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Topology.Manifold.ProductOrientation
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.Global.InteriorInterval

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open Bundle Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {T : ℝ} {hT : 0 < T}

private local instance gaugeMeasurable : MeasurableSpace M := borel M
private local instance gaugeBorel : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
theorem hasMFDerivAt_add_const_one (t₀ r : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + t₀) r (1 : ℝ →L[ℝ] ℝ) := by
  have h' := ((hasDerivAt_id r).add_const t₀).hasFDerivAt.hasMFDerivAt
  have hone : (1 : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ 1 := by
    ext
    simp
  rw [hone]
  exact h'

omit [CompactSpace M] in
theorem exists_lt_seq_of_lt {t₀ t : ℝ} (ht : t < T) :
    ∃ n : ℕ, t < T - (T - t₀) / ((n : ℝ) + 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|T - t₀| / (T - t))
  refine ⟨n, ?_⟩
  have hgap : 0 < T - t := sub_pos.mpr ht
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h1 : (T - t₀) / ((n : ℝ) + 2) < T - t := by
    rw [div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hgap] at hn
    nlinarith [le_abs_self (T - t₀), abs_nonneg (T - t₀)]
  linarith

end DifferentialGeometry.Geometry
