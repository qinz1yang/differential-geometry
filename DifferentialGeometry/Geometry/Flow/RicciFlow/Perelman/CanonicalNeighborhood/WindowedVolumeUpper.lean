import DifferentialGeometry.Analysis.Estimates.GeometricTail
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Weak
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Composition.PartialDiffeomorph
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Existence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.BoundedGeometry
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Cage
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Composition
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.HatBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Framed
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.EndpointInverse
import DifferentialGeometry.Geometry.Comparison.Distance.Hessian
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLowerBound
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Polar
import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.Ratio
import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.DifferentiatedBasisIdentityOffCenter
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.LinearEquiv
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Functional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricVariation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Solution.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.FirstDerivativeNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Frame.Invariant
import DifferentialGeometry.Geometry.Comparison.CrossModelBallCapture
import DifferentialGeometry.Analysis.InnerProductSpace.KernelSecondDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RecenteredSourceInputs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.VolumeTransport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessSpatialBuffer
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Curvature.ScalarBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.HeatEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.ConjugatingFlow.Properties
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Coordinates
import DifferentialGeometry.Geometry.Metric.Family.Uhlenbeck
import DifferentialGeometry.Geometry.Metric.Sphere.Polar.Bijection
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceForm
import DifferentialGeometry.Geometry.TensorField.Alternating.Bundle.Defs
import DifferentialGeometry.Analysis.Multilinear.Norm.HilbertSchmidt
import DifferentialGeometry.Topology.Equicontinuity
import DifferentialGeometry.Topology.LocallyLipschitzOperations
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.Evolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.FirstTermBound
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry

noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {S : SolutionOn (I := ThreeSpaceModel) (M := M) D}

theorem WindowedModelWitness.normalized_ball_volume_le
    {δ κ r : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness δ κ S x t)
    (hδ : δ ≤ 1 / 4) (hr : 0 < r) (hbuffer : 3 * r ≤ modelRadius δ) :
    riemannianVolumeMeasure ThreeSpaceModel M (rescaledMetric S t (S.scalar t x) W.scalar_pos 0)
        (riemannianBallOf (rescaledMetric S t (S.scalar t x) W.scalar_pos 0) x r) ≤
      3 * riemannianVolumeMeasure ThreeSpaceModel W.model.M (W.model.S.base.metric 0)
        (riemannianBallOf (W.model.S.base.metric 0) W.model.basepoint (3 * r)) := by
  let gm := W.model.S.base.metric 0
  let gs := rescaledMetric S t (S.scalar t x) W.scalar_pos 0
  let K := riemannianClosedBallOf gm W.model.basepoint (2 * r)
  let V := riemannianBallOf gm W.model.basepoint (3 * r)
  have hcomplete : RiemannianMetricComplete gm :=
    ⟨MetricComplete.complete (W.model.atTime 0) (W.model_ancient.complete 0 (by simp))⟩
  have hK : IsCompact K := hcomplete.closedEBall_isCompact W.model.basepoint (2 * r)
  have hKV : K ⊆ V := by
    intro y hy
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr (by linarith))
  have hVU : V ⊆ riemannianClosedBallOf gm W.model.basepoint (modelRadius δ) := by
    intro y hy
    exact hy.le.trans (ENNReal.ofReal_le_ofReal hbuffer)
  have hVsrc : V ⊆ W.embedding.source :=
    hVU.trans ((riemannianClosedBallOf_mono gm W.model.basepoint
      (le_add_of_nonneg_right zero_le_one)).trans W.buffered_ball)
  have ht0 : (0 : ℝ) ∈ Icc (-modelDepth δ) 0 :=
    ⟨neg_nonpos.mpr (inv_nonneg.mpr W.eps_pos.le), le_rfl⟩
  have hcapture : riemannianBallOf gs x r ⊆ W.embedding '' K := by
    have hlow : ∀ y ∈ K, ∀ v : TangentSpace ThreeSpaceModel y,
        gm.inner y v v ≤ (2 : ℝ) ^ 2 * gs.inner (W.embedding y)
          (mfderiv ThreeSpaceModel ThreeSpaceModel W.embedding y v) (mfderiv ThreeSpaceModel ThreeSpaceModel W.embedding y v) := by
      intro y hy v
      have h := (W.comparison.inner_image_bounds ht0 (hVU (hKV hy)) v).1
      have hg := HasCurvDerivBound.inner_self_nonneg gm y v
      change (1 - δ) * gm.inner y v v ≤ gs.inner (W.embedding y)
        (mfderiv ThreeSpaceModel ThreeSpaceModel W.embedding y v) (mfderiv ThreeSpaceModel ThreeSpaceModel W.embedding y v) at h
      nlinarith
    have hc := PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower gm gs W.embedding W.model.basepoint
      (L := 2) (by positivity : 0 < 2 * r) (by norm_num) hK (hKV.trans hVsrc) hlow
    rw [W.base_map] at hc
    simpa only [mul_div_cancel_left₀ r (by norm_num : (2 : ℝ) ≠ 0)] using hc
  have hvol := W.comparison.volume_image_le W.embedding ht0 W.eps_pos.le W.eps_lt_one
    (isOpen_lt (continuous_riemannianEDist gm W.model.basepoint) continuous_const) hVU hVsrc hK hKV
  have hfactor : ENNReal.ofReal (Real.sqrt ((1 + δ) ^ Module.finrank ℝ ThreeSpace)) ≤ 3 := by
    have hd : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    rw [hd]
    apply ENNReal.ofReal_le_of_le_toReal
    norm_num
    apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · have he : 0 ≤ δ := W.eps_pos.le
      nlinarith [sq_nonneg (δ - 1 / 4)]
  exact (measure_mono hcapture).trans (hvol.trans
    (mul_le_mul' hfactor (measure_mono hKV)))

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
