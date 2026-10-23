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
import DifferentialGeometry.Geometry.Comparison.Toponogov.CompleteShortening
import DifferentialGeometry.Geometry.Comparison.Toponogov.CompleteTriangleEquality
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Polar
import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.Ratio
import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.DifferentiatedBasisIdentityOffCenter
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.Endpoint
import DifferentialGeometry.Geometry.Curvature.Nonnegative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Functional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricVariation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Solution.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.FirstDerivativeNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Frame.Invariant
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
import DifferentialGeometry.Analysis.InnerProductSpace.KernelSecondDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RecenteredSourceInputs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Curvature.ScalarBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.HeatEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.ConjugatingFlow.Properties
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Coordinates
import DifferentialGeometry.Geometry.Metric.Family.Uhlenbeck
import DifferentialGeometry.Geometry.Metric.Sphere.Polar.Bijection
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceForm
import DifferentialGeometry.Tensor.Alternating.Bundle.Defs
import DifferentialGeometry.Tensor.Multilinear.Norm.HilbertSchmidt
import DifferentialGeometry.Topology.Equicontinuity
import DifferentialGeometry.Topology.LocallyLipschitzOperations
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.Evolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.FirstTermBound

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem comparisonAngle_le_of_equal_radius_minimizing_lenses
    (g : SmoothRiemannianMetric I3 M) (hcomplete : RiemannianMetricComplete g)
    (hsec : HasNonnegativeSectionalCurvature g) (y p z q w : M) {r : ℝ}
    (hr : 0 < r) (hrp : r < metricDistance g y p) (hrz : r < metricDistance g y z)
    (hq : metricDistance g y q = r) (hw : metricDistance g y w = r)
    (hqp : metricDistance g q p = metricDistance g y p - r)
    (hwz : metricDistance g w z = metricDistance g y z - r) :
    comparisonAngle (metricDistance g y p) (metricDistance g y z) (metricDistance g p z) ≤
      comparisonAngle r r (metricDistance g q w) := by
  let : IsManifold I3 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I3 M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I3 x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ThreeSpace (fun x : M => TangentSpace I3 x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I3 M
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I3) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  have hd (a b : M) : (riemannianEDist I3 a b).toReal = metricDistance g a b := by
    rw [metricDistance, riemannianEDistOf_eq_riemannianEDist g hEnorm]
  obtain ⟨u, hu, huq⟩ := exists_unit_intrinsic_vector_of_pos_distance g hEnorm y q
    (by rw [hd, hq]; exact hr)
  rw [hd, hq] at huq
  obtain ⟨v, hv, hvw⟩ := exists_unit_intrinsic_vector_of_pos_distance g hEnorm y w
    (by rw [hd, hw]; exact hr)
  rw [hd, hw] at hvw
  have hup : intrinsicGeodesic g hEnorm y u (metricDistance g y p) = p := by
    have hh := intrinsicGeodesic_continues_of_distance_add g hEnorm y p u hu hr
      (sub_pos.mpr hrp) (by
        rw [add_sub_cancel, ← hd, ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := I3) y p)])
      (by
        rw [huq, ← hqp, ← hd, ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := I3) q p)])
    simpa only [add_sub_cancel] using hh
  have hvz : intrinsicGeodesic g hEnorm y v (metricDistance g y z) = z := by
    have hh := intrinsicGeodesic_continues_of_distance_add g hEnorm y z v hv hr
      (sub_pos.mpr hrz) (by
        rw [add_sub_cancel, ← hd, ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := I3) y z)])
      (by
        rw [hvw, ← hwz, ← hd, ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := I3) w z)])
    simpa only [add_sub_cancel] using hh
  have hh := complete_comparisonAngle_shortening g hEnorm hsec y u v
    r (metricDistance g y p) r (metricDistance g y z) hr hrp.le hr hrz.le hu hv
    (by rw [hup, hd]) (by rw [hvz, hd])
  simpa only [hup, hvz, huq, hvw, hd] using hh

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
