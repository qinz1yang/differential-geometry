module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardCap.SpatialCapFrontier
public import DifferentialGeometry.Geometry.Neck.EndNeckPerturbation
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.OpenEmbedding
public import DifferentialGeometry.Geometry.Neck.ScalarNormalization
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts
public import DifferentialGeometry.Geometry.Neck.EndNeckDatum
public import DifferentialGeometry.Geometry.Neck.NeckMarkSideBridge

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.StandardCap
theorem exists_spatial_cap_frontier_of_metric_close
    {eps r : ℝ} (heps : 0 < eps) (hepssmall : eps < 1 / 11)
    (hr : transitionEnd + eps⁻¹ + 1 < r) {s : ℝ}
    (hs : s ∈ Ioo (-eps⁻¹) eps⁻¹)
    (g : SmoothRiemannianMetric (𝓡 3) ThreeSpace) {η : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ 1 / 40000) (hηeps : 20000 * η ≤ eps)
    (hclose : metricDerivENormSupOn (StandardCap.endNeckMap r eps '' controlledCylinder eps) ⌈eps⁻¹⌉₊
      g StandardCap.metric StandardCap.metric < ENNReal.ofReal η) :
    ∃ nk : SpatialNeck g eps (r • (spherePoint : ThreeSpace)),
      (∀ z : neckBuffer eps, nk.map z.val = (r + z.val.2) • (z.val.1 : ThreeSpace)) ∧
      ∃ K : CompactDomain ThreeSpace,
        K.carrier = Metric.closedBall (0 : ThreeSpace) (r+s) ∧ Nonempty (CapCore K.carrier) ∧
        (0 : ThreeSpace) ∈ interior K.carrier ∧
        frontier K.carrier = range (fun q : Sphere 2 => nk.map (q,s)) ∧
        IsSmoothEmbedding SphereModel ThreeSpaceModel ∞ (fun q : Sphere 2 => nk.map (q,s)) ∧
        (∀ q : Sphere 2, ∀ t : ℝ, s+t ∈ Ioo (-eps⁻¹) eps⁻¹ →
          (nk.map (q,s+t) ∈ K.carrier ↔ t ≤ 0)) ∧
        |metricScalarAt g (r • (spherePoint : ThreeSpace)) - 1| ≤ 4323 * η := by
  obtain ⟨old, hold, K, hK, hmodel, hzero, hfront, hsmooth, hscalar, hside, hdist⟩ :=
    exists_spatial_neck_closed_ball_frontier heps hepssmall hr hs
  obtain ⟨nk, hnk, hcenter⟩ := exists_end_spatialNeck_of_metric_close r eps heps hepssmall
    hr g hη hηsmall hηeps hclose
  have hmap (q : Sphere 2) (t : ℝ) (ht : t ∈ Ioo (-eps⁻¹) eps⁻¹) :
      nk.map (q,t) = old.map (q,t) := by
    let z : neckBuffer eps := ⟨(q,t),by constructor <;> linarith only [ht.1,ht.2]⟩
    exact (hnk z).trans (hold z).symm
  refine ⟨nk,hnk,K,hK,hmodel,hzero,?_,?_,?_,hcenter⟩
  · exact hfront.trans (congrArg range (funext (fun q => (hmap q s hs).symm)))
  · exact nk.isSmoothEmbedding_level (abs_lt.mpr hs)
  · intro q t ht
    rw [hmap q (s+t) ht]
    exact hside q t ht

end DifferentialGeometry.RicciFlow.StandardCap
