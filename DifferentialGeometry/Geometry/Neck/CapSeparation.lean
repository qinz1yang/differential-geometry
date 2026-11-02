import DifferentialGeometry.Geometry.Neck.ProductCapExclusion
import DifferentialGeometry.Geometry.Neck.SpatialOverlap
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Neck.SpatialChart
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Curvature.ProductGraphPerturbation
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Geometry.Metric.Product
import DifferentialGeometry.Geometry.Metric.RoundCylinder
import DifferentialGeometry.Geometry.Metric.Scaling
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
import DifferentialGeometry.Geometry.Neck.Spatial
import DifferentialGeometry.Topology.Homotopy.LoopModel

noncomputable section
open Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery.Topology
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric ThreeSpaceModel M} {p : M} {eps : ℝ}

private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
private local instance : ConnectedSpace (Sphere 2) :=
  isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num)
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))

theorem SpatialNeck.interior_eq_empty_of_frontier_neck_in_neck_chart
    (cut : SpatialNeck g eps p) {epsb : ℝ} {pb : M}
    (boundary : SpatialNeck g epsb pb) (hb : epsb ≤ 1 / 1000)
    {s : ℝ} (hs : s ∈ Ioo (-epsb⁻¹) epsb⁻¹)
    {K : Set M} (hK : IsCompact K)
    (hcapture : K ⊆ cut.cylindricalChart.target)
    (hfront : frontier K = range (fun z : Sphere 2 => boundary.map (z, s)))
    (hsmall : 720 * eps < (metricScalarAt g pb / metricScalarAt g p) / 16) :
    interior K = ∅ := by
  let h := DifferentialGeometry.scaleMetric 2 (by norm_num)
    (Geometry.roundMetric (E := ThreeSpace) (n := 2))
  have hprod : Geometry.Metric.roundCylinderMetric (E := ThreeSpace) (n := 2) =
      h.prod (euclideanMetric (E := ℝ)) := rfl
  let gQ := DifferentialGeometry.scaleMetric (metricScalarAt g p) cut.Q_pos g
  have heps : eps ≤ 1 / 4 := cut.eps_small.le.trans (by norm_num)
  have hratio : metricScalarAt gQ pb = metricScalarAt g pb / metricScalarAt g p := by
    rw [metricScalarAt_scaleMetric]
    ring
  apply (boundary.scaleMetric (metricScalarAt g p) cut.Q_pos).interior_eq_empty_of_frontier_in_product_chart
    hb hs h (by simp) cut.cylindricalChart.domain cut.cylindricalChart.target
      cut.cylindricalChart.chart hK hcapture hfront heps
      (by rw [hratio]; exact hsmall)
  intro y _ m hm
  have hh := cut.cylindricalChart_metricCloseOn
    (cut.cylindricalChart.chart.symm y) (mem_univ _) m hm
  rw [hprod] at hh
  exact hh

section

open DifferentialGeometry.CheegerGromovCompactness

theorem SpatialNeck.interior_eq_empty_of_frontier_sectional_lower_bound
    (cut : SpatialNeck g eps p)
    (f : Sphere 2 → M) (hf : IsSmoothEmbedding SphereModel ThreeSpaceModel ∞ f)
    {K : Set M} (hK : IsCompact K)
    (hcapture : K ⊆ cut.cylindricalChart.target) (hfront : frontier K = range f)
    {b : ℝ} (hsmall : 720 * eps < b / metricScalarAt g p)
    (hsec : ∀ (z : Sphere 2) (u v : TangentSpace SphereModel z),
      b * (g.inner (f z) (mfderiv SphereModel ThreeSpaceModel f z u) (mfderiv SphereModel ThreeSpaceModel f z u) *
        g.inner (f z) (mfderiv SphereModel ThreeSpaceModel f z v) (mfderiv SphereModel ThreeSpaceModel f z v) -
        (g.inner (f z) (mfderiv SphereModel ThreeSpaceModel f z u) (mfderiv SphereModel ThreeSpaceModel f z v)) ^ 2) ≤
      metricRm04StandardAt g (f z) (mfderiv SphereModel ThreeSpaceModel f z u) (mfderiv SphereModel ThreeSpaceModel f z v)
        (mfderiv SphereModel ThreeSpaceModel f z v) (mfderiv SphereModel ThreeSpaceModel f z u)) : interior K = ∅ := by
  let h := DifferentialGeometry.scaleMetric 2 (by norm_num)
    (Geometry.roundMetric (E := ThreeSpace) (n := 2))
  have hprod : Geometry.Metric.roundCylinderMetric (E := ThreeSpace) (n := 2) =
      h.prod (euclideanMetric (E := ℝ)) := rfl
  let Q := metricScalarAt g p
  let gQ := DifferentialGeometry.scaleMetric Q cut.Q_pos g
  have heps : eps ≤ 1 / 4 := cut.eps_small.le.trans (by norm_num)
  apply interior_eq_empty_of_frontier_sectional_lower_bound_in_product_chart
    (g := gQ) f hf h (by simp) (by simp) cut.cylindricalChart.domain cut.cylindricalChart.target
    cut.cylindricalChart.chart hK hcapture hfront heps hsmall
  · intro y _ m hm
    have hh := cut.cylindricalChart_metricCloseOn
      (cut.cylindricalChart.chart.symm y) (mem_univ _) m hm
    rw [hprod] at hh
    exact hh
  · intro z u v
    change (b / Q) *
      (gQ.inner (f z) (mfderiv SphereModel ThreeSpaceModel f z u) (mfderiv SphereModel ThreeSpaceModel f z u) *
        gQ.inner (f z) (mfderiv SphereModel ThreeSpaceModel f z v) (mfderiv SphereModel ThreeSpaceModel f z v) -
        (gQ.inner (f z) (mfderiv SphereModel ThreeSpaceModel f z u) (mfderiv SphereModel ThreeSpaceModel f z v)) ^ 2) ≤ _
    simp only [gQ, scaleMetric_inner, metricRmStandard_scale]
    have hQ : Q ≠ 0 := cut.Q_pos.ne'
    have heq (a d e : ℝ) : (b / Q) * (Q * a * (Q * d) - (Q * e) ^ 2) =
        Q * (b * (a * d - e ^ 2)) := by field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_left (hsec z u v) cut.Q_pos.le

end

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
