module

public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Neck.CylinderReference

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric.Comparison

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff ENNReal

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}

structure SpatialNeck (g : SmoothRiemannianMetric ThreeSpaceModel M) (eps : ℝ) (x : M) where
  eps_pos : 0 < eps
  eps_small : eps < 1 / 11
  Q_pos : 0 < metricScalarAt g x
  cylinder : Geometry.Neck.CylinderReference
  map : PartialDiffeomorph Geometry.Neck.CylinderModel ThreeSpaceModel Cylinder M ∞
  center : Sphere 2
  center_eq : map (center, 0) = x
  domain : Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹ ⊆ map.source
  comparison : MetricComparisonOn (fun _ => cylinder.metric 0)
    (fun _ => scaleMetric (metricScalarAt g x) Q_pos g) map
    (Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹) {0} (⌈eps⁻¹⌉₊) eps

end DifferentialGeometry.Geometry.Neck

end

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] {g : SmoothRiemannianMetric ThreeSpaceModel M} {eps : ℝ} {p : M}

def SpatialNeck.scaleMetric (nk : SpatialNeck g eps p) (c : ℝ) (hc : 0 < c) :
    SpatialNeck (DifferentialGeometry.scaleMetric c hc g) eps p := by
  have hscalar : 0 < metricScalarAt (DifferentialGeometry.scaleMetric c hc g) p := by
    rw [metricScalarAt_scaleMetric]
    exact mul_pos (inv_pos.mpr hc) nk.Q_pos
  refine {
    eps_pos := nk.eps_pos
    eps_small := nk.eps_small
    Q_pos := hscalar
    cylinder := nk.cylinder
    map := nk.map
    center := nk.center
    center_eq := nk.center_eq
    domain := nk.domain
    comparison := ?_ }
  have hnorm : DifferentialGeometry.scaleMetric
      (metricScalarAt (DifferentialGeometry.scaleMetric c hc g) p) hscalar
      (DifferentialGeometry.scaleMetric c hc g) =
      DifferentialGeometry.scaleMetric (metricScalarAt g p) nk.Q_pos g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [scaleMetric_inner, scaleMetric_inner, scaleMetric_inner, metricScalarAt_scaleMetric]
    field_simp
  rw [hnorm]
  exact nk.comparison

@[simp] theorem SpatialNeck.scaleMetric_map (nk : SpatialNeck g eps p) (c : ℝ) (hc : 0 < c) :
    (nk.scaleMetric c hc).map = nk.map := rfl

@[simp] theorem SpatialNeck.scaleMetric_center (nk : SpatialNeck g eps p) (c : ℝ) (hc : 0 < c) :
    (nk.scaleMetric c hc).center = nk.center := rfl

@[simp] theorem SpatialNeck.scaleMetric_cylinder (nk : SpatialNeck g eps p) (c : ℝ) (hc : 0 < c) :
    (nk.scaleMetric c hc).cylinder = nk.cylinder := rfl

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Geometry.Neck

open Set
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff ENNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M]
  {g : SmoothRiemannianMetric ThreeSpaceModel M} {eps eta : ℝ} {x v : M}

theorem SpatialNeck.strip_subset_source
    (neck : SpatialNeck g eps x) :
    Set.univ ×ˢ Set.Icc (-1 : ℝ) 1 ⊆ neck.map.source := by
  refine (Set.prod_mono (subset_refl _) ?_).trans neck.domain
  intro t ht
  have hone : (1 : ℝ) < eps⁻¹ :=
    (one_lt_inv₀ neck.eps_pos).mpr (lt_trans neck.eps_small (by norm_num))
  exact ⟨lt_of_lt_of_le (neg_lt_neg hone) ht.1, lt_of_le_of_lt ht.2 hone⟩

theorem SpatialNeck.centralSlice_eq_range
    (neck : SpatialNeck g eps x) :
    neck.map '' (Set.univ ×ˢ ({0} : Set ℝ)) =
      Set.range (fun c : Sphere 2 => neck.map (c, (0 : ℝ))) := by
  ext w
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq2 : q.2 = 0 := Set.mem_singleton_iff.mp hq.2
    refine ⟨q.1, ?_⟩
    rw [← hq2]
  · rintro ⟨c, rfl⟩
    exact ⟨(c, 0), ⟨trivial, rfl⟩, rfl⟩

theorem SpatialNeck.mem_source (nk : SpatialNeck g eta v) (θ : Sphere 2) {t : ℝ}
    (ht : |t| < eta⁻¹) : ((θ, t) : Cylinder) ∈ nk.map.source :=
  nk.domain ⟨mem_univ _, abs_lt.mp ht⟩

theorem SpatialNeck.map_inj (nk : SpatialNeck g eta v) {z w : Cylinder}
    (hz : z ∈ nk.map.source) (hw : w ∈ nk.map.source) (h : nk.map z = nk.map w) : z = w :=
  nk.map.toPartialEquiv.injOn hz hw h

end DifferentialGeometry.Geometry.Neck
