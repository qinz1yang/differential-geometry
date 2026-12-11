module

public import DifferentialGeometry.Geometry.Metric.Collar.CollarDiameter
public import DifferentialGeometry.Geometry.Neck.CylinderReference

public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Metric.Collar
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem _root_.DifferentialGeometry.Geometry.Neck.collarEDist_triangle (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (x y z : M) :
    riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x z ≤
      riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x y + riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y z := by
  let : Bundle.RiemannianBundle (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_triangle

omit [T2Space M] [SigmaCompactSpace M] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem _root_.DifferentialGeometry.Geometry.Neck.collarEDist_comm (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (x y : M) :
    riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x y = riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y x := by
  let : Bundle.RiemannianBundle (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_comm

omit [T2Space M] [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Neck.exists_uniform_collar_band_diameter_of_axis :
    ∃ D : ℝ, 0 < D ∧ ∀ (C : Geometry.Neck.CylinderReference) (h : ℝ → SmoothRiemannianMetric Geometry.Neck.CylinderModel Geometry.Neck.Cylinder)
      (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (F : PartialDiffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Geometry.Neck.Cylinder M ∞)
      (U : Set Geometry.Neck.Cylinder) (times : Set ℝ) (order : ℕ) (eps V : ℝ),
      DifferentialGeometry.Geometry.Neck.MetricComparisonOn h g F U times order eps → h 0 = C.metric 0 → 0 ≤ eps → eps ≤ 1 →
      0 ∈ times → U ⊆ F.source → univ ×ˢ Icc (-10 : ℝ) 10 ⊆ U → 0 ≤ V →
      (∀ (p : Sphere 2) (z : ℝ), z ∈ Icc (-10 : ℝ) 10 →
        riemannianEDistOf (g 0) (F (p, z)) (F (p, 0)) ≤ ENNReal.ofReal V) →
      ∀ v ∈ F '' (univ ×ˢ Icc (-10 : ℝ) 10), ∀ w ∈ F '' (univ ×ˢ Icc (-10 : ℝ) 10),
        riemannianEDistOf (g 0) v w ≤ ENNReal.ofReal (D + 2 * V) := by
  obtain ⟨D, hD, hsection⟩ := exists_uniform_collar_section_diameter (M := M)
  refine ⟨D, hD, ?_⟩
  intro C h g F U times order eps V cmp hmetric heps heps1 hzero hsource hslab hV haxis
    v hv w hw
  have hlevel : ∀ y : Sphere 2, (y, (0 : ℝ)) ∈ U :=
    fun y => hslab ⟨mem_univ _, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨vx, hvx, rfl⟩ := hv
  obtain ⟨wx, hwx, rfl⟩ := hw
  have hvV : riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g 0) (F vx) (F (vx.1, 0)) ≤ ENNReal.ofReal V :=
    haxis vx.1 vx.2 hvx.2
  have hwV : riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g 0) (F (wx.1, 0)) (F wx) ≤ ENNReal.ofReal V :=
    (_root_.DifferentialGeometry.Geometry.Neck.collarEDist_comm (g 0) (F (wx.1, 0)) (F wx)).trans_le (haxis wx.1 wx.2 hwx.2)
  have hsec := hsection C h g F U times order eps 0 cmp hmetric heps heps1 hzero hsource hlevel
    vx.1 wx.1
  have htri := _root_.DifferentialGeometry.Geometry.Neck.collarEDist_triangle (g 0) (F vx) (F (vx.1, 0)) (F wx)
  have htri' := _root_.DifferentialGeometry.Geometry.Neck.collarEDist_triangle (g 0) (F (vx.1, 0)) (F (wx.1, 0)) (F wx)
  have hstep : riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g 0) (F vx) (F (vx.1, 0)) +
      riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g 0) (F (vx.1, 0)) (F wx) ≤
      ENNReal.ofReal V + (ENNReal.ofReal D + ENNReal.ofReal V) :=
    add_le_add hvV (htri'.trans (add_le_add hsec hwV))
  have hsum : ENNReal.ofReal V + (ENNReal.ofReal D + ENNReal.ofReal V) =
      ENNReal.ofReal (D + 2 * V) := by
    rw [← add_assoc, ← ENNReal.ofReal_add hV hD.le,
      ← ENNReal.ofReal_add (by linarith : (0 : ℝ) ≤ V + D) hV]
    congr 1
    ring
  exact htri.trans (hstep.trans hsum.le)

end DifferentialGeometry.Geometry.Neck
