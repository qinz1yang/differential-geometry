module

public import DifferentialGeometry.Geometry.Neck.SpatialCylindricalChart
public import DifferentialGeometry.Geometry.Neck.SpatialFixedRecentering
public import DifferentialGeometry.Geometry.Neck.SpatialRegionBall

public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff _root_.Topology ENNReal

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eta : ℝ} {v : M}

omit [T2Space M] in
theorem SpatialNeck.edist_axial_le (nk : SpatialNeck g eta v) (heta : eta ≤ 1 / 50)
    (θ : Sphere 2) {a b : ℝ} (ha : |a| < eta⁻¹) (hb : |b| < eta⁻¹) :
    riemannianEDistOf g (nk.map (θ, a)) (nk.map (θ, b)) ≤
      ENNReal.ofReal ((101 / 100) * |a - b| / Real.sqrt (metricScalarAt g v)) := by
  have hη := nk.eps_pos
  refine (nk.edist_same_fiber_le θ (abs_lt.mp ha) (abs_lt.mp hb)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hs : Real.sqrt (1 + eta) ≤ 101 / 100 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith)
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)

theorem SpatialNeck.ofReal_le_edist_of_level_gap (nk : SpatialNeck g eta v)
    (heta : 13000 * eta < 1 / 11) (θ0 θ1 : Sphere 2) {a b : ℝ} (ha : |a| ≤ 1)
    (hab : a + 1 ≤ b) (hb : b ≤ 3) :
    ENNReal.ofReal ((4 / 5) / Real.sqrt (metricScalarAt g v)) ≤
      riemannianEDistOf g (nk.map (θ0, a)) (nk.map (θ1, b)) := by
  have hη := nk.eps_pos
  have hηs : eta < 1 / 143000 := by linarith
  have hinv : (143000 : ℝ) < eta⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hη]
    linarith
  have hshift : |a| * eta ≤ 1 / 2 := by nlinarith [abs_nonneg a]
  obtain ⟨out, -, hmap⟩ := DifferentialGeometry.Geometry.Neck.SpatialNeck.exists_at_coordinate_of_tolerance nk heta le_rfl θ0 hshift
  have hα : 0 < 13000 * eta := by positivity
  have hαinv : (9 / 10 : ℝ) < (13000 * eta)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hα]
    linarith
  have hball := out.ball_subset_image_slab (r := 9 / 10) (by norm_num) hαinv
  have hwa : ((θ0, a) : Cylinder) ∈ univ ×ˢ Ioo (-eta⁻¹) eta⁻¹ :=
    ⟨mem_univ _, abs_lt.mp (by linarith)⟩
  have hQv := nk.Q_pos
  have hQz := out.Q_pos
  have hratio := (nk.scalar_bounds_on_image_window ⟨(θ0, a), hwa, rfl⟩).2
  have hsα : (19 / 20 : ℝ) ≤ Real.sqrt (1 - 13000 * eta) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hsz : Real.sqrt (metricScalarAt g (nk.map (θ0, a))) ≤
      (51 / 50) * Real.sqrt (metricScalarAt g v) := by
    have h1 : metricScalarAt g (nk.map (θ0, a)) ≤ (51 / 50) ^ 2 * metricScalarAt g v := by
      nlinarith
    calc Real.sqrt (metricScalarAt g (nk.map (θ0, a)))
        ≤ Real.sqrt ((51 / 50) ^ 2 * metricScalarAt g v) := Real.sqrt_le_sqrt h1
      _ = (51 / 50) * Real.sqrt (metricScalarAt g v) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsv : 0 < Real.sqrt (metricScalarAt g v) := Real.sqrt_pos.mpr hQv
  have hszp : 0 < Real.sqrt (metricScalarAt g (nk.map (θ0, a))) := Real.sqrt_pos.mpr hQz
  have hnum : (4 / 5) / Real.sqrt (metricScalarAt g v) ≤
      9 / 10 * Real.sqrt (1 - 13000 * eta) / Real.sqrt (metricScalarAt g (nk.map (θ0, a))) := by
    rw [div_le_div_iff₀ hsv hszp]
    nlinarith
  apply le_of_not_gt
  intro hlt
  have hy : nk.map (θ1, b) ∈ riemannianBallOf g (nk.map (θ0, a))
      (9 / 10 * Real.sqrt (1 - 13000 * eta) /
        Real.sqrt (metricScalarAt g (nk.map (θ0, a)))) :=
    hlt.trans_le (ENNReal.ofReal_le_ofReal hnum)
  obtain ⟨⟨θ2, s⟩, hs, heq⟩ := hball hy
  rw [DifferentialGeometry.Geometry.Neck.SpatialNeck.translated_map_apply nk θ0 out hmap] at heq
  have hsrc1 : ((θ2, a + s) : Cylinder) ∈ nk.map.source :=
    DifferentialGeometry.Geometry.Neck.SpatialNeck.mem_source nk θ2 (by
      rw [abs_lt]
      have := abs_le.mp ha
      constructor <;> linarith [hs.2.1, hs.2.2])
  have hsrc2 : ((θ1, b) : Cylinder) ∈ nk.map.source :=
    DifferentialGeometry.Geometry.Neck.SpatialNeck.mem_source nk θ1 (by
      rw [abs_lt]
      have := abs_le.mp ha
      constructor <;> linarith)
  have h := congrArg Prod.snd (DifferentialGeometry.Geometry.Neck.SpatialNeck.map_inj nk hsrc1 hsrc2 heq)
  change a + s = b at h
  linarith [hs.2.2]

end DifferentialGeometry.Geometry.Neck
