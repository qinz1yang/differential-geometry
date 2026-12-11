module

public import DifferentialGeometry.Geometry.Neck.SpatialRecentering
public import DifferentialGeometry.Geometry.Neck.SpatialCylindricalChart
public import DifferentialGeometry.Geometry.Neck.SpatialRegionBall
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

private theorem exists_spatialNeck_at_coordinate_of_tolerance
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {p : M} {eps alpha a : ℝ}
    (nk : SpatialNeck g eps p) (hsmall : alpha < 1 / 11)
    (hreserve : 13000 * eps ≤ alpha) (u : Sphere 2)
    (hshift : |a| * eps ≤ 1 / 2) :
    Nonempty (SpatialNeck g alpha (nk.map (u, a))) := by
  have heps : eps < 1 := by linarith [nk.eps_small]
  have htwice : 2 * eps ≤ alpha := by linarith [nk.eps_pos]
  have halpha : 0 < alpha := lt_of_lt_of_le (mul_pos (by norm_num) nk.eps_pos) htwice
  have hratio : eps / alpha ≤ 1 / 2 :=
    (div_le_iff₀ halpha).mpr (by linarith)
  have hfit : |a| + alpha⁻¹ ≤ eps⁻¹ := by
    rw [inv_eq_one_div eps]
    apply (le_div_iff₀ nk.eps_pos).mpr
    calc
      (|a| + alpha⁻¹) * eps = |a| * eps + eps / alpha := by ring
      _ ≤ 1 := by linarith
  have habs : |a| < eps⁻¹ := by
    rw [inv_eq_one_div]
    apply (lt_div_iff₀ nk.eps_pos).mpr
    linarith
  have hwindow : (u, a) ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ :=
    ⟨mem_univ _, abs_lt.mp habs⟩
  have hroot : Real.sqrt 3 ≤ 2 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hrootmul : (4323 * eps) * Real.sqrt 3 ≤ (4323 * eps) * 2 :=
    mul_le_mul_of_nonneg_left hroot (mul_nonneg (by norm_num) nk.eps_pos.le)
  have hsq : eps ^ 2 ≤ eps := by nlinarith [nk.eps_pos]
  have hbudget : (1 + 4323 * eps) * eps + (4323 * eps) * Real.sqrt 3 ≤ alpha := by
    nlinarith
  exact (nk.exists_at_coordinate_of_scalar_close hsmall hbudget u hfit
    (nk.abs_scalar_ratio_sub_one_le hwindow)).elim (fun out _ => ⟨out⟩)

theorem exists_neck_of_tendsto_centers
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) {ι : Type*} {l : Filter ι} [l.NeBot]
    {x : ι → M} {p : M} (hx : Tendsto x l (𝓝 p))
    {eps alpha : ℝ} (hsmall : alpha < 1 / 11) (hreserve : 13000 * eps ≤ alpha)
    (hnecks : ∀ᶠ n in l, Nonempty (SpatialNeck g eps (x n))) :
    Nonempty (SpatialNeck g alpha p) := by
  obtain ⟨n, hn⟩ := hnecks.exists
  obtain ⟨nk⟩ := hn
  have heps := nk.eps_pos
  have heps1 : eps < 1 := nk.eps_small.trans (by norm_num)
  let B := max (metricScalarAt g p) 0 + 1
  have hB : 0 < B := by dsimp only [B]; linarith [le_max_right (metricScalarAt g p) 0]
  have hRpB : metricScalarAt g p < B := by
    dsimp only [B]
    linarith [le_max_left (metricScalarAt g p) 0]
  have hscalar : ∀ᶠ n in l, metricScalarAt g (x n) < B :=
    ((metricScalar_smooth g).continuous.tendsto p |>.comp hx).eventually (Iio_mem_nhds hRpB)
  let r := Real.sqrt (1 - eps) / Real.sqrt B
  have hr : 0 < r := div_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr hB)
  have hdist : ∀ᶠ n in l, riemannianEDistOf g (x n) p < ENNReal.ofReal r := by
    have hc : Tendsto (fun y : M => riemannianEDistOf g p y)
        (𝓝 p) (𝓝 (riemannianEDistOf g p p)) :=
      (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist g p).tendsto p
    rw [riemannianEDistOf_self] at hc
    exact ((hc.comp hx).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hr))).mono
      (fun n hn => (riemannianEDistOf_comm g (x n) p).trans_lt hn)
  obtain ⟨n, ⟨nk⟩, hR, hd⟩ := (hnecks.and (hscalar.and hdist)).exists
  have hroot := Real.sqrt_pos.mpr nk.Q_pos
  have hrad : r ≤ Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g (x n)) := by
    apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hroot
    exact Real.sqrt_le_sqrt hR.le
  have hnear : p ∈ riemannianBallOf g (x n)
      (1 * Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g (x n))) := by
    change riemannianEDistOf g (x n) p < ENNReal.ofReal
      (1 * Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g (x n)))
    simpa only [one_mul] using hd.trans_le (ENNReal.ofReal_le_ofReal hrad)
  obtain ⟨⟨q, a⟩, ha, hmap⟩ := nk.ball_subset_image_slab zero_lt_one
    ((one_lt_inv₀ heps).mpr heps1) hnear
  have hshift : |a| * eps ≤ 1 / 2 := by
    have hb : |a| ≤ 1 := abs_le.mpr ha.2
    have hm := mul_le_mul_of_nonneg_right hb heps.le
    linarith [nk.eps_small]
  have hout : Nonempty (SpatialNeck g alpha (nk.map (q, a))) :=
    exists_spatialNeck_at_coordinate_of_tolerance nk hsmall hreserve q hshift
  exact Eq.ndrec (motive := fun y : M => Nonempty (SpatialNeck g alpha y)) hout hmap

end DifferentialGeometry.Geometry.Neck
