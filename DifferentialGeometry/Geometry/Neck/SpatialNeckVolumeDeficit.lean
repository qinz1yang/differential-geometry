module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Comparison.Volume.AsymptoticVolumeRatio
public import DifferentialGeometry.Geometry.Measure.RoundCylinderVolume
public import DifferentialGeometry.Geometry.Neck.BallVolume
public import DifferentialGeometry.Geometry.Neck.SpatialOverlap

public section


set_option autoImplicit false
noncomputable section

open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Neck

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {p : M}

omit [SigmaCompactSpace M] in
theorem spatialNeck_scaledBall_subset_cylinderImage (nk : Geometry.Neck.SpatialNeck g eps p)
    (heps : eps ≤ 1 / 100) :
    riemannianBallOf (scaleMetric (metricScalarAt g p) nk.Q_pos g) p 30 ⊆
      nk.map '' (univ ×ˢ Icc (-60 : ℝ) 60) := by
  have hbuffer : (60 : ℝ) < eps⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num : (0 : ℝ) < 60) nk.eps_pos]
    norm_num
    linarith
  simpa only [show (60 : ℝ) / 2 = 30 by norm_num] using
    nk.ball_subset_closed_slab (by norm_num : (0 : ℝ) < 60) hbuffer

theorem spatialNeck_scaledBallVolume_le_half_euclideanBallVolume (nk : Geometry.Neck.SpatialNeck g eps p)
    (heps : eps ≤ 1 / 100) :
    ballVolume (scaleMetric (metricScalarAt g p) nk.Q_pos g) p 30 ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume * 30 ^ 3) := by
  let V : Set Geometry.Neck.Cylinder := univ ×ˢ Ioo (-eps⁻¹) eps⁻¹
  let K : Set Geometry.Neck.Cylinder := univ ×ˢ Icc (-60 : ℝ) 60
  have hbuffer : (60 : ℝ) < eps⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num : (0 : ℝ) < 60) nk.eps_pos]
    norm_num
    linarith
  have hKV : K ⊆ V := by
    intro z hz
    exact ⟨hz.1, (neg_lt_neg hbuffer).trans_le hz.2.1, hz.2.2.trans_lt hbuffer⟩
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hvol := nk.comparison.volume_image_le nk.map (by simp : (0 : ℝ) ∈ ({0} : Set ℝ))
    nk.eps_pos.le (by linarith [nk.eps_small])
    (isOpen_univ.prod isOpen_Ioo) Subset.rfl nk.domain hK hKV
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  rw [hdim] at hvol
  have hfactor : Real.sqrt ((1 + eps) ^ 3) ≤ 3 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num, ?_⟩
    have hc := pow_le_pow_left₀ (by linarith [nk.eps_pos] : 0 ≤ 1 + eps)
      (show 1 + eps ≤ 2 by linarith [nk.eps_small]) 3
    norm_num at hc ⊢
    linarith
  have hmodel : riemannianVolumeMeasure Geometry.Neck.CylinderModel Geometry.Neck.Cylinder (nk.cylinder.metric 0) K =
      ENNReal.ofReal (960 * Real.pi) := by
    rw [Geometry.Neck.CylinderReference.metric_zero_eq_roundCylinder]
    rw [Geometry.Measure.riemannianVolumeMeasure_roundCylinder_interval]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * Real.pi)]
    congr 1
    norm_num
    ring
  calc
    ballVolume (scaleMetric (metricScalarAt g p) nk.Q_pos g) p 30
      ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M (scaleMetric (metricScalarAt g p) nk.Q_pos g)
          (nk.map '' K) := measure_mono (spatialNeck_scaledBall_subset_cylinderImage nk heps)
    _ ≤ ENNReal.ofReal (Real.sqrt ((1 + eps) ^ 3)) *
          riemannianVolumeMeasure Geometry.Neck.CylinderModel Geometry.Neck.Cylinder (nk.cylinder.metric 0) K := hvol
    _ ≤ ENNReal.ofReal 3 * ENNReal.ofReal (960 * Real.pi) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hfactor) hmodel.le
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume * 30 ^ 3) := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
      apply ENNReal.ofReal_le_ofReal
      dsimp [CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume]
      nlinarith [Real.pi_pos]

theorem spatialNeck_ballVolume_le_half_euclideanBallVolume (nk : Geometry.Neck.SpatialNeck g eps p)
    (heps : eps ≤ 1 / 100) :
    ballVolume g p (30 / Real.sqrt (metricScalarAt g p)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume *
        (30 / Real.sqrt (metricScalarAt g p)) ^ 3) := by
  have hs : 0 < Real.sqrt (metricScalarAt g p) := Real.sqrt_pos.mpr nk.Q_pos
  have h := spatialNeck_scaledBallVolume_le_half_euclideanBallVolume nk heps
  have hrad : Real.sqrt (metricScalarAt g p) *
      (30 / Real.sqrt (metricScalarAt g p)) = 30 := by field_simp
  change riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M (scaleMetric (metricScalarAt g p) nk.Q_pos g)
    (riemannianBallOf (scaleMetric (metricScalarAt g p) nk.Q_pos g) p 30) ≤ _ at h
  rw [← hrad, riemannianBallOf_scaleMetric, volume_scale_apply] at h
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp
  rw [hdim] at h
  have hright : ENNReal.ofReal ((1 / 2 : ℝ) * CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume *
      (Real.sqrt (metricScalarAt g p) * (30 / Real.sqrt (metricScalarAt g p))) ^ 3) =
      ENNReal.ofReal (Real.sqrt (metricScalarAt g p)) ^ 3 *
        ENNReal.ofReal ((1 / 2 : ℝ) * CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume *
          (30 / Real.sqrt (metricScalarAt g p)) ^ 3) := by
    rw [← ENNReal.ofReal_pow hs.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hright] at h
  exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hs).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mp h

end DifferentialGeometry.Geometry.Neck
