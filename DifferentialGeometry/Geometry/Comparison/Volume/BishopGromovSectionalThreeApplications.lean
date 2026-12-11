module

public import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovSectionalThree
public import DifferentialGeometry.Geometry.Metric.Euclidean.Curvature
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry.Geometry.Curvature

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

private local instance : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
    (fun x : EuclideanSpace ℝ (Fin 3) => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
  ⟨euclideanMetric.inner, euclideanMetric.contMDiff.continuous, by intro x v w; rfl⟩

private theorem sectionalThree_euclidean_norm :
    DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) := by
  intro x v
  rw [eNorm_tangentSpace_vectorSpace, ← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

theorem sectionalThree_euclidean_sec (x : EuclideanSpace ℝ (Fin 3)) :
    SectionalBoundedBelowAt (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) x 0 := by
  intro v w
  simp only [zero_mul, metricRm04StandardAt_apply, euclideanMetric_metricRm04At_eq_zero,
    zero_apply, le_refl]

theorem sectionalThree_euclidean_volume_ratio :
    0 < (AsymptoticVolumeRatio.ballVolume (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) 0 1).toReal ∧
      0 < (AsymptoticVolumeRatio.ballVolume (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) 0 2).toReal ∧
      AsymptoticVolumeRatio.ballVolume (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) 0 1 < ⊤ ∧
      AsymptoticVolumeRatio.ballVolume (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) 0 2 < ⊤ ∧
      (AsymptoticVolumeRatio.ballVolume (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) 0 2).toReal /
        (AsymptoticVolumeRatio.ballVolume (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) 0 1).toReal ≤ 8 := by
  have hsec : ∀ q ∈ riemannianBallOf
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) 0 2,
      SectionalBoundedBelowAt (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) q (-0) := by
    intro q _hq
    simpa only [neg_zero] using sectionalThree_euclidean_sec q
  obtain ⟨hs, hR, hsfin, hRfin, hratio, _hlower⟩ :=
    localBishopGromov_relative_ratios_sectional_three
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) sectionalThree_euclidean_norm
      (by simp) 0 (κ := 0) (s := 1) (R := 2) (by norm_num)
      (by norm_num) (by norm_num) hsec
  refine ⟨hs, hR, hsfin, hRfin, ?_⟩
  norm_num only [neg_zero] at hratio
  rw [Volume.Model.modelVolume_zero 3 2 (by norm_num), Volume.Model.modelVolume_zero 3 1 (by norm_num)] at hratio
  have hfactor : Volume.Model.euclideanUnitBallVolume 3 * 2 ^ 3 /
      (Volume.Model.euclideanUnitBallVolume 3 * 1 ^ 3) = (8 : ℝ) := by
    have hc := (Volume.Model.euclideanUnitBallVolume_pos 3).ne'
    field_simp
    norm_num
  simpa only [hfactor] using hratio

theorem sectionalThree_euclidean_negative_parameter :
    AsymptoticVolumeRatio.ballVolume (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) 0 2 *
        ENNReal.ofReal (Volume.Model.modelVolume (-1) 3 1) ≤
      ENNReal.ofReal (Volume.Model.modelVolume (-1) 3 2) *
        AsymptoticVolumeRatio.ballVolume (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) 0 1 := by
  apply localBishopGromov_cross_sectional_three
    (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) sectionalThree_euclidean_norm
    (by simp) 0 (R₀ := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro q _hq
  exact (sectionalThree_euclidean_sec q).mono (by norm_num)

end DifferentialGeometry.Geometry.Comparison.Volume
