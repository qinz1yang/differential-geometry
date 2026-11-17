module

public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio
public import DifferentialGeometry.Geometry.Comparison.Volume.SmallBallRatio

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open _root_.Bundle _root_.Manifold Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Comparison.Volume
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

section Static

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] [ConnectedSpace M]

private local instance halfScaleMeasurable : MeasurableSpace M := borel M
private local instance halfScaleBorel : BorelSpace M := ⟨rfl⟩

theorem exists_ball_volume_eq_half_euclidean
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete (I := I) g)
    (p : M)
    (hunit : riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p 1) <
      DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E) / 2) :
    ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p delta) =
        (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E) / 2) *
          ENNReal.ofReal (delta ^ Module.finrank ℝ E) := by
  let n := Module.finrank ℝ E
  let omega := DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume n
  let theta : ℝ → ℝ := fun r =>
    (riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r)).toReal / r ^ n
  have homega : 0 < omega.toReal :=
    ENNReal.toReal_pos (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_pos n).ne' (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_ne_top n)
  have hhalftop : omega / 2 ≠ ⊤ :=
    ENNReal.div_ne_top (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_ne_top n) (by norm_num)
  have hunitfinite :
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p 1) ≠ ⊤ :=
    ne_top_of_le_ne_top hhalftop hunit.le
  have htheta_one : theta 1 < omega.toReal / 2 := by
    have hreal := (ENNReal.toReal_lt_toReal hunitfinite hhalftop).2 hunit
    simpa only [theta, one_pow, div_one, ENNReal.toReal_div, ENNReal.toReal_ofNat] using hreal
  have hlimit : Tendsto theta (𝓝[>] (0 : ℝ)) (𝓝 omega.toReal) :=
    tendsto_riemannianBallOf_realVolume_div_pow_nhdsGT_zero g hcomplete p
  have hnear : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), omega.toReal / 2 < theta r :=
    hlimit.eventually (Ioi_mem_nhds (half_lt_self homega))
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 1 :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
  obtain ⟨a, ha, htheta_a⟩ := (hsmall.and hnear).exists
  have hcontinuous : ContinuousOn theta (Set.Icc a 1) := by
    intro r hr
    exact (continuousAt_riemannianBallOf_realVolume_div_pow g hcomplete p
      (ha.1.trans_le hr.1)).continuousWithinAt
  obtain ⟨delta, hdelta, hequal⟩ :=
    intermediate_value_Icc' ha.2.le hcontinuous ⟨htheta_one.le, htheta_a.le⟩
  have hdelta_pos : 0 < delta := ha.1.trans_le hdelta.1
  have hdelta_lt : delta < 1 := by
    by_contra hn
    have hdelta_one : delta = 1 := le_antisymm hdelta.2 (le_of_not_gt hn)
    rw [hdelta_one] at hequal
    exact htheta_one.ne hequal
  have hdeltafinite :
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p delta) ≠ ⊤ :=
    ne_top_of_le_ne_top hunitfinite
      (measure_mono (riemannianBallOf_mono (I := I) g p hdelta.2))
  have hrealEqual :
      (riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p delta)).toReal =
        (omega.toReal / 2) * delta ^ n :=
    (div_eq_iff (pow_ne_zero _ hdelta_pos.ne')).1 hequal
  refine ⟨delta, hdelta_pos, hdelta_lt, ?_⟩
  apply (ENNReal.toReal_eq_toReal_iff' hdeltafinite
    (ENNReal.mul_ne_top hhalftop ENNReal.ofReal_ne_top)).1
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (pow_nonneg hdelta_pos.le _)] using hrealEqual

end Static

end VolumeComparison
end Riemannian
end Geometry
end DifferentialGeometry
