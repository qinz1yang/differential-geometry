module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Comparison.Volume

open _root_.Bundle Filter Set MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance ballGrowthMeasurable : MeasurableSpace M := borel M
private local instance ballGrowthBorel : BorelSpace M := ⟨rfl⟩

protected theorem asymptoticVolumeRatio_lower_of_ball_volume_lower
    (g : SmoothRiemannianMetric I M) (p : M) (v : ℝ≥0∞)
    (hvolume : ∀ r : ℝ, 0 < r →
      v * ENNReal.ofReal (r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r)) :
    v / DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E) ≤
      DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) g p := by
  let n := Module.finrank ℝ E
  let omega := DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume n
  have homega0 : omega ≠ 0 := (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_pos n).ne'
  have homegat : omega ≠ ⊤ := DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_ne_top n
  change v / omega ≤ ⨅ (r : ℝ) (_ : 0 < r), DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio g p r
  refine le_iInf fun r => le_iInf fun hr => ?_
  have hp0 : ENNReal.ofReal (r ^ n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hr n)).ne'
  change v / omega ≤ riemannianVolumeMeasure (I := I) (M := M) g
    (riemannianBallOf g p r) / (omega * ENNReal.ofReal (r ^ n))
  apply (ENNReal.le_div_iff_mul_le (Or.inl (mul_ne_zero homega0 hp0))
    (Or.inl (ENNReal.mul_ne_top homegat ENNReal.ofReal_ne_top))).2
  calc
    v / omega * (omega * ENNReal.ofReal (r ^ n)) =
        (v / omega * omega) * ENNReal.ofReal (r ^ n) := (mul_assoc _ _ _).symm
    _ = v * ENNReal.ofReal (r ^ n) := by rw [ENNReal.div_mul_cancel homega0 homegat]
    _ ≤ _ := hvolume r hr

theorem noncompact_of_positive_ball_volume_lower [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (p : M) (v : ℝ≥0∞) (hv : v ≠ 0)
    (hvolume : ∀ r : ℝ, 0 < r →
      v * ENNReal.ofReal (r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r)) :
    NoncompactSpace M := by
  constructor
  intro hcompact
  let _ : CompactSpace M := ⟨hcompact⟩
  let mu := riemannianVolumeMeasure (I := I) (M := M) g
  let _ : IsFiniteMeasure mu :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  let n := Module.finrank ℝ E
  have hpow : Tendsto (fun r : ℝ => r ^ n) atTop atTop :=
    tendsto_pow_atTop (NeZero.ne n)
  have hlim : Tendsto (fun r : ℝ => v * ENNReal.ofReal (r ^ n)) atTop (𝓝 ⊤) := by
    simpa only [ENNReal.mul_top hv, Function.comp_def] using
      ENNReal.Tendsto.const_mul (a := v) (ENNReal.tendsto_ofReal_atTop.comp hpow)
        (Or.inl ENNReal.top_ne_zero)
  have htop : (⊤ : ℝ≥0∞) ≤ mu univ := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (hvolume r hr).trans (measure_mono (subset_univ _))
  exact (measure_lt_top mu univ).not_ge htop


theorem le_ballVolume_of_div_le_ratio (g : SmoothRiemannianMetric I M) (x : M)
    {v : ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (h : v / DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E) ≤ DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio g x r) :
    v * ENNReal.ofReal (r ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g x r) := by
  set n := Module.finrank ℝ E
  set om := DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume n
  have hom0 : om ≠ 0 := (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_pos n).ne'
  have homt : om ≠ ⊤ := DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_ne_top n
  have hr0 : ENNReal.ofReal (r ^ n) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr n)).ne'
  have hd0 : om * ENNReal.ofReal (r ^ n) ≠ 0 := mul_ne_zero hom0 hr0
  have hdt : om * ENNReal.ofReal (r ^ n) ≠ ⊤ := ENNReal.mul_ne_top homt ENNReal.ofReal_ne_top
  unfold DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio at h
  have h2 := (ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl hdt)).mp h
  calc v * ENNReal.ofReal (r ^ n) = v / om * (om * ENNReal.ofReal (r ^ n)) := by
        rw [← mul_assoc, ENNReal.div_mul_cancel hom0 homt]
    _ ≤ _ := h2
end DifferentialGeometry.Geometry.Comparison.Volume

end
