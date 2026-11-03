module

public import Mathlib.Topology.Algebra.Order.Field
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticVolumeRatio

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Bundle _root_.Manifold Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance avrReverseMeasurable : MeasurableSpace M := borel M
private local instance avrReverseBorel : BorelSpace M := ⟨rfl⟩
local instance avrReverseC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

variable [ConnectedSpace M]

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space (TangentBundle I M)]

theorem asymptoticVolumeRatio_le_of_additive_distance_and_metric_le
    (g h : SmoothRiemannianMetric I M)
    (hgcomplete : RiemannianMetricComplete g) (hhcomplete : RiemannianMetricComplete h)
    (hgRic : RicciBoundedBelow (I := I) g 0) (hhRic : RicciBoundedBelow (I := I) h 0)
    (p : M) {C : ℝ} (hC : 0 ≤ C)
    (hdist : ∀ x : M, (riemannianEDistOf (I := I) g p x).toReal - C ≤
      (riemannianEDistOf (I := I) h p x).toReal)
    (hmetric : ∀ x : M, ∀ v : TangentSpace I x,
      h.inner x v v ≤ g.inner x v v) :
    asymptoticVolumeRatio h p ≤ asymptoticVolumeRatio g p := by
  have hvolume : riemannianVolumeMeasure (I := I) (M := M) h ≤
      riemannianVolumeMeasure (I := I) (M := M) g := by
    simpa only [one_pow, Real.sqrt_one, _root_.ENNReal.ofReal_one, one_smul] using
      volumeMeasure_le g h (Q := 1) one_pos (fun x v => by
        simpa only [one_mul] using hmetric x v)
  have hballs (r : ℝ) : riemannianBallOf h p r ⊆ riemannianBallOf g p (r + C) := by
    intro x hx
    apply (mem_riemannianBallOf_iff_toReal_riemannianEDistOf_lt g p x (r + C)).mpr
    have hxreal := (mem_riemannianBallOf_iff_toReal_riemannianEDistOf_lt h p x r).mp hx
    have hd := hdist x
    linarith
  have hfiniteRadius (r : ℝ) (hr : 0 < r) :
      normalizedBallVolumeRatio h p r ≤
        ENNReal.ofReal ((1 + C / r) ^ Module.finrank ℝ E) *
          normalizedBallVolumeRatio g p (r + C) := by
    have ha : 0 < 1 + C / r := by
      have hdiv := div_nonneg hC hr.le
      linarith
    have hscale : (1 + C / r) * r = r + C := by
      rw [add_mul, one_mul, div_mul_cancel₀ _ hr.ne']
    have hmeasure : riemannianVolumeMeasure (I := I) (M := M) h (riemannianBallOf h p r) ≤
        riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p (r + C)) :=
      (hvolume (riemannianBallOf h p r)).trans (measure_mono (hballs r))
    calc
      normalizedBallVolumeRatio h p r ≤
          riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p (r + C)) /
            (euclideanUnitBallVolume (Module.finrank ℝ E) *
              ENNReal.ofReal (r ^ Module.finrank ℝ E)) :=
        mul_le_mul_left hmeasure _
      _ = ENNReal.ofReal ((1 + C / r) ^ Module.finrank ℝ E) *
          normalizedBallVolumeRatio g p (r + C) := by
        simpa only [hscale] using riemannianVolumeMeasure_ball_div_eq_pow_mul_normalizedBallVolumeRatio g p r (1 + C / r) ha
  have hfraction : Tendsto (fun r : ℝ => C / r) atTop (𝓝 (0 : ℝ)) :=
    tendsto_id.const_div_atTop C
  have hsum : Tendsto (fun r : ℝ => 1 + C / r) atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hfraction
  have hpower : Tendsto (fun r : ℝ => (1 + C / r) ^ Module.finrank ℝ E)
      atTop (𝓝 (1 : ℝ)) := by
    simpa only [one_pow] using hsum.pow (Module.finrank ℝ E)
  have hfactor : Tendsto
      (fun r : ℝ => ENNReal.ofReal ((1 + C / r) ^ Module.finrank ℝ E))
      atTop (𝓝 (1 : ℝ≥0∞)) := by
    simpa only [Function.comp_def, _root_.ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1).comp hpower
  have hshift : Tendsto (fun r : ℝ => r + C) atTop atTop :=
    tendsto_atTop_add_const_right atTop C tendsto_id
  have hratio : Tendsto (fun r : ℝ => normalizedBallVolumeRatio g p (r + C))
      atTop (𝓝 (asymptoticVolumeRatio g p)) := by
    simpa only [Function.comp_def] using
      (tendsto_normalizedBallVolumeRatio_atTop g hgcomplete hgRic p).comp hshift
  have hright : Tendsto
      (fun r : ℝ => ENNReal.ofReal ((1 + C / r) ^ Module.finrank ℝ E) *
        normalizedBallVolumeRatio g p (r + C))
      atTop (𝓝 (asymptoticVolumeRatio g p)) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul hfactor (Or.inl one_ne_zero)
      hratio (Or.inr ENNReal.one_ne_top)
  apply le_of_tendsto_of_tendsto
    (tendsto_normalizedBallVolumeRatio_atTop h hhcomplete hhRic p) hright
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  exact hfiniteRadius r (one_pos.trans_le hr)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
