module

public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciUpper
public import DifferentialGeometry.Geometry.Comparison.Volume.AsymptoticVolumeRatio
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AdditiveDistance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedBallVolumeLower
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

private local instance avrO9Measurable : MeasurableSpace M := borel M
private local instance avrO9Borel : BorelSpace M := ⟨rfl⟩

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space (TangentBundle I M)] in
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

theorem ballVolume_lower_all_times_of_ancient (hdim : 2 ≤ Module.finrank ℝ E)
    [ConnectedSpace M] (G : ℝ → SmoothRiemannianMetric I M)
    (hsol : IsSolutionOn ({ base.metric := G } : SolutionOn (I := I) (M := M)
      (RealTimeInterval.infiniteClosed 0 0 le_rfl)))
    (hcomplete : ∀ t ≤ (0 : ℝ), RiemannianMetricComplete (G t))
    (hcone : ∀ t ≤ (0 : ℝ), ∀ x : M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone)
    {C : ℝ} (hC : 0 ≤ C) (hscal : ∀ t ≤ (0 : ℝ), ∀ x : M, metricScalarAt (G t) x ≤ C)
    (p : M) (v : ℝ≥0∞)
    (hv : ∀ r : ℝ, 0 < r →
      v * ENNReal.ofReal (r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure (I := I) (M := M) (G 0) (riemannianBallOf (G 0) p r)) :
    ∀ t ≤ (0 : ℝ), ∀ (x : M) (r : ℝ), 0 < r →
      v * ENNReal.ofReal (r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure (I := I) (M := M) (G t) (riemannianBallOf (G t) x r) := by
  intro t ht x r hr
  set S : SolutionOn (I := I) (M := M) (RealTimeInterval.infiniteClosed 0 0 le_rfl) :=
    { base.metric := G } with hSdef
  have hRicNonneg : ∀ s ≤ (0 : ℝ), RicciBoundedBelow (I := I) (G s) 0 := by
    intro s hs y w
    rw [zero_mul, ← metricRicciAt_apply_eq_ricciTensor]
    exact metricRicciAt_nonnegative_of_curvatureOperator_nonnegative (G s) y (hcone s hs y) w
  set n := Module.finrank ℝ E
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdim
    linarith
  set K : ℝ := C / ((n : ℝ) - 1) with hKdef
  have hK : 0 ≤ K := div_nonneg hC hn1.le
  have hslab : Icc t 0 ⊆ (RealTimeInterval.infiniteClosed 0 0 le_rfl).carrier :=
    fun s hs => hs.2
  have hreg : Ioo t 0 ⊆ (RealTimeInterval.infiniteClosed 0 0 le_rfl).regular :=
    fun s hs => hs.2
  have hRic2 : ∀ s ∈ Icc t 0, ∀ y : M, ∀ w : TangentSpace I y,
      0 ≤ S.ricciAt s y (vec2 w w) ∧
        S.ricciAt s y (vec2 w w) ≤ ((n : ℝ) - 1) * K * (S.base.metric s).inner y w w := by
    intro s hs y w
    have hcs := hcone s hs.2 y
    refine ⟨metricRicciAt_nonnegative_of_curvatureOperator_nonnegative (G s) y hcs w, ?_⟩
    have h1 := metricRicciAt_le_half_scalar_mul_inner_of_curvatureOperator_nonnegative
      (G s) y hcs w
    have hR0 := metricScalarAt_nonnegative_of_curvatureOperator_nonnegative (G s) y hcs
    have hin : 0 ≤ (G s).inner y w w := metric_inner_self_nonneg (G s) y w
    have hRC : metricScalarAt (G s) y / 2 ≤ C := by
      have := hscal s hs.2 y
      linarith
    have hnK : ((n : ℝ) - 1) * K = C := by rw [hKdef]; field_simp
    change metricRicciAt (G s) y (vec2 w w) ≤ ((n : ℝ) - 1) * K * (G s).inner y w w
    rw [hnK]
    exact h1.trans (mul_le_mul_of_nonneg_right hRC hin)
  have hdistAll : ∀ y : M,
      (riemannianEDistOf (I := I) (G t) p y).toReal -
          (10 / 3 : ℝ) * ((n : ℝ) - 1) * Real.sqrt K * (0 - t) ≤
        (riemannianEDistOf (I := I) (G 0) p y).toReal := by
    intro y
    have h := (ricciFlow_additive_distance_bound_of_ricci_upper S hsol hdim
      inferInstance ht hK hslab hreg (fun s hs => hcomplete s hs.2) hRic2 p y).2
    change (riemannianEDistOf (I := I) (G t) p y).toReal -
        (riemannianEDistOf (I := I) (G 0) p y).toReal ≤ _ at h
    linarith
  have hCdist : 0 ≤ (10 / 3 : ℝ) * ((n : ℝ) - 1) * Real.sqrt K * (0 - t) := by
    have : 0 ≤ 0 - t := by linarith
    positivity
  have hmetric : ∀ y : M, ∀ w : TangentSpace I y, (G 0).inner y w w ≤ (G t).inner y w w := by
    intro y w
    have hanti := Perelman.CanonicalNeighborhood.metric_inner_antitoneOn_of_ricci_nonnegative_interior S hsol
      (a := t) (b := 0) hslab hreg
      (fun s hs z u => metricRicciAt_nonnegative_of_curvatureOperator_nonnegative (G s) z
        (hcone s hs.2.le z) u) y w
    exact hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hcomp : DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (G 0) p ≤ DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (G t) p :=
    DifferentialGeometry.Geometry.Riemannian.VolumeComparison.asymptoticVolumeRatio_le_of_additive_distance_and_metric_le (G t) (G 0)
      (hcomplete t ht) (hcomplete 0 le_rfl) (hRicNonneg t ht) (hRicNonneg 0 le_rfl) p hCdist
      hdistAll hmetric
  have hbase : DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (G t) p = DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (G t) x := by
    exact
      DifferentialGeometry.Geometry.Riemannian.VolumeComparison.asymptoticVolumeRatio_basepoint_eq
        (G t) (hcomplete t ht) (hRicNonneg t ht) p x
  have hlow : v / DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume n ≤ DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (G 0) p :=
    Geometry.Comparison.Volume.asymptoticVolumeRatio_lower_of_ball_volume_lower (G 0) p v hv
  have hchain : v / DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume n ≤ DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio (G t) x r :=
    hlow.trans (hcomp.trans (hbase.le.trans (DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio_le_ratio (G t) x hr)))
  exact le_ballVolume_of_div_le_ratio (G t) x hr hchain

end DifferentialGeometry.RicciFlow.LongTime
