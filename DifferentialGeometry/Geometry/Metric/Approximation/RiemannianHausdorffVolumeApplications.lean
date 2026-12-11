module

public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale
public import DifferentialGeometry.Geometry.Metric.Approximation.LimitVolumeLowerBound
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianHausdorffVolume
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison.Volume

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem eventually_ballVolume_two_lower_bound_of_pointedGHConverges
    {X : Type v} [MetricSpace X] {Z : ℕ → Type u}
    [∀ n, MetricSpace (Z n)] [∀ n, CompleteSpace (Z n)]
    [∀ n, ChartedSpace H (Z n)] [∀ n, IsManifold I ∞ (Z n)] [∀ n, SigmaCompactSpace (Z n)]
    [∀ n, RiemannianBundle (fun x : Z n ↦ TangentSpace I x)]
    [∀ n, IsRiemannianManifold I (Z n)]
    (g : ∀ n, SmoothRiemannianMetric I (Z n))
    (hEnorm : ∀ n, IsMetricNorm (I := I) (M := Z n) (g n)) (hdim : Module.finrank ℝ E = 3)
    {p : ∀ n, Z n} {x : X} (hconv : DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges p x)
    (hcurves : ∀ n, ∀ q y : Z n, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → Z n, Continuous c ∧ c 0 = q ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist q y + η))
    (hcomp : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, Comparison.fourPointComparison 1 (Metric.ball (p n) R))
    (hcompX : Comparison.fourPointComparison 0 (univ : Set X))
    (hdimlo : 2 < dimH (univ : Set X)) (hdimhi : dimH (univ : Set X) ≤ 3) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ n in atTop,
      ENNReal.ofReal w ≤ DifferentialGeometry.Geometry.Measure.ballVolume (g n) (p n) 2 := by
  let _ : ∀ n, MeasurableSpace (Z n) := fun n => borel (Z n)
  have _ : ∀ n, BorelSpace (Z n) := fun _ => ⟨rfl⟩
  obtain ⟨w, hw, htail⟩ :=
    hconv.eventually_normalizedHausdorffMeasure_ball_lower_bound hcurves hcomp hcompX
      hdimlo hdimhi
  refine ⟨w / 64, by positivity, ?_⟩
  filter_upwards [htail] with n hn
  exact collapse_ballVolume_lower_of_normalizedHausdorffMeasure_lower (g n) (hEnorm n) hdim
    (p n) hn

theorem lengthMetric_normalizedHausdorffMeasure_comparison_sixtyFour
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T3Space M]
    [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3)
    (s : Set M) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    letI : MeasurableSpace M := borel M
    haveI : BorelSpace M := ⟨rfl⟩
    normalizedHausdorffMeasure 3 s ≤
        64 * DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g s ∧
      DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g s ≤
        64 * normalizedHausdorffMeasure 3 s := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have _ : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  have hEnorm : IsMetricNorm (I := I) (M := M) g := isMetricNorm_of_riemannianBundle (I := I) g
  exact ⟨normalizedHausdorffMeasure_le_sixtyFour_riemannianVolumeMeasure' g hEnorm hdim s,
    riemannianVolumeMeasure_le_sixtyFour_normalizedHausdorffMeasure' g hEnorm hdim s⟩

theorem roundThreeSphere_normalizedHausdorffMeasure_comparison_sixtyFour
    (s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    letI : RiemannianBundle
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) x) :=
      ⟨(roundMetric (n := 3)).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) x) :=
      ⟨(roundMetric (n := 3)).inner, (roundMetric (n := 3)).contMDiff.continuous,
        fun _ _ _ => rfl⟩
    letI : EMetricSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      EMetricSpace.ofRiemannianMetric (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    letI : MeasurableSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      borel (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    haveI : BorelSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨rfl⟩
    normalizedHausdorffMeasure 3 s ≤
        64 * DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (roundMetric (n := 3)) s ∧
      DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (roundMetric (n := 3)) s ≤
        64 * normalizedHausdorffMeasure 3 s :=
  lengthMetric_normalizedHausdorffMeasure_comparison_sixtyFour (roundMetric (n := 3))
    (by simp) s

theorem lengthMetric_normalizedHausdorffMeasure_firstVolumeScale
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]
    [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric J M) (hdim : Module.finrank ℝ F = 3) (p : M) {w : ℝ}
    (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace J x) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle F (fun x : M ↦ TangentSpace J x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric J M
    letI : MeasurableSpace M := borel M
    haveI : BorelSpace M := ⟨rfl⟩
    normalizedHausdorffMeasure 3
        (riemannianBallOf g p (DifferentialGeometry.Geometry.Comparison.Volume.firstVolumeScale g p w)) =
      ENNReal.ofReal (w * DifferentialGeometry.Geometry.Comparison.Volume.firstVolumeScale g p w ^ 3) := by
  rw [lengthMetric_normalizedHausdorffMeasure_three_eq_riemannianVolumeMeasure g hdim]
  exact DifferentialGeometry.Geometry.Comparison.Volume.ballVolume_firstVolumeScale g hdim p hw hwc


theorem ofReal_mul_firstVolumeScale_le_of_curvatureRadius_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) {n w' : ℝ} (hn : 0 < n)
    (hstand : ENNReal.ofReal (2 * n * firstVolumeScale g p n⁻¹) < Curvature.CurvatureRadius.curvatureRadius g p)
    (hwn : n⁻¹ ≤ w') :
    ENNReal.ofReal (n * firstVolumeScale g p w') < Curvature.CurvatureRadius.curvatureRadius g p := by
  have hle := firstVolumeScale_anti_of_le g p (inv_pos.mpr hn) hwn
  have h0 := firstVolumeScale_nonneg g p w'
  refine (ENNReal.ofReal_le_ofReal ?_).trans_lt hstand
  nlinarith

end DifferentialGeometry.Geometry.Metric
