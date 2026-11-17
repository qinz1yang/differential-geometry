module

public import DifferentialGeometry.Geometry.Collapse.LocalVolumeRescaledCorollaries
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter MeasureTheory Bundle Manifold
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.MetricGeometry

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem eventually_rescaled_ballVolume_lower_of_dimH_gt_two (hdim : Module.finrank ℝ E = 3)
    {X : ℕ → Type u} [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
    [∀ i, IsManifold I ∞ (X i)] [∀ i, SigmaCompactSpace (X i)] [∀ i, CompleteSpace (X i)]
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i) {ρ L : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) (hL : Tendsto L atTop atTop)
    (hsec : ∀ i, ∀ y ∈ riemannianBallOf (g i) (p i) (L i * ρ i),
      SectionalBoundedBelowAt (g i) y (-((L i * ρ i) ^ 2)⁻¹))
    {Y : Type v} [MetricSpace Y] {q : Y}
    (hconv : @PointedGHConverges X (fun i => (mX i).rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))) Y _
      p q)
    (hdimY : 2 < dimH (univ : Set Y)) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ i in atTop, ENNReal.ofReal v ≤
      DifferentialGeometry.Geometry.Collapse.ballVolume
        (scaleMetric ((ρ i)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ i)) 2) (g i)) (p i) 2 := by
  exact eventually_rescaled_ballVolume_lower_of_localVolume
    (mZ := mX) hdim g hmetric p hρ hL hsec hconv hdimY

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
