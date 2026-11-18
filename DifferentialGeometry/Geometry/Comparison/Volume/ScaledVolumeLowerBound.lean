module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Scaling
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormBridge
public import DifferentialGeometry.Geometry.Metric.Scaling.Volume
public import DifferentialGeometry.Topology.Manifold.Background

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold MeasureTheory DifferentialGeometry
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Integral.Measure
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

theorem blowup_volume_of_local {M : Type*} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric ThreeModel M) (p y : M) {Q c D r1 r2 : ℝ} (hQ : 0 < Q)
    (hy : riemannianEDistOf g p y < ENNReal.ofReal (r1 - D / Real.sqrt Q))
    (hDr2 : D / Real.sqrt Q ≤ r2)
    (hvol : ∀ x ∈ riemannianBallOf g p r1, ∀ ρ : ℝ, 0 < ρ → ρ ≤ r2 →
      ENNReal.ofReal (c * ρ ^ 3) ≤ ballVolume g x ρ) :
    ∀ x ∈ riemannianClosedBallOf (scaleMetric Q hQ g) y D, ∀ s : ℝ, 0 < s → s ≤ D →
      ENNReal.ofReal (c * s ^ 3) ≤
        Integral.Measure.riemannianVolumeMeasure ThreeModel M (scaleMetric Q hQ g)
          (riemannianBallOf (scaleMetric Q hQ g) x s) := by
  intro x hx s hs hsD
  set σ : ℝ := Real.sqrt Q with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.mpr hQ
  have hD : 0 < D := hs.trans_le hsD
  have hDσ : σ * (D / σ) = D := mul_div_cancel₀ D hσ.ne'
  have hsσ : σ * (s / σ) = s := mul_div_cancel₀ s hσ.ne'
  have hx' : x ∈ riemannianClosedBallOf g y (D / σ) := by
    rw [← riemannianClosedBallOf_scaleMetric Q hQ g y (D / σ), hDσ]
    exact hx
  have hyx : riemannianEDistOf g y x ≤ ENNReal.ofReal (D / σ) := hx'
  have hr1 : 0 < r1 - D / σ := by
    by_contra hneg
    rw [ENNReal.ofReal_of_nonpos (not_lt.mp hneg)] at hy
    exact (ENNReal.not_lt_zero hy).elim
  have hpx : x ∈ riemannianBallOf g p r1 := by
    change riemannianEDistOf g p x < ENNReal.ofReal r1
    calc riemannianEDistOf g p x ≤ riemannianEDistOf g p y + riemannianEDistOf g y x :=
          riemannianEDistOf_triangle g p y x
      _ ≤ riemannianEDistOf g p y + ENNReal.ofReal (D / σ) := add_le_add_right hyx _
      _ < ENNReal.ofReal (r1 - D / σ) + ENNReal.ofReal (D / σ) :=
          ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hy
      _ = ENNReal.ofReal r1 := by
          rw [← ENNReal.ofReal_add hr1.le (by positivity)]
          congr 1
          ring
  have hsr : s / σ ≤ r2 := (div_le_div_of_nonneg_right hsD hσ.le).trans hDr2
  have h := hvol x hpx (s / σ) (div_pos hs hσ) hsr
  have h' := (le_ballVolume_scaleMetric_iff finrank_euclideanSpace_fin Q hQ).mpr h
  rw [hsσ] at h'
  exact h'

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
