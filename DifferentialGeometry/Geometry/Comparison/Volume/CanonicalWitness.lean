module

public import DifferentialGeometry.Geometry.Comparison.Volume.RecenteredBall
public import DifferentialGeometry.Topology.Manifold.Background
import all DifferentialGeometry.Geometry.Comparison.Volume.RecenteredBall

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison

universe u

open DifferentialGeometry.Geometry.Comparison.Volume (ballVolume_small_of_sectionalBoundedBelow)

theorem volume_lower_of_canonicalWitness_seed
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric ThreeModel M) (hg : RiemannianMetricComplete g)
    {w y : M} {σ C κw ρ : ℝ} (hσ : 0 < σ)
    (hyw : riemannianEDistOf g y w ≤ ENNReal.ofReal (σ / 100))
    (hseed : ENNReal.ofReal (κw * (σ / 100) ^ 3) ≤
      riemannianVolumeMeasure ThreeModel M g (riemannianBallOf g w (σ / 100)))
    (hRm : ∀ u ∈ riemannianBallOf g y (σ / 50),
      Real.sqrt (normSq0S g u 4 (metricRm04At g u)) ≤ 9 * max C 1 / σ ^ 2)
    (hρ : 0 < ρ) (hρD : ρ ≤ σ / 50) :
    ENNReal.ofReal (κw / 64 * Real.exp (-(7 * Real.sqrt (max C 1) / 25)) * ρ ^ 3) ≤
      riemannianVolumeMeasure ThreeModel M g (riemannianBallOf g y ρ) := by
  have hs : 0 < σ / 100 := by positivity
  have hwy : riemannianEDistOf g w y ≤ ENNReal.ofReal (σ / 100) := by
    rw [riemannianEDistOf_comm]
    exact hyw
  have hsub : riemannianBallOf g w (σ / 100) ⊆ riemannianBallOf g y (σ / 50) := by
    intro u hu
    change riemannianEDistOf g y u < ENNReal.ofReal (σ / 50)
    calc riemannianEDistOf g y u ≤ riemannianEDistOf g y w + riemannianEDistOf g w u :=
          riemannianEDistOf_triangle g y w u
      _ ≤ ENNReal.ofReal (σ / 100) + riemannianEDistOf g w u := add_le_add hyw le_rfl
      _ < ENNReal.ofReal (σ / 100) + ENNReal.ofReal (σ / 100) :=
          ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hu
      _ = ENNReal.ofReal (σ / 50) := by
          rw [← ENNReal.ofReal_add hs.le hs.le]
          congr 1
          ring
  have hvolD : ENNReal.ofReal ((κw / 8) * (σ / 50) ^ 3) ≤
      riemannianVolumeMeasure ThreeModel M g (riemannianBallOf g y (σ / 50)) := by
    have he : (κw / 8) * (σ / 50) ^ 3 = κw * (σ / 100) ^ 3 := by ring
    rw [he]
    exact hseed.trans (MeasureTheory.measure_mono hsub)
  let q : ℝ := 3 * Real.sqrt (max C 1) / σ
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  have hq2 : q ^ 2 = 9 * max C 1 / σ ^ 2 := by
    dsimp only [q]
    rw [div_pow, mul_pow, Real.sq_sqrt (zero_le_one.trans (le_max_right C 1))]
    ring
  have hsec : ∀ z ∈ riemannianBallOf g y (σ / 50),
      SectionalBoundedBelowAt g z (-(q ^ 2)) := by
    intro z hz
    have h := DifferentialGeometry.Geometry.Curvature.sectionalBoundedBelowAt_neg_of_sqrt_normSq0S_le
      g z (hRm z hz)
    simpa only [← hq2] using h
  rcases le_or_gt κw 0 with hk | hk
  · have hle : κw / 64 * Real.exp (-(7 * Real.sqrt (max C 1) / 25)) * ρ ^ 3 ≤ 0 := by
      have h1 : κw / 64 ≤ 0 := by linarith
      have h2 : 0 < Real.exp (-(7 * Real.sqrt (max C 1) / 25)) := Real.exp_pos _
      have h3 : 0 < ρ ^ 3 := pow_pos hρ 3
      nlinarith [mul_pos h2 h3]
    rw [ENNReal.ofReal_of_nonpos hle]
    exact bot_le
  · have hb := ballVolume_small_of_sectionalBoundedBelow (I := ThreeModel) (M := M) g hg
      (by simp [ThreeSpace]) y (q := q) (w := κw / 8) (s := ρ) (R := σ / 50)
      hq0 hρ hρD hsec hvolD
    have hqD : 2 * q * (σ / 50) = 3 * Real.sqrt (max C 1) / 25 := by
      dsimp only [q]
      field_simp
      ring
    rw [hqD] at hb
    refine (ENNReal.ofReal_le_ofReal ?_).trans hb
    have hB : 1 ≤ max C 1 := le_max_right C 1
    have hsB : 1 ≤ Real.sqrt (max C 1) := by
      have h := Real.sqrt_le_sqrt hB
      rwa [Real.sqrt_one] at h
    have hexp : Real.exp (-(7 * Real.sqrt (max C 1) / 25)) ≤
        Real.exp (-(3 * Real.sqrt (max C 1) / 25)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hcoef : κw / 64 * Real.exp (-(7 * Real.sqrt (max C 1) / 25)) ≤
        κw / 8 * Real.exp (-(3 * Real.sqrt (max C 1) / 25)) :=
      mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)
    have harg : κw / 64 * Real.exp (-(7 * Real.sqrt (max C 1) / 25)) * ρ ^ 3 ≤
        (κw / 8) * ρ ^ 3 / Real.exp (3 * Real.sqrt (max C 1) / 25) := by
      calc κw / 64 * Real.exp (-(7 * Real.sqrt (max C 1) / 25)) * ρ ^ 3
          = (κw / 64 * Real.exp (-(7 * Real.sqrt (max C 1) / 25))) * ρ ^ 3 := by ring
        _ ≤ (κw / 8 * Real.exp (-(3 * Real.sqrt (max C 1) / 25))) * ρ ^ 3 :=
            mul_le_mul_of_nonneg_right hcoef (pow_pos hρ 3).le
        _ = (κw / 8) * ρ ^ 3 / Real.exp (3 * Real.sqrt (max C 1) / 25) := by
            rw [Real.exp_neg]
            ring
    exact harg

end DifferentialGeometry.Geometry.Comparison
