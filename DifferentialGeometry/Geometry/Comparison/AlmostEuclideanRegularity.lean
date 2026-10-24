import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovSectionalThree
import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry

open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison (euclideanUnitBallVolume)
open DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem metricScalarAt_le_of_almost_euclidean_balls
    (_hdim : Module.finrank ℝ E = 3) (L : ℝ) (hL : 0 < L) :
    ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [SigmaCompactSpace M]
      (g : SmoothRiemannianMetric I M), RiemannianMetricComplete (I := I) g →
      ∀ (Λ : ℝ),
      (∀ y : M, Λ < metricScalarAt g y →
        ∃ z : M, ∃ ρ : ℝ,
          riemannianEDistOf g y z ≤ ENNReal.ofReal (L / Real.sqrt (metricScalarAt g y)) ∧
          0 < ρ ∧ ρ ≤ L / Real.sqrt (metricScalarAt g y) ∧
          ballVolume g z ρ < ENNReal.ofReal (ρ ^ 3)) →
      ∀ {ε : ℝ}, ε ≤ 3 / 4 → ∀ (x0 : M) {r0 : ℝ}, 0 < r0 →
      (∀ z ∈ riemannianBallOf g x0 r0, ∀ b : ℝ, 0 < b → b ≤ r0 →
        ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * b ^ 3) ≤ ballVolume g z b) →
      ∀ y ∈ riemannianBallOf g x0 (3 * r0 / 4),
        metricScalarAt g y ≤ max Λ ((256 * L ^ 2 + 1) / r0 ^ 2) := by
  intro M _ _ _ _ _ g hg Λ hdef ε hε x0 r0 hr0 hEuc y hy
  by_contra hcon
  push Not at hcon
  have hΛ : Λ < metricScalarAt g y := (le_max_left _ _).trans_lt hcon
  have hA : (256 * L ^ 2 + 1) / r0 ^ 2 < metricScalarAt g y :=
    (le_max_right _ _).trans_lt hcon
  obtain ⟨z, ρ, hdz, hρ0, hρ, hvol⟩ := hdef y hΛ
  have hRy : 0 < metricScalarAt g y := by
    have hpos : 0 < (256 * L ^ 2 + 1) / r0 ^ 2 := by positivity
    exact hpos.trans hA
  have hsR : 0 < Real.sqrt (metricScalarAt g y) := Real.sqrt_pos.mpr hRy
  have h8 : 16 * L / r0 < Real.sqrt (metricScalarAt g y) := by
    apply Real.lt_sqrt_of_sq_lt
    rw [div_pow]
    calc (16 * L) ^ 2 / r0 ^ 2 = 256 * L ^ 2 / r0 ^ 2 := by ring
      _ < (256 * L ^ 2 + 1) / r0 ^ 2 :=
        div_lt_div_of_pos_right (by linarith) (by positivity)
      _ < _ := hA
  have hsmall : L / Real.sqrt (metricScalarAt g y) < r0 / 16 := by
    rw [div_lt_iff₀ hsR]
    rw [div_lt_iff₀ hr0] at h8
    linarith
  have hzball : z ∈ riemannianBallOf g x0 r0 := by
    change riemannianEDistOf g x0 z < ENNReal.ofReal r0
    calc riemannianEDistOf g x0 z
        ≤ riemannianEDistOf g x0 y + riemannianEDistOf g y z :=
          DifferentialGeometry.riemannianEDistOf_triangle g x0 y z
      _ < ENNReal.ofReal (3 * r0 / 4) + ENNReal.ofReal (r0 / 16) := by
          have h2 := hdz.trans (ENNReal.ofReal_le_ofReal hsmall.le)
          exact ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2) hy h2
      _ = ENNReal.ofReal (3 * r0 / 4 + r0 / 16) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal r0 := ENNReal.ofReal_le_ofReal (by linarith)
  have hρr0 : ρ ≤ r0 := by linarith
  have hE := hEuc z hzball ρ hρ0 hρr0
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hcoef : 1 ≤ (1 - ε) * euclideanUnitBallVolume 3 := by
    rw [euclideanUnitBallVolume_three_eq]
    nlinarith
  have hle : ENNReal.ofReal (ρ ^ 3) ≤
      ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) := by
    apply ENNReal.ofReal_le_ofReal
    have hρ3 : 0 < ρ ^ 3 := by positivity
    nlinarith
  exact absurd (hle.trans hE) (not_le.mpr hvol)

end DifferentialGeometry.Geometry
