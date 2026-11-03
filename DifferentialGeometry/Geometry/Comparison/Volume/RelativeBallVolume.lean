module

public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciPointwise
public import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.LocalBallRatio

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Volume

universe u

theorem ballVolume_ge_of_rm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = 3)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (x : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hRm : ∀ y ∈ riemannianBallOf g x R,
      R ^ 4 * normSq0S g y 4 (metricRm04At g y) ≤ 1) :
    ENNReal.ofReal (Real.exp (-6) / 8 * (r / R) ^ 3) *
        riemannianVolumeMeasure I M g (riemannianBallOf g x R) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g x r) := by
  have hdim : Module.finrank ℝ E = 3 := Fact.out
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have hR : 0 < R := hr.trans_le hrR
  have hRic : ∀ y ∈ riemannianBallOf g x R, ∀ v : TangentSpace I y,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (3 / R) ^ 2) * g.inner y v v ≤
        ricciTensor (I := I) g y v v := by
    intro y hy v
    have hN4 : normSq0S g y 4 (metricRm04At g y) ≤ ((R ^ 2)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul, ← one_div, le_div_iff₀ (by positivity)]
      rw [show (2 * 2 : ℕ) = 4 by norm_num, mul_comm]
      exact hRm y hy
    have hsq : Real.sqrt (normSq0S g y 4 (metricRm04At g y)) ≤ (R ^ 2)⁻¹ :=
      (Real.sqrt_le_sqrt hN4).trans_eq (Real.sqrt_sq (by positivity))
    have hlow := DifferentialGeometry.Geometry.Riemannian.BonnetMyers.ricciLowerAt_of_rm
      (I := I) g hsq v
    have hinner : 0 ≤ g.inner y v v := by
      rcases eq_or_ne v 0 with hv | hv
      · subst v
        simp
      · exact (g.pos y v hv).le
    rw [hdim] at hlow ⊢
    have hcoef : -(((3 - 1 : ℕ) : ℝ) * (3 / R) ^ 2) ≤
        -(((3 : ℕ) : ℝ) ^ 2 * (R ^ 2)⁻¹) := by
      rw [div_pow]
      field_simp
      norm_num
    exact (mul_le_mul_of_nonneg_right hcoef hinner).trans hlow
  have hmain := DifferentialGeometry.Geometry.Riemannian.VolumeComparison.riemannianBallOf_volume_ratio_ge_of_ricci_lower
    g hg x (q := 3 / R) (by positivity) hr hrR hRic
  have hc : Real.exp (-(3 / R * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) *
      (r / (2 * R)) ^ Module.finrank ℝ E = Real.exp (-6) / 8 * (r / R) ^ 3 := by
    rw [hdim]
    have h6 : 3 / R * ((3 - 1 : ℕ) : ℝ) * R = 6 := by
      field_simp
      norm_num
    rw [h6]
    field_simp
    ring
  rwa [hc] at hmain

theorem exists_ballVolume_ge_of_rm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = 3)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : M) {r R : ℝ}, 0 < r → r ≤ R →
      (∀ y ∈ riemannianBallOf g x R,
        R ^ 4 * normSq0S g y 4 (metricRm04At g y) ≤ 1) →
      ENNReal.ofReal (c * (r / R) ^ 3) *
          riemannianVolumeMeasure I M g (riemannianBallOf g x R) ≤
        riemannianVolumeMeasure I M g (riemannianBallOf g x r) := by
  refine ⟨Real.exp (-6) / 8, by positivity, ?_⟩
  intro x r R hr hrR hRm
  exact ballVolume_ge_of_rm_le g hg x hr hrR hRm

end DifferentialGeometry.Geometry.Comparison.Volume
