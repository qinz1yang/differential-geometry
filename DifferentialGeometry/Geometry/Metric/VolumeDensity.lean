module

public import Mathlib.Topology.MetricSpace.Basic
public import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M] in
theorem riemannianVolumeDensity_close (gInf : SmoothRiemannianMetric I M) (η : ℝ)
    (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ g' : SmoothRiemannianMetric I M,
      (∀ x : M, ∀ v : TangentSpace I x,
        |g'.inner x v v - gInf.inner x v v| ≤ δ * gInf.inner x v v) →
      ∀ x : M, |riemannianVolumeDensity gInf g' x - 1| ≤ η := by
  set φ : ℝ → ℝ := fun t => Real.sqrt ((1 + 2 * t) ^ Module.finrank ℝ E) with hφ
  have hφc : Continuous φ := by
    rw [hφ]; fun_prop
  have hφ0 : φ 0 = 1 := by simp [hφ]
  obtain ⟨δ₁, hδ₁, hδ₁φ⟩ := Metric.continuous_iff.1 hφc 0 η hη
  refine ⟨min (δ₁ / 2) (1 / 2), lt_min (by positivity) (by norm_num), min_le_right _ _,
    fun g' hg' x => ?_⟩
  set δ := min (δ₁ / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ12 : δ ≤ 1 / 2 := min_le_right _ _
  have hφδ : φ δ < 1 + η := by
    have hd : dist δ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
      exact (min_le_left _ _).trans_lt (by linarith)
    have := hδ₁φ δ hd
    rw [hφ0, Real.dist_eq] at this
    linarith [le_abs_self (φ δ - 1)]
  have hnn : ∀ (q : SmoothRiemannianMetric I M) (v : TangentSpace I x), 0 ≤ q.inner x v v := by
    intro q v
    by_cases hv : v = 0
    · subst hv; simp
    · exact (q.pos x v hv).le
  have hQ : 0 < 1 + 2 * δ := by linarith
  have hup : ∀ v : TangentSpace I x, g'.inner x v v ≤ (1 + 2 * δ) * gInf.inner x v v := by
    intro v
    have := (abs_le.1 (hg' x v)).2
    nlinarith only [this, hnn gInf v, hδ0]
  have hdown : ∀ v : TangentSpace I x, gInf.inner x v v ≤ (1 + 2 * δ) * g'.inner x v v := by
    intro v
    have := (abs_le.1 (hg' x v)).1
    have h0 := hnn gInf v
    nlinarith only [this, h0, hδ0, hδ12,
      mul_nonneg (mul_nonneg hδ0.le (by linarith : (0 : ℝ) ≤ 1 / 2 - δ)) h0]
  have hd1 := riemannianVolumeDensity_le_of_inner_le (I := I) gInf g' hQ x hup
  have hd2 := riemannianVolumeDensity_le_of_inner_le (I := I) g' gInf hQ x hdown
  have hmul := riemannianVolumeDensity_mul (I := I) gInf g' gInf x
  rw [riemannianVolumeDensity_self] at hmul
  have hp1 := riemannianVolumeDensity_pos (I := I) gInf g' x
  change riemannianVolumeDensity gInf g' x ≤ φ δ at hd1
  change riemannianVolumeDensity g' gInf x ≤ φ δ at hd2
  rw [abs_le]
  constructor
  · have : 1 ≤ riemannianVolumeDensity gInf g' x * (1 + η) := by
      calc (1 : ℝ) = riemannianVolumeDensity gInf g' x * riemannianVolumeDensity g' gInf x :=
            hmul.symm
        _ ≤ riemannianVolumeDensity gInf g' x * (1 + η) :=
            mul_le_mul_of_nonneg_left (hd2.trans hφδ.le) hp1.le
    nlinarith only [this, hη]
  · linarith

end DifferentialGeometry.Geometry.Metric
