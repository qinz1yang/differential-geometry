module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Set
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

@[simp] theorem parabolicSolution_metric_apply
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T Q : ℝ) (hQ : 0 < Q)
    (s : ℝ) :
    (parabolicSolution S T Q hQ).metric s =
      scaleMetric Q hQ (S.metric (T + s / Q)) := rfl

theorem parabolicSolution_metric_apply_zero
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T Q : ℝ) (hQ : 0 < Q) :
    (parabolicSolution S T Q hQ).metric 0 =
      scaleMetric Q hQ (S.metric T) := by
  simp only [parabolicSolution_metric_apply, zero_div, add_zero]

variable [FiniteDimensional ℝ E] [T2Space M]

theorem isSolutionOn_parabolicClosedWindow {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {T Q θ : ℝ} (hQ : 0 < Q) (hθ : 0 ≤ θ)
    (hcarrier : Icc (T - θ / Q) T ⊆ D.carrier)
    (hregular : Ioo (T - θ / Q) T ⊆ D.regular) :
    IsSolutionOn (parabolicSolution S T Q hQ) (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ)) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have hT : T ∈ D.carrier := hcarrier ⟨sub_le_self T (div_nonneg hθ hQ.le), le_rfl⟩
  apply isSolutionOn_timeRestrict (parabolicSolution_isSolutionOn S hS T Q hQ hT)
  · intro s hs
    apply hcarrier
    change T - θ / Q ≤ T + s / Q ∧ T + s / Q ≤ T
    have hlo := div_le_div_of_nonneg_right hs.1 hQ.le
    have hhi := div_le_div_of_nonneg_right hs.2 hQ.le
    simp only [neg_div, zero_div] at hlo hhi
    constructor <;> linarith
  · intro s hs
    apply hregular
    change T - θ / Q < T + s / Q ∧ T + s / Q < T
    have hlo := div_lt_div_of_pos_right hs.1 hQ
    have hhi := div_lt_div_of_pos_right hs.2 hQ
    simp only [neg_div, zero_div] at hlo hhi
    constructor <;> linarith

end DifferentialGeometry.RicciFlow
