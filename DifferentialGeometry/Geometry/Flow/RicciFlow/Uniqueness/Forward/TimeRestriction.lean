module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Set DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem metric_eq_on_closedOpen_of_complete_forward_uniqueness_on_closed
    {a b : ℝ} (hab : a < b)
    (S₁ S₂ : CompleteBoundedCurvatureSolutionOn (I := I) (M := M)
      (D := Analysis.TimeInterval.RealTimeInterval.closedOpen a b hab))
    (hbound₁ : ∀ c ∈ Ioo a b, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a c, ∀ x : M,
      normSq0S (S₁.solution.metric t) x 4
        (metricRm04At (S₁.solution.metric t) x) ≤ C)
    (hbound₂ : ∀ c ∈ Ioo a b, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a c, ∀ x : M,
      normSq0S (S₂.solution.metric t) x 4
        (metricRm04At (S₂.solution.metric t) x) ≤ C)
    (hunique : ∀ c, (hac : a < c) → c < b →
      ∀ T₁ T₂ : CompleteBoundedCurvatureSolutionOn (I := I) (M := M)
        (D := Analysis.TimeInterval.RealTimeInterval.closed a c hac.le),
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a c, ∀ x : M,
        normSq0S (T₁.solution.metric t) x 4
          (metricRm04At (T₁.solution.metric t) x) ≤ C) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a c, ∀ x : M,
        normSq0S (T₂.solution.metric t) x 4
          (metricRm04At (T₂.solution.metric t) x) ≤ C) →
      T₁.solution.metric a = T₂.solution.metric a →
      ∀ t ∈ Icc a c, T₁.solution.metric t = T₂.solution.metric t)
    (hinitial : S₁.solution.metric a = S₂.solution.metric a) :
    ∀ t ∈ Ico a b, S₁.solution.metric t = S₂.solution.metric t := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro t ht
  obtain ⟨c, htc, hcb⟩ := exists_between ht.2
  have hac : a < c := ht.1.trans_lt htc
  let D' := Analysis.TimeInterval.RealTimeInterval.closed a c hac.le
  let restrict (S : CompleteBoundedCurvatureSolutionOn (I := I) (M := M)
      (D := Analysis.TimeInterval.RealTimeInterval.closedOpen a b hab)) :
      CompleteBoundedCurvatureSolutionOn (I := I) (M := M) (D := D') := {
    solution := S.solution
    isSolution := isSolutionOn_timeRestrict S.isSolution
      (fun r hr => ⟨hr.1, hr.2.trans_lt hcb⟩)
      (fun r hr => ⟨hr.1, hr.2.trans hcb⟩)
    complete := fun r hr => S.complete r ⟨hr.1, hr.2.trans_lt hcb⟩
    curvatureBound := fun r hr => S.curvatureBound r ⟨hr.1, hr.2.trans_lt hcb⟩ }
  exact hunique c hac hcb (restrict S₁) (restrict S₂)
    (hbound₁ c ⟨hac, hcb⟩) (hbound₂ c ⟨hac, hcb⟩) hinitial t ⟨ht.1, htc.le⟩

end DifferentialGeometry.RicciFlow
