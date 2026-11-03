module

public import DifferentialGeometry.Analysis.InnerProductSpace.Trace
public import DifferentialGeometry.Geometry.Metric.Basic

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry

namespace SmoothRiemannianMetric

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

theorem abs_trace_le_of_sqrt_metric_bound
    (g : SmoothRiemannianMetric I N) (x : N)
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x) (c : ℝ)
    (hA : ∀ v, Real.sqrt (g.inner x (A v) (A v)) ≤ c * Real.sqrt (g.inner x v v)) :
    |LinearMap.trace ℝ (TangentSpace I x) A| ≤ (Module.finrank ℝ E : ℝ) * c := by
  classical
  have hfr : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  by_cases hdim : Module.finrank ℝ E = 0
  · have hsub : Subsingleton (TangentSpace I x) :=
      (Module.finrank_eq_zero_iff_of_free ℝ (TangentSpace I x)).mp (by rw [hfr]; exact hdim)
    have hA0 : A = 0 := by
      ext v
      exact @Subsingleton.elim _ hsub (A v) 0
    rw [hA0]
    simp [hdim]
  · have hpos : 0 < Module.finrank ℝ (TangentSpace I x) := by
      rw [hfr]
      exact Nat.pos_of_ne_zero hdim
    have hnt : Nontrivial (TangentSpace I x) :=
      (Module.finrank_pos_iff_of_free ℝ (TangentSpace I x)).mp hpos
    obtain ⟨v, hv⟩ := @exists_ne (TangentSpace I x) hnt 0
    have hgpos : 0 < Real.sqrt (g.inner x v v) :=
      Real.sqrt_pos.mpr (g.pos x v hv)
    have hcnonneg : 0 ≤ c := by
      by_contra hcneg
      have hneg : c * Real.sqrt (g.inner x v v) < 0 :=
        mul_neg_of_neg_of_pos (lt_of_not_ge hcneg) hgpos
      have hnonneg : 0 ≤ Real.sqrt (g.inner x (A v) (A v)) := Real.sqrt_nonneg _
      linarith only [hA v, hneg, hnonneg]
    have h := LinearMap.abs_trace_le_of_sqrt_apply_le_mul_sqrt_apply
      (g.inner x).toBilinForm
      (fun v w => by simpa only [ContinuousLinearMap.toBilinForm_apply] using g.symm x v w)
      (fun v hv => by simpa only [ContinuousLinearMap.toBilinForm_apply] using g.pos x v hv)
      A c hcnonneg (fun v => by
        simpa only [ContinuousLinearMap.toBilinForm_apply] using hA v)
    simpa only [hfr] using h

end SmoothRiemannianMetric

end DifferentialGeometry

end
