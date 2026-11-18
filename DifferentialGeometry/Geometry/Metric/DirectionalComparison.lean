module

public import DifferentialGeometry.Analysis.InnerProductSpace.DirectionalSaturation
public import DifferentialGeometry.Geometry.Metric.Scaling

@[expose] public section

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff InnerProductSpace

namespace DifferentialGeometry.Geometry.Metric

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem abs_sub_le_of_common_unit_metric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (x : M) {c : ℝ} (hc : 0 < c)
    (f₁ f₂ : TangentSpace I x →L[ℝ] ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h₁ : ∀ w, |f₁ w| ≤ (1 + ε) * Real.sqrt (c * g.inner x w w))
    (h₂ : ∀ w, |f₂ w| ≤ (1 + ε) * Real.sqrt (c * g.inner x w w))
    (v : TangentSpace I x) (hv : c * g.inner x v v = 1) (hv₁ : 1 - ε ≤ f₁ v)
    (hv₂ : 1 - ε ≤ f₂ v) (w : TangentSpace I x) (hw : c * g.inner x w w = 1) :
    |f₁ w - f₂ w| ≤ 2 * Real.sqrt (4 * ε + ε ^ 2) := by
  let bR : RiemannianBundle (fun y : M => TangentSpace I y) :=
    ⟨(scaleMetric c hc g).toRiemannianMetric⟩
  have hnorm : ∀ u : TangentSpace I x, ‖u‖ = Real.sqrt (c * g.inner x u u) := by
    intro u
    rw [← Real.sqrt_sq (norm_nonneg u), ← real_inner_self_eq_norm_sq]
    congr 1
  have hf₁ : ‖f₁‖ ≤ 1 + ε := ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun u => by
    rw [Real.norm_eq_abs, hnorm]
    exact h₁ u
  have hf₂ : ‖f₂‖ ≤ 1 + ε := ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun u => by
    rw [Real.norm_eq_abs, hnorm]
    exact h₂ u
  have hv1 : ‖v‖ = 1 := by rw [hnorm, hv, Real.sqrt_one]
  have hsat := ContinuousLinearMap.norm_sub_le_of_common_unit_saturation f₁ f₂ hε hf₁ hf₂ v hv1
    hv₁ hv₂
  have hle := (f₁ - f₂).le_opNorm w
  rw [hnorm w, hw, Real.sqrt_one, mul_one, Real.norm_eq_abs] at hle
  exact hle.trans hsat

end DifferentialGeometry.Geometry.Metric
