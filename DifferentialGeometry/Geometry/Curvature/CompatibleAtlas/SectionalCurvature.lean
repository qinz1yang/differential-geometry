module

public import DifferentialGeometry.Geometry.Curvature.Riemann.FiniteMetric

public section

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry


theorem sectionalCurvature_nonneg_of_chart_coefficients
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
    {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (hn : (2 : ℕ∞ω) ≤ n)
    (hchart : ∀ x : M, ∃ (e : PartialDiffeomorph I (modelWithCornersSelf ℝ E) M E 3)
      (c : E → E →L[ℝ] E →L[ℝ] ℝ), x ∈ e.source ∧
      (∀ y ∈ e.target, ∀ v w : E, g.inner (e.symm y)
        (mfderiv (modelWithCornersSelf ℝ E) I e.symm y v)
        (mfderiv (modelWithCornersSelf ℝ E) I e.symm y w) = c y v w) ∧
      (∀ y ∈ e.target, ∀ v w : E, 0 ≤ Curvature.Coordinates.MetricJet.coefficientSectional c y v w)) :
    ∀ (x : M) (v w : TangentSpace I x), 0 ≤ g.sectionalCurvature x v w := by
  intro x v w
  obtain ⟨e, c, hx, hreal, hsign⟩ := hchart x
  let B : E → E →L[ℝ] E →L[ℝ] ℝ := fun y =>
    (g.inner (e.symm y) : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp
      (mfderiv (modelWithCornersSelf ℝ E) I e.symm y : E →L[ℝ] E)
      (mfderiv (modelWithCornersSelf ℝ E) I e.symm y : E →L[ℝ] E)
  have hB : B =ᶠ[𝓝 (e x)] c := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with y hy
    ext a b
    exact hreal y hy a b
  have hGram : DifferentialGeometry.Geometry.Metric.Convergence.Curvature.coefficientGram B =ᶠ[𝓝 (e x)] DifferentialGeometry.Geometry.Metric.Convergence.Curvature.coefficientGram c :=
    hB.mono fun y hy => congrArg (DifferentialGeometry.Geometry.Metric.Convergence.Curvature.coefficientGramCLM E) hy
  rw [g.sectionalCurvature_eq_coefficientSectional hn e hx]
  change 0 ≤ Curvature.Coordinates.MetricJet.coefficientSectional B (e x)
    (mfderiv I (modelWithCornersSelf ℝ E) e x v)
    (mfderiv I (modelWithCornersSelf ℝ E) e x w)
  have heq : ∀ a b : E, Curvature.Coordinates.MetricJet.coefficientSectional B (e x) a b =
      Curvature.Coordinates.MetricJet.coefficientSectional c (e x) a b := by
    intro a b
    unfold Curvature.Coordinates.MetricJet.coefficientSectional DifferentialGeometry.Geometry.Metric.Convergence.Curvature.coefficientRm04
    rw [DifferentialGeometry.Geometry.Metric.Convergence.Curvature.jet2_congr_of_eventuallyEq hGram, hB.eq_of_nhds]
  let a : E := mfderiv I (modelWithCornersSelf ℝ E) e x v
  let b : E := mfderiv I (modelWithCornersSelf ℝ E) e x w
  change 0 ≤ Curvature.Coordinates.MetricJet.coefficientSectional B (e x) a b
  exact (heq a b).symm ▸ hsign (e x) (e.map_source hx) a b

end DifferentialGeometry.Geometry
