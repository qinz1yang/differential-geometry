module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Topology.VectorBundle.Riemannian
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Analysis.Matrix.ContMDiffInverse

@[expose] public section

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap Bornology
open scoped Manifold Topology Bundle ContDiff BigOperators Matrix

namespace DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Chart



open DifferentialGeometry.Geometry.TensorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

lemma chartGramMatrix_inv_entry_contMDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M => (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g α b)⁻¹ i j)
      (trivializationAt E (TangentSpace I) α).baseSet := by
  classical
  let A : M → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun b r c => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g α b r c
  have hA : ContMDiffOn I 𝓘(ℝ, Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → ℝ) ∞ A
      (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [contMDiffOn_pi_module_iff]
    intro r
    rw [contMDiffOn_pi_module_iff]
    intro c
    exact DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_entry_contMDiffOn
      (I := I) g α r c
  have hpos : ∀ b ∈ (trivializationAt E (TangentSpace I) α).baseSet,
      (Matrix.of (A b)).PosDef := by
    intro b hb
    have hmat : Matrix.of (A b) =
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g α b := by
      ext r c
      rw [Matrix.of_apply]
    rw [hmat]
    exact DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_posDef (I := I) g α hb
  convert ContMDiffOn.matrix_inv_entry A hA hpos i j using 1
  funext b
  have hmat : Matrix.of (A b) =
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g α b := by
    ext r c
    rw [Matrix.of_apply]
  rw [hmat]

noncomputable def chartTensorInnerPointwise0s :
    (s : ℕ) → SmoothRiemannianMetric I M → (α : M) → (b : M) →
      Tensor0SModel s ℝ E →
      Tensor0SModel s ℝ E → ℝ
  | 0, _g, _α, _b, S, T =>
      S (fun i => Fin.elim0 i) * T (fun i => Fin.elim0 i)
  | s + 1, g, α, b, S, T =>
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g α b)⁻¹ i j *
          chartTensorInnerPointwise0s s g α b
            (S.curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
            (T.curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j))

lemma chartTensorInnerPointwise_0s_zero
    (g : SmoothRiemannianMetric I M) (α b : M)
    (S T : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) ℝ) :
    chartTensorInnerPointwise0s (I := I) (M := M) 0 g α b S T =
      S (fun i => Fin.elim0 i) * T (fun i => Fin.elim0 i) := rfl

lemma chartTensorInnerPointwise_0s_succ
    (g : SmoothRiemannianMetric I M) (α b : M) (s : ℕ)
    (S T : ContinuousMultilinearMap ℝ (fun _ : Fin (s + 1) => E) ℝ) :
    chartTensorInnerPointwise0s (I := I) (M := M) (s + 1) g α b S T =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g α b)⁻¹ i j *
          chartTensorInnerPointwise0s (I := I) (M := M) s g α b
            (S.curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
            (T.curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) := rfl

lemma chartTensorInnerPointwise_0s_contMDiffOn
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∀ (s : ℕ) (S T : Tensor0SModel s ℝ E),
      ContMDiffOn I 𝓘(ℝ) ∞
        (fun b : M =>
          chartTensorInnerPointwise0s (I := I) (M := M) s g α b S T)
        (trivializationAt E (TangentSpace I) α).baseSet := by
  intro s
  induction s with
  | zero =>
      intro S T
      have heq :
          (fun b : M =>
              chartTensorInnerPointwise0s (I := I) (M := M) 0 g α b S T)
            = fun _ : M =>
              S (fun i => Fin.elim0 i) * T (fun i => Fin.elim0 i) := by
        funext b
        rw [chartTensorInnerPointwise_0s_zero]
      rw [heq]
      exact contMDiffOn_const
  | succ s ih =>
      intro S T
      have heq :
          (fun b : M =>
              chartTensorInnerPointwise0s (I := I) (M := M) (s + 1) g α b S T)
            = fun b : M =>
              ∑ i : Fin (Module.finrank ℝ E),
                ∑ j : Fin (Module.finrank ℝ E),
                  (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g α b)⁻¹ i j *
                    chartTensorInnerPointwise0s (I := I) (M := M) s g α b
                      (S.curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
                      (T.curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) := by
        funext b
        rw [chartTensorInnerPointwise_0s_succ]
      rw [heq]
      refine contMDiffOn_finsetSum (fun i _ => ?_)
      refine contMDiffOn_finsetSum (fun j _ => ?_)
      refine ContMDiffOn.mul ?_ ?_
      · exact chartGramMatrix_inv_entry_contMDiffOn (I := I) g α i j
      · exact ih
          (S.curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
          (T.curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j))

lemma chartTensorInnerPointwise_0s_add_left
    (g : SmoothRiemannianMetric I M) (α b : M) (s : ℕ)
    (S₁ S₂ T : Tensor0SModel s ℝ E) :
    chartTensorInnerPointwise0s (I := I) (M := M) s g α b (S₁ + S₂) T =
      chartTensorInnerPointwise0s (I := I) (M := M) s g α b S₁ T +
        chartTensorInnerPointwise0s (I := I) (M := M) s g α b S₂ T := by
  induction s with
  | zero =>
      change (S₁ + S₂) _ * T _ = S₁ _ * T _ + S₂ _ * T _
      rw [add_apply]; ring
  | succ s ih =>
      rw [chartTensorInnerPointwise_0s_succ,
          chartTensorInnerPointwise_0s_succ,
          chartTensorInnerPointwise_0s_succ]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hcurry :
          (S₁ + S₂).curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) =
            S₁.curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) +
              S₂.curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) := by
        ext m
        simp [ContinuousMultilinearMap.curryLeft_apply,
              add_apply]
      rw [hcurry, ih]
      ring

lemma chartTensorInnerPointwise_0s_smul_left
    (g : SmoothRiemannianMetric I M) (α b : M) (s : ℕ)
    (c : ℝ) (S T : Tensor0SModel s ℝ E) :
    chartTensorInnerPointwise0s (I := I) (M := M) s g α b (c • S) T =
      c * chartTensorInnerPointwise0s (I := I) (M := M) s g α b S T := by
  induction s with
  | zero =>
      change (c • S) _ * T _ = c * (S _ * T _)
      rw [smul_apply, smul_eq_mul]; ring
  | succ s ih =>
      rw [chartTensorInnerPointwise_0s_succ,
          chartTensorInnerPointwise_0s_succ,
          Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hcurry :
          (c • S).curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) =
            c • S.curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) := by
        ext m
        simp [ContinuousMultilinearMap.curryLeft_apply,
              smul_apply]
      rw [hcurry, ih]
      ring

lemma chartTensorInnerPointwise_0s_add_right
    (g : SmoothRiemannianMetric I M) (α b : M) (s : ℕ)
    (S T₁ T₂ : Tensor0SModel s ℝ E) :
    chartTensorInnerPointwise0s (I := I) (M := M) s g α b S (T₁ + T₂) =
      chartTensorInnerPointwise0s (I := I) (M := M) s g α b S T₁ +
        chartTensorInnerPointwise0s (I := I) (M := M) s g α b S T₂ := by
  induction s with
  | zero =>
      change S _ * (T₁ + T₂) _ = S _ * T₁ _ + S _ * T₂ _
      rw [add_apply]; ring
  | succ s ih =>
      rw [chartTensorInnerPointwise_0s_succ,
          chartTensorInnerPointwise_0s_succ,
          chartTensorInnerPointwise_0s_succ]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hcurry :
          (T₁ + T₂).curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) =
            T₁.curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) +
              T₂.curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) := by
        ext m
        simp [ContinuousMultilinearMap.curryLeft_apply,
              add_apply]
      rw [hcurry, ih]
      ring

lemma chartTensorInnerPointwise_0s_smul_right
    (g : SmoothRiemannianMetric I M) (α b : M) (s : ℕ)
    (c : ℝ) (S T : Tensor0SModel s ℝ E) :
    chartTensorInnerPointwise0s (I := I) (M := M) s g α b S (c • T) =
      c * chartTensorInnerPointwise0s (I := I) (M := M) s g α b S T := by
  induction s with
  | zero =>
      change S _ * (c • T) _ = c * (S _ * T _)
      rw [smul_apply, smul_eq_mul]; ring
  | succ s ih =>
      rw [chartTensorInnerPointwise_0s_succ,
          chartTensorInnerPointwise_0s_succ,
          Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hcurry :
          (c • T).curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) =
            c • T.curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) := by
        ext m
        simp [ContinuousMultilinearMap.curryLeft_apply,
              smul_apply]
      rw [hcurry, ih]
      ring



end DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Chart

end
