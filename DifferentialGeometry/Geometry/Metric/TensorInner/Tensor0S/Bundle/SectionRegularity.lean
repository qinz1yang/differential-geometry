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
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Chart.ContinuousLinearMap
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.CoordinateTensorInner

public section

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap Bornology
open scoped Manifold Topology Bundle ContDiff BigOperators Matrix

namespace DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Bundle



open DifferentialGeometry.Geometry.Metric.PointwiseInner
open DifferentialGeometry.Geometry.TensorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {n : ℕ}

lemma chartTensorInnerPointwise_0s_continuousOn_smooth_args
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∀ (s : ℕ)
    (T S : M → ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ)
    (_hT : ContinuousOn T (trivializationAt E (TangentSpace I) α).baseSet)
    (_hS : ContinuousOn S (trivializationAt E (TangentSpace I) α).baseSet),
      ContinuousOn (fun b : M =>
          Chart.chartTensorInnerPointwise0s (I := I) (M := M) s g α b (T b) (S b))
        (trivializationAt E (TangentSpace I) α).baseSet := by
  intro s
  induction s with
  | zero =>
      intro T S hT hS
      have heval0 : Continuous
          (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) ℝ =>
            T (fun i => Fin.elim0 i)) :=
        continuous_id.eval_const _
      have heq : (fun b : M =>
          Chart.chartTensorInnerPointwise0s (I := I) (M := M) 0 g α b (T b) (S b)) =
          fun b : M =>
            ((T b) (fun i => Fin.elim0 i)) * ((S b) (fun i => Fin.elim0 i)) := by
        funext b
        rw [Chart.chartTensorInnerPointwise_0s_zero]
      rw [heq]
      exact (heval0.comp_continuousOn hT).mul (heval0.comp_continuousOn hS)
  | succ s ih =>
      intro T S hT hS
      have heq : (fun b : M =>
          Chart.chartTensorInnerPointwise0s (I := I) (M := M) (s + 1) g α b (T b) (S b)) =
          fun b : M =>
            ∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g α b)⁻¹ i j *
                  Chart.chartTensorInnerPointwise0s (I := I) (M := M) s g α b
                    ((T b).curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
                    ((S b).curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) := by
        funext b
        rw [Chart.chartTensorInnerPointwise_0s_succ]
      rw [heq]
      refine continuousOn_finsetSum _ (fun i _ => ?_)
      refine continuousOn_finsetSum _ (fun j _ => ?_)
      refine ContinuousOn.mul ?_ ?_
      · exact (Chart.chartGramMatrix_inv_entry_contMDiffOn (I := I) g α i j).continuousOn
      · have hT_curry : ContinuousOn
            (fun b : M => (T b).curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
            (trivializationAt E (TangentSpace I) α).baseSet := by
          have hheq : (fun b : M => (T b).curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) =
              fun b : M => Chart.curryLeftAtCLM (E := E) s ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) (T b) := by
            funext b
            rw [Chart.curryLeftAtCLM_apply]
          rw [hheq]
          exact (Chart.curryLeftAtCLM (E := E) s ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)).continuous.comp_continuousOn hT
        have hS_curry : ContinuousOn
            (fun b : M => (S b).curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j))
            (trivializationAt E (TangentSpace I) α).baseSet := by
          have hheq : (fun b : M => (S b).curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) =
              fun b : M => Chart.curryLeftAtCLM (E := E) s ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) (S b) := by
            funext b
            rw [Chart.curryLeftAtCLM_apply]
          rw [hheq]
          exact (Chart.curryLeftAtCLM (E := E) s ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)).continuous.comp_continuousOn hS
        exact ih _ _ hT_curry hS_curry

lemma chartTensorInnerPointwise_0s_contMDiffOn_smooth_args
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∀ (s : ℕ)
    (T S : M → ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ)
    (_hT : ∀ φ : Fin s → Fin (Module.finrank ℝ E),
      ContMDiffOn I 𝓘(ℝ) ∞
        (fun b : M => (T b) (fun k : Fin s => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ k)))
        (trivializationAt E (TangentSpace I) α).baseSet)
    (_hS : ∀ φ : Fin s → Fin (Module.finrank ℝ E),
      ContMDiffOn I 𝓘(ℝ) ∞
        (fun b : M => (S b) (fun k : Fin s => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ k)))
        (trivializationAt E (TangentSpace I) α).baseSet),
      ContMDiffOn I 𝓘(ℝ) ∞
        (fun b : M =>
          Chart.chartTensorInnerPointwise0s (I := I) (M := M) s g α b (T b) (S b))
        (trivializationAt E (TangentSpace I) α).baseSet := by
  intro s
  induction s with
  | zero =>
      intro T S hT hS
      have heq : (fun b : M =>
          Chart.chartTensorInnerPointwise0s (I := I) (M := M) 0 g α b (T b) (S b)) =
          fun b : M =>
            ((T b) (fun i => Fin.elim0 i)) * ((S b) (fun i => Fin.elim0 i)) := by
        funext b
        rw [Chart.chartTensorInnerPointwise_0s_zero]
      rw [heq]
      have hT0 := hT (fun i : Fin 0 => Fin.elim0 i)
      have hS0 := hS (fun i : Fin 0 => Fin.elim0 i)
      have hempty :
          (fun k : Fin 0 => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) ((fun i : Fin 0 => Fin.elim0 i) k))
            = (fun i : Fin 0 => (Fin.elim0 i : E)) := by
        funext i
        exact Fin.elim0 i
      have hT_smooth :
          ContMDiffOn I 𝓘(ℝ) ∞
            (fun b : M => (T b) (fun i => Fin.elim0 i))
            (trivializationAt E (TangentSpace I) α).baseSet := by
        have : (fun b : M => (T b) (fun i : Fin 0 => Fin.elim0 i)) =
            (fun b : M => (T b)
              (fun k : Fin 0 =>
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) ((fun i : Fin 0 => Fin.elim0 i) k))) := by
          funext b
          congr 1
          rw [hempty]
        rw [this]
        exact hT0
      have hS_smooth :
          ContMDiffOn I 𝓘(ℝ) ∞
            (fun b : M => (S b) (fun i => Fin.elim0 i))
            (trivializationAt E (TangentSpace I) α).baseSet := by
        have : (fun b : M => (S b) (fun i : Fin 0 => Fin.elim0 i)) =
            (fun b : M => (S b)
              (fun k : Fin 0 =>
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) ((fun i : Fin 0 => Fin.elim0 i) k))) := by
          funext b
          congr 1
          rw [hempty]
        rw [this]
        exact hS0
      exact hT_smooth.mul hS_smooth
  | succ s ih =>
      intro T S hT hS
      have heq : (fun b : M =>
          Chart.chartTensorInnerPointwise0s (I := I) (M := M) (s + 1) g α b (T b) (S b)) =
          fun b : M =>
            ∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g α b)⁻¹ i j *
                  Chart.chartTensorInnerPointwise0s (I := I) (M := M) s g α b
                    ((T b).curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
                    ((S b).curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) := by
        funext b
        rw [Chart.chartTensorInnerPointwise_0s_succ]
      rw [heq]
      refine contMDiffOn_finsetSum (fun i _ => ?_)
      refine contMDiffOn_finsetSum (fun j _ => ?_)
      refine ContMDiffOn.mul ?_ ?_
      · exact Chart.chartGramMatrix_inv_entry_contMDiffOn (I := I) g α i j
      · refine ih
            (fun b : M => (T b).curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
            (fun b : M => (S b).curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j))
            ?_ ?_
        · intro ψ
          set ψ' : Fin (s + 1) → Fin (Module.finrank ℝ E) :=
            Fin.cons (α := fun _ => Fin (Module.finrank ℝ E)) i ψ with hψ'
          have hψ'_zero : ψ' 0 = i := by
            simp [hψ']
          have hψ'_succ : ∀ k : Fin s, ψ' k.succ = ψ k := by
            intro k
            simp [hψ']
          have heq' :
              (fun b : M => ((T b).curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
                  (fun k : Fin s => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (ψ k)))
                = fun b : M =>
                    (T b) (fun k : Fin (s + 1) =>
                      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (ψ' k)) := by
            funext b
            rw [ContinuousMultilinearMap.curryLeft_apply]
            congr 1
            funext k
            refine Fin.cases ?_ ?_ k
            · rw [hψ'_zero]
              simp
            · intro k'
              rw [hψ'_succ k']
              simp
          rw [heq']
          exact hT ψ'
        · intro ψ
          set ψ' : Fin (s + 1) → Fin (Module.finrank ℝ E) :=
            Fin.cons (α := fun _ => Fin (Module.finrank ℝ E)) j ψ with hψ'
          have hψ'_zero : ψ' 0 = j := by
            simp [hψ']
          have hψ'_succ : ∀ k : Fin s, ψ' k.succ = ψ k := by
            intro k
            simp [hψ']
          have heq' :
              (fun b : M => ((S b).curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j))
                  (fun k : Fin s => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (ψ k)))
                = fun b : M =>
                    (S b) (fun k : Fin (s + 1) =>
                      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (ψ' k)) := by
            funext b
            rw [ContinuousMultilinearMap.curryLeft_apply]
            congr 1
            funext k
            refine Fin.cases ?_ ?_ k
            · rw [hψ'_zero]; simp
            · intro k'
              rw [hψ'_succ k']; simp
          rw [heq']
          exact hS ψ'

theorem chartLocal_continuous_inner_of_smooth_sections
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (T S : ∀ y : M, Tensor0SSpace s I y) (α : M)
    (hTα : ContinuousOn
      (fun b : M => (TensorField.Tensor0SSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b)
          (T b)).compContinuousLinearMap
          (fun _ : Fin s => Coordinates.InnerBridge.chartTrivializationLinearMapSymm (I := I) (M := M) α b))
      (trivializationAt E (TangentSpace I) α).baseSet)
    (hSα : ContinuousOn
      (fun b : M => (TensorField.Tensor0SSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b)
          (S b)).compContinuousLinearMap
          (fun _ : Fin s => Coordinates.InnerBridge.chartTrivializationLinearMapSymm (I := I) (M := M) α b))
      (trivializationAt E (TangentSpace I) α).baseSet) :
    ContinuousOn
      (fun b : M =>
        covariantTensorInnerPointwise (I := I) (M := M) s g b
          (TensorField.Tensor0SSpace.toModel
            (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b) (T b))
          (TensorField.Tensor0SSpace.toModel
            (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b) (S b)))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  have hbridge : ∀ b ∈ (trivializationAt E (TangentSpace I) α).baseSet,
      covariantTensorInnerPointwise (I := I) (M := M) s g b
        (TensorField.Tensor0SSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b) (T b))
        (TensorField.Tensor0SSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b) (S b)) =
      Chart.chartTensorInnerPointwise0s (I := I) (M := M) s g α b
        ((TensorField.Tensor0SSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b)
          (T b)).compContinuousLinearMap
          (fun _ : Fin s => Coordinates.InnerBridge.chartTrivializationLinearMapSymm (I := I) (M := M) α b))
        ((TensorField.Tensor0SSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b)
          (S b)).compContinuousLinearMap
          (fun _ : Fin s => Coordinates.InnerBridge.chartTrivializationLinearMapSymm (I := I) (M := M) α b)) := by
    intro b hb
    exact Coordinates.tensorInnerPointwise_0s_bridge_identity (I := I) (M := M) g α s hb _ _
  refine ContinuousOn.congr ?_ hbridge
  exact chartTensorInnerPointwise_0s_continuousOn_smooth_args
    (I := I) (M := M) g α s _ _ hTα hSα

theorem continuous_inner_of_smooth_sections
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (T S : ∀ y : M, Tensor0SSpace s I y)
    (hT_charts : ∀ α : M, ContinuousOn
      (fun b : M => (TensorField.Tensor0SSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b)
          (T b)).compContinuousLinearMap
          (fun _ : Fin s => Coordinates.InnerBridge.chartTrivializationLinearMapSymm (I := I) (M := M) α b))
      (trivializationAt E (TangentSpace I) α).baseSet)
    (hS_charts : ∀ α : M, ContinuousOn
      (fun b : M => (TensorField.Tensor0SSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b)
          (S b)).compContinuousLinearMap
          (fun _ : Fin s => Coordinates.InnerBridge.chartTrivializationLinearMapSymm (I := I) (M := M) α b))
      (trivializationAt E (TangentSpace I) α).baseSet) :
    Continuous (fun b : M =>
      covariantTensorInnerPointwise (I := I) (M := M) s g b
        (TensorField.Tensor0SSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b) (T b))
        (TensorField.Tensor0SSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b) (S b))) := by
  rw [continuous_iff_continuousAt]
  intro b
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) b).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt _ _ b
  have hOpen : IsOpen (trivializationAt E (TangentSpace I) b).baseSet :=
    (trivializationAt E (TangentSpace I) b).open_baseSet
  have hLocal := chartLocal_continuous_inner_of_smooth_sections
    (I := I) (M := M) g s T S b (hT_charts b) (hS_charts b)
  exact hLocal.continuousAt (hOpen.mem_nhds hb_base)



end DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Bundle

end
