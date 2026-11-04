module

public import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Components.Defs
public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCovariantDerivative

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorTrivProj_eq_tensorRSChartE_section_repr_aux
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M) :
    tensorTrivProj (I := I) (M := M) g r s S α =
      tensorRSChartESectionRepr (I := I) r s α (fun b => S.toSection b) := by
  funext x
  rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem fderiv_tensorTrivProj_pullback_apply_eq_triv_intrinsic_aux
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s) {b : M}
    (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) (w : E) :
    fderiv ℝ
        (tensorTrivProj (I := I) (M := M) g r s S α ∘ (extChartAt I α).symm)
        (extChartAt I α b) w =
      (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
        (tensorRSIntrinsicChartCLM (I := I) r s α (fun b' => S.toSection b') b
          (trivFromE (I := I) α b w)) := by
  classical
  rw [tensorTrivProj_eq_tensorRSChartE_section_repr_aux (I := I) (M := M) g r s S α]
  rw [tensorRSIntrinsicChartCLM_apply
    (I := I) r s α (fun b' => S.toSection b') b
    (trivFromE (I := I) α b w)]
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  rw [(trivializationAt E (TangentSpace (I)) (α)).continuousLinearMapAt_symmL (R := ℝ) hb_base w]
  unfold tensorRSChartFiberFromModel
  have hb_baseRS : b ∈ (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α).baseSet := by
    change b ∈ ((trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α).baseSet) ∩
      ((trivializationAt (Tensor0SModel s ℝ E)
        (fun y : M => Tensor0SSpace s I y) α).baseSet)
    refine ⟨?_, ?_⟩
    · change b ∈ (trivializationAt E (TangentSpace I) α).baseSet
      exact hb_base
    · change b ∈ (trivializationAt E (TangentSpace I) α).baseSet
      exact hb_base
  exact ((trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt_symmL
    (R := ℝ) hb_baseRS _).symm

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem tensorRSIntrinsicChartCLM_apply_eq_covariantDerivative_sub_corrections
    (r s : ℕ) (g : SmoothRiemannianMetric I M) (α : M)
    (T : Π b' : M, TensorRSSpace r s I b')
    (X : Π b' : M, TangentSpace I b') (b : M) :
    tensorRSIntrinsicChartCLM (I := I) r s α T b (X b) =
      chartTensorRSCovariantDerivative (I := I) r s g α T X b
        - (∑ k : Fin r,
            chartTensorRSInputSlotCorrection (I := I) r s g α T X b k)
        + (∑ l : Fin s,
            chartTensorRSOutputSlotCorrection (I := I) r s g α T X b l) := by
  classical
  rw [chartTensorRSCovariantDerivative_def
    (I := I) r s g α T X b]
  abel

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem fderiv_trivialization_eq_covariantDerivative_add_correction
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s) {b : M}
    (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (X : Π b' : M, TangentSpace I b') (w : E)
    (hX : X b = trivFromE (I := I) α b w) :
    fderiv ℝ
        (tensorTrivProj (I := I) (M := M) g r s S α ∘ (extChartAt I α).symm)
        (extChartAt I α b) w =
      (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
        ( chartTensorRSCovariantDerivative (I := I) r s g α
            (fun b' => S.toSection b') X b
          - (∑ k : Fin r,
              chartTensorRSInputSlotCorrection (I := I) r s g α
                (fun b' => S.toSection b') X b k)
          + (∑ l : Fin s,
              chartTensorRSOutputSlotCorrection (I := I) r s g α
                (fun b' => S.toSection b') X b l) ) := by
  classical
  rw [fderiv_tensorTrivProj_pullback_apply_eq_triv_intrinsic_aux
    (I := I) (M := M) g r s α S hb w]
  rw [show trivFromE (I := I) α b w = X b from hX.symm]
  rw [tensorRSIntrinsicChartCLM_apply_eq_covariantDerivative_sub_corrections
    (I := I) r s g α (fun b' => S.toSection b') X b]

end Connection
end Geometry
end DifferentialGeometry

end
