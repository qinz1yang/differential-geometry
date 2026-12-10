module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.CompactInclusion
public import DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum.Resolvent
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section

section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral.Intrinsic


open DifferentialGeometry.Analysis.Integration.L2.Hilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorResolventL2_eq_comp (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    Tensor.Spectrum.tensorResolventL2 (I := I) (M := M) g r s =
      (Tensor.Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s).comp
        (Tensor.Variational.tensorResolvent (I := I) (M := M) g r s) := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorResolventL2_apply_eq_comp
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (f : TensorL2 r s g) :
    (Tensor.Spectrum.tensorResolventL2 (I := I) (M := M) g r s) f =
      (Tensor.Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s)
        ((Tensor.Variational.tensorResolvent (I := I) (M := M) g r s) f) := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventL2_isCompactOperator_of_isCompactOperator
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h_H1L2 :
      IsCompactOperator
        (Tensor.Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s)) :
    IsCompactOperator (Tensor.Spectrum.tensorResolventL2 (I := I) (M := M) g r s) := by
  have h_comp : IsCompactOperator
      ((fun v : Tensor.Variational.H1Compl.TensorH1Compl g r s =>
          Tensor.Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s v) ∘
        (fun f : TensorL2 r s g =>
          Tensor.Variational.tensorResolvent (I := I) (M := M) g r s f)) :=
    h_H1L2.comp_clm (Tensor.Variational.tensorResolvent (I := I) (M := M) g r s)
  exact h_comp

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventL2_isCompactOperator_and_isSelfAdjoint
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h_H1L2 :
      IsCompactOperator
        (Tensor.Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s)) :
    IsCompactOperator (Tensor.Spectrum.tensorResolventL2 (I := I) (M := M) g r s) ∧
      IsSelfAdjoint (Tensor.Spectrum.tensorResolventL2 (I := I) (M := M) g r s) :=
  ⟨tensorResolventL2_isCompactOperator_of_isCompactOperator
    (I := I) (M := M) g r s h_H1L2,
   Tensor.Spectrum.tensorResolventL2_isSelfAdjoint (I := I) (M := M) g r s⟩


end Spectral.Intrinsic
end Analysis
end DifferentialGeometry

end
end

noncomputable section

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.Hilbert
open DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompleteSpace E] in
theorem tensorResolventL2_isCompactOperator
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s) :=
  Intrinsic.tensorResolventL2_isCompactOperator_of_isCompactOperator
    (I := I) (M := M) g r s
    (tensorH1ComplToTensorL2_isCompactOperator_intrinsic
      (I := I) (M := M) g r s)

omit [CompleteSpace E] in
theorem tensorResolventL2_isCompactOperator_and_isSelfAdjoint
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s) ∧
      IsSelfAdjoint (tensorResolventL2 (I := I) (M := M) g r s) :=
  ⟨tensorResolventL2_isCompactOperator (I := I) (M := M) g r s,
   tensorResolventL2_isSelfAdjoint (I := I) (M := M) g r s⟩

end Spectral
end Analysis
end DifferentialGeometry

end
