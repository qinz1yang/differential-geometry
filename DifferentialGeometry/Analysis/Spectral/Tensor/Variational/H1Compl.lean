module

public import Mathlib.Topology.UniformSpace.Completion
public import Mathlib.Topology.Algebra.GroupCompletion
public import Mathlib.Analysis.Normed.Group.Completion
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Operator.Extend
public import DifferentialGeometry.Analysis.Integration.L2.Hilbert.Defs
public import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.PreHilbert
public import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.H1Compl.Defs

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.Variational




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

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] lemma smoothToTensorH1Compl_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensorH1 g r s) :
    H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s S =
      (S : H1Compl.TensorH1Compl g r s) :=
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
@[simp] lemma smoothCcTensorH1ToTensorL2Lin_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensorH1 g r s) :
    H1Compl.smoothCcTensorH1ToTensorL2Lin (I := I) (M := M) g r s S =
      (S.toCcTensor : TensorL2 r s g) := rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma smoothCcTensorH1ToTensorL2_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensorH1 g r s) :
    H1Compl.smoothCcTensorH1ToTensorL2 (I := I) (M := M) g r s S =
      (S.toCcTensor : TensorL2 r s g) := rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma TensorH1ComplToTensorL2_smoothToTensorH1Compl
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensorH1 g r s) :
    H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
        (H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s S) =
      H1Compl.smoothCcTensorH1ToTensorL2 (I := I) (M := M) g r s S := by
  unfold H1Compl.TensorH1ComplToTensorL2
  rw [ContinuousLinearMap.extend_completionToComplL]
  simpa only [H1Compl.smoothToTensorH1Compl, UniformSpace.Completion.coe_toComplL] using
    ContinuousLinearMap.fromCompletion_apply_coe
      (H1Compl.smoothCcTensorH1ToTensorL2 (I := I) (M := M) g r s) S

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensorH1 g r s) :
    H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
        (H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s S) =
      (S.toCcTensor : TensorL2 r s g) := by
  rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl,
    smoothCcTensorH1ToTensorL2_apply]




end DifferentialGeometry.Analysis.Spectral.Tensor.Variational

end
