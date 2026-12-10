module

public import Mathlib.Topology.UniformSpace.Completion
public import Mathlib.Topology.Algebra.GroupCompletion
public import Mathlib.Analysis.Normed.Group.Completion
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Operator.Extend
public import DifferentialGeometry.Analysis.Integration.L2.Hilbert.Defs
public import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.PreHilbert

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.Variational


namespace H1Compl

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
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

abbrev TensorH1Compl (g : SmoothRiemannianMetric I M) (r s : ℕ) : Type _ :=
  UniformSpace.Completion (SmoothCcTensorH1 g r s)

noncomputable def smoothToTensorH1Compl
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    SmoothCcTensorH1 g r s →L[ℝ] TensorH1Compl g r s :=
  UniformSpace.Completion.toComplL

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma norm_sq_eq_inner_self
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (S : Integration.L2.SmoothSections.SmoothCcTensor g r s) :
    ‖S‖ ^ 2 = Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g r s S.toFun S.toFun := by
  have h := real_inner_self_eq_norm_sq S
  rw [Integration.L2.SmoothSections.SmoothCcTensor.inner_def] at h
  exact h.symm

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma _root_.DifferentialGeometry.Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1.norm_sq_eq_inner_self
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (S : SmoothCcTensorH1 g r s) :
    ‖S‖ ^ 2 =
      tensorH1Inner (I := I) (M := M) g r s S.toCcTensor S.toCcTensor := by
  have h := real_inner_self_eq_norm_sq S
  rw [SmoothCcTensorH1.inner_def] at h
  exact h.symm

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma _root_.DifferentialGeometry.Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1.l2NormSq_le_h1NormSq
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (S : SmoothCcTensorH1 g r s) :
    ‖S.toCcTensor‖ ^ 2 ≤ ‖S‖ ^ 2 := by
  rw [H1Compl.norm_sq_eq_inner_self (I := I) (M := M) S.toCcTensor,
    SmoothCcTensorH1.norm_sq_eq_inner_self (I := I) (M := M) S,
    tensorH1Inner_def]
  have h_grad_nonneg :
      0 ≤ ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g r s
              S.toCcTensor S.toCcTensor x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    refine MeasureTheory.integral_nonneg ?_
    intro x
    exact tensorCovDerivPointwiseInner_nonneg (I := I) (M := M) g r s
      S.toCcTensor x
  linarith

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma _root_.DifferentialGeometry.Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1.l2Norm_le_h1Norm
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (S : SmoothCcTensorH1 g r s) :
    ‖S.toCcTensor‖ ≤ ‖S‖ := by
  have h_sq := SmoothCcTensorH1.l2NormSq_le_h1NormSq (I := I) (M := M) S
  have h_rhs_nn : 0 ≤ ‖S‖ := norm_nonneg _
  exact abs_le_of_sq_le_sq' h_sq h_rhs_nn |>.2

noncomputable def smoothCcTensorH1ToTensorL2Lin
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    SmoothCcTensorH1 g r s →ₗ[ℝ] TensorL2 r s g where
  toFun S := (S.toCcTensor : TensorL2 r s g)
  map_add' S T := by
    change ((S + T).toCcTensor : TensorL2 r s g) =
      (S.toCcTensor : TensorL2 r s g) + (T.toCcTensor : TensorL2 r s g)
    rw [SmoothCcTensorH1.toCcTensor_add]
    exact UniformSpace.Completion.coe_add _ _
  map_smul' c S := by
    change ((c • S).toCcTensor : TensorL2 r s g) =
      c • (S.toCcTensor : TensorL2 r s g)
    rw [SmoothCcTensorH1.toCcTensor_smul]
    exact UniformSpace.Completion.coe_smul _ _

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma smoothCcTensorH1ToTensorL2Lin_norm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensorH1 g r s) :
    ‖smoothCcTensorH1ToTensorL2Lin (I := I) (M := M) g r s S‖ ≤ 1 * ‖S‖ := by
  have h_coe_norm :
      ‖(S.toCcTensor : TensorL2 r s g)‖ = ‖S.toCcTensor‖ :=
    UniformSpace.Completion.norm_coe _
  calc ‖smoothCcTensorH1ToTensorL2Lin (I := I) (M := M) g r s S‖
      = ‖(S.toCcTensor : TensorL2 r s g)‖ := rfl
    _ = ‖S.toCcTensor‖ := h_coe_norm
    _ ≤ 1 * ‖S‖ := by
      rw [one_mul]
      exact SmoothCcTensorH1.l2Norm_le_h1Norm (I := I) (M := M) S

noncomputable def smoothCcTensorH1ToTensorL2
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    SmoothCcTensorH1 g r s →L[ℝ] TensorL2 r s g :=
  let _ : I.Boundaryless := inferInstance
  (smoothCcTensorH1ToTensorL2Lin (I := I) (M := M) g r s).mkContinuous 1
    (fun S => smoothCcTensorH1ToTensorL2Lin_norm_le (I := I) (M := M) g r s S)

noncomputable def TensorH1ComplToTensorL2
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    TensorH1Compl g r s →L[ℝ] TensorL2 r s g :=
  let _ : I.Boundaryless := inferInstance
  ContinuousLinearMap.extend (smoothCcTensorH1ToTensorL2 (I := I) (M := M) g r s)
    (UniformSpace.Completion.toComplL :
      SmoothCcTensorH1 g r s →L[ℝ] TensorH1Compl g r s)

end H1Compl


end DifferentialGeometry.Analysis.Spectral.Tensor.Variational

end
