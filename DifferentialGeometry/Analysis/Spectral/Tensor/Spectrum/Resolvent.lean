module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.Defs

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.L2.Hilbert

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

noncomputable def tensorResolventL2 (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    TensorL2 r s g →L[ℝ] TensorL2 r s g :=
  (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s).comp
    (Variational.tensorResolvent (I := I) (M := M) g r s)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma tensorResolventL2_apply (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (f : TensorL2 r s g) :
    tensorResolventL2 (I := I) (M := M) g r s f =
      Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
        (Variational.tensorResolvent (I := I) (M := M) g r s f) := rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma inner_tensorResolventL2_eq_inner_tensorResolvent
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (f h : TensorL2 r s g) :
    ⟪tensorResolventL2 (I := I) (M := M) g r s f, h⟫_ℝ =
      ⟪Variational.tensorResolvent (I := I) (M := M) g r s f,
        Variational.tensorResolvent (I := I) (M := M) g r s h⟫_ℝ := by
  rw [tensorResolventL2_apply]
  have hvar := Variational.tensorResolvent_inner_eq_lpFunctional (I := I) (M := M) g r s h
    (Variational.tensorResolvent (I := I) (M := M) g r s f)
  rw [← hvar]
  exact real_inner_comm _ _

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventL2_symm
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (f h : TensorL2 r s g) :
    ⟪tensorResolventL2 (I := I) (M := M) g r s f, h⟫_ℝ =
      ⟪f, tensorResolventL2 (I := I) (M := M) g r s h⟫_ℝ := by
  rw [inner_tensorResolventL2_eq_inner_tensorResolvent (I := I) (M := M) g r s f h]
  rw [show ⟪f, tensorResolventL2 (I := I) (M := M) g r s h⟫_ℝ =
      ⟪tensorResolventL2 (I := I) (M := M) g r s h, f⟫_ℝ from real_inner_comm _ _]
  rw [inner_tensorResolventL2_eq_inner_tensorResolvent (I := I) (M := M) g r s h f]
  exact real_inner_comm _ _

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventL2_isSelfAdjoint
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    IsSelfAdjoint (tensorResolventL2 (I := I) (M := M) g r s) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f h
  exact tensorResolventL2_symm (I := I) (M := M) g r s f h




end DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum

end
