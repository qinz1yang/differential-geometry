module

public import Mathlib.Topology.UniformSpace.Completion
public import Mathlib.Topology.Algebra.GroupCompletion
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import Mathlib.Analysis.Normed.Group.Completion
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Operator.Extend
public import DifferentialGeometry.Analysis.Integration.L2.Hilbert.DenseSubset

@[expose] public section

noncomputable section

open Manifold MeasureTheory Set Filter Bundle
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Integration.L2

namespace Hilbert


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace SmoothCcTensor

section UniformInducing

variable [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r s : ℕ}

theorem _root_.DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.isUniformInducing_toL2 :
    IsUniformInducing (SmoothSections.SmoothCcTensor.toL2 (g := g) (r := r) (s := s)) := by
  have hcoe : (SmoothSections.SmoothCcTensor.toL2 (g := g) (r := r) (s := s) :
        SmoothSections.SmoothCcTensor g r s → TensorL2 r s g) =
      ((↑) : SmoothSections.SmoothCcTensor g r s →
        UniformSpace.Completion (SmoothSections.SmoothCcTensor g r s)) := by
    funext S
    exact SmoothSections.SmoothCcTensor.toL2_apply (g := g) (r := r) (s := s) S
  rw [show (SmoothSections.SmoothCcTensor.toL2 (g := g) (r := r) (s := s) :
        SmoothSections.SmoothCcTensor g r s → TensorL2 r s g) =
      ((↑) : SmoothSections.SmoothCcTensor g r s →
        UniformSpace.Completion (SmoothSections.SmoothCcTensor g r s)) from hcoe]
  exact UniformSpace.Completion.isUniformInducing_coe _

end UniformInducing

section ExtendL2

variable [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r s : ℕ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def _root_.DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.extendL2 (T : SmoothSections.SmoothCcTensor g r s →L[ℝ] F) :
    TensorL2 r s g →L[ℝ] F :=
  T.extend (SmoothSections.SmoothCcTensor.toL2 (g := g) (r := r) (s := s))

end ExtendL2

section MapL2

variable [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r₁ s₁ r₂ s₂ : ℕ}

def _root_.DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.mapL2
    (T : SmoothSections.SmoothCcTensor g r₁ s₁ →L[ℝ] SmoothSections.SmoothCcTensor g r₂ s₂) :
    TensorL2 r₁ s₁ g →L[ℝ] TensorL2 r₂ s₂ g :=
  T.completion

theorem _root_.DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.mapL2_apply_toL2
    (T : SmoothSections.SmoothCcTensor g r₁ s₁ →L[ℝ] SmoothSections.SmoothCcTensor g r₂ s₂)
    (S : SmoothSections.SmoothCcTensor g r₁ s₁) :
    SmoothSections.SmoothCcTensor.mapL2 T ((SmoothSections.SmoothCcTensor.toL2 (g := g) (r := r₁) (s := s₁)) S) =
      (SmoothSections.SmoothCcTensor.toL2 (g := g) (r := r₂) (s := s₂)) (T S) := by
  have hS := SmoothSections.SmoothCcTensor.toL2_apply (g := g) (r := r₁) (s := s₁) S
  have hTS := SmoothSections.SmoothCcTensor.toL2_apply (g := g) (r := r₂) (s := s₂) (T S)
  rw [hS, hTS]
  change T.completion (S : UniformSpace.Completion (SmoothSections.SmoothCcTensor g r₁ s₁)) =
    (T S : UniformSpace.Completion (SmoothSections.SmoothCcTensor g r₂ s₂))
  exact T.completion_apply_coe S

theorem _root_.DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.mapL2_unique
    (T : SmoothSections.SmoothCcTensor g r₁ s₁ →L[ℝ] SmoothSections.SmoothCcTensor g r₂ s₂)
    (U : TensorL2 r₁ s₁ g →L[ℝ] TensorL2 r₂ s₂ g)
    (h : U.comp (SmoothSections.SmoothCcTensor.toL2 (g := g) (r := r₁) (s := s₁)) =
      (SmoothSections.SmoothCcTensor.toL2 (g := g) (r := r₂) (s := s₂)).comp T) :
    SmoothSections.SmoothCcTensor.mapL2 T = U := by
  refine ContinuousLinearMap.ext fun x => ?_
  refine UniformSpace.Completion.induction_on (α := SmoothSections.SmoothCcTensor g r₁ s₁)
      (p := fun y => (SmoothSections.SmoothCcTensor.mapL2 T) y = U y) x ?_ ?_
  · exact isClosed_eq (SmoothSections.SmoothCcTensor.mapL2 T).continuous U.continuous
  · intro a
    have hcoe :
        (a : UniformSpace.Completion (SmoothSections.SmoothCcTensor g r₁ s₁)) =
          (SmoothSections.SmoothCcTensor.toL2 (g := g) (r := r₁) (s := s₁)) a :=
      (SmoothSections.SmoothCcTensor.toL2_apply (g := g) (r := r₁) (s := s₁) a).symm
    have hU : U ((SmoothSections.SmoothCcTensor.toL2 (g := g) (r := r₁) (s := s₁)) a) =
        (SmoothSections.SmoothCcTensor.toL2 (g := g) (r := r₂) (s := s₂)) (T a) := by
      have := congrArg
        (fun φ : SmoothSections.SmoothCcTensor g r₁ s₁ →L[ℝ] TensorL2 r₂ s₂ g => φ a) h
      simpa using this
    have hM : (SmoothSections.SmoothCcTensor.mapL2 T) ((SmoothSections.SmoothCcTensor.toL2 (g := g) (r := r₁) (s := s₁)) a) =
        (SmoothSections.SmoothCcTensor.toL2 (g := g) (r := r₂) (s := s₂)) (T a) :=
      SmoothSections.SmoothCcTensor.mapL2_apply_toL2 (g := g) (r₁ := r₁) (s₁ := s₁)
        (r₂ := r₂) (s₂ := s₂) T a
    rw [hcoe, hM, ← hU]

end MapL2

end SmoothCcTensor

end Hilbert

end DifferentialGeometry.Analysis.Integration.L2

end
