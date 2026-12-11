module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import DifferentialGeometry.Geometry.TensorField.Defs

@[expose] public section

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry.Geometry.TensorField.Reindexing.CovariantSlot


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def covGradModelEquiv (r s : ℕ) :
    (E →L[ℝ] TensorRSModel r s ℝ E) ≃L[ℝ] TensorRSModel r (s + 1) ℝ E :=
  (ContinuousLinearMap.flipₗᵢ ℝ E (Tensor0SModel r ℝ E)
      (Tensor0SModel s ℝ E)).toContinuousLinearEquiv.trans
    ((ContinuousLinearEquiv.refl ℝ (Tensor0SModel r ℝ E)).arrowCongr
      (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (s + 1) => E) ℝ).symm.toContinuousLinearEquiv)

def covGradBundleEquiv (r s : ℕ) (x : M) :
    (TangentSpace I x →L[ℝ] TensorRSSpace r s I x) ≃L[ℝ]
      TensorRSSpace r (s + 1) I x :=
  ((ContinuousLinearEquiv.refl ℝ (TangentSpace I x)).arrowCongr
      (tensorRSSpaceContinuousLinearEquiv (I := I) r s x)).trans
    ((covGradModelEquiv (E := E) r s).trans
      (tensorRSSpaceContinuousLinearEquiv (I := I) r (s + 1) x).symm)



end DifferentialGeometry.Geometry.TensorField.Reindexing.CovariantSlot

end
