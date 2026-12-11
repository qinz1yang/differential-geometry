module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import DifferentialGeometry.Geometry.TensorField.Defs

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology
open Bundle CovariantDerivative
open DifferentialGeometry.Geometry.TensorField

namespace DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge


variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

noncomputable def tensor0Iso (x : M) :
    Tensor0SSpace 0 I x ≃L[ℝ] ℝ :=
  (tensor0SSpaceContinuousLinearEquiv (I := I) 0 x).trans
    (continuousMultilinearCurryFin0 ℝ E ℝ).toContinuousLinearEquiv

omit [SigmaCompactSpace M] [T2Space M] in
noncomputable def scalarFn (T : Π x : M, Tensor0SSpace 0 I x) : M → ℝ :=
  fun x => tensor0Iso I M x (T x)

noncomputable def curriedSection {s : ℕ} (T : Π x : M, Tensor0SSpace (s+1) I x) :
    Π x : M, TangentSpace I x →L[ℝ] Tensor0SSpace s I x :=
  fun x => tensor0SCurry (I := I) (M := M) s x (T x)



end DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge
end
