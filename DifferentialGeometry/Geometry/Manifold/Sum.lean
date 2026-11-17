module

public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.MFDeriv.Basic

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H M']

theorem mdifferentiableAt_sumInl (z : M) :
    MDifferentiableAt I I (Sum.inl : M → M ⊕ M') z :=
  (ContMDiff.inl (I := I) (M := M) (M' := M')).mdifferentiableAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)

theorem mdifferentiableAt_sumInr (z : M') :
    MDifferentiableAt I I (Sum.inr : M' → M ⊕ M') z :=
  (ContMDiff.inr (I := I) (M := M) (M' := M')).mdifferentiableAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)

end DifferentialGeometry.Geometry.Manifold
