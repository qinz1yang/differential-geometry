module

public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem separableSpace_of_countable_hilbertBasis
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ E) :
    TopologicalSpace.SeparableSpace E := by
  classical
  let s : Set E := Submodule.span ℝ (Set.range b)
  have hrange : TopologicalSpace.IsSeparable (Set.range b) :=
    (Set.countable_range b).isSeparable
  have hspan : TopologicalSpace.IsSeparable s := hrange.span
  have hclosure : closure s = Set.univ := by
    change closure (Submodule.span ℝ (Set.range b) : Set E) = Set.univ
    change closure (Submodule.span ℝ (Set.range b) : Set E) =
      (↑(⊤ : Submodule ℝ E) : Set E)
    simpa only [Submodule.topologicalClosure_coe] using congrArg SetLike.coe b.dense_span
  exact TopologicalSpace.isSeparable_univ_iff.mp (by
    rw [← hclosure]
    exact hspan.closure)

end DifferentialGeometry.Analysis.InnerProductSpace

end
