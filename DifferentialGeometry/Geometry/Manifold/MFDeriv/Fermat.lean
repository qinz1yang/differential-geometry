module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.Basic

@[expose] public section

noncomputable section

open Filter Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Manifold

theorem mfderiv_eq_zero_of_isLocalMax {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {f : M → ℝ} {x : M}
    (hx : I.IsInteriorPoint x) (hf : IsLocalMax f x) :
    mfderiv I 𝓘(ℝ, ℝ) f x = 0 := by
  by_cases hd : MDifferentiableAt I 𝓘(ℝ, ℝ) f x
  · rw [hd.mfderiv]
    have h0 : fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ, ℝ) x f) (range I)
        ((extChartAt I x) x) = 0 := by
      rw [fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hx)]
      apply IsLocalMax.fderiv_eq_zero
      have hw : writtenInExtChartAt I 𝓘(ℝ, ℝ) x f =
          f ∘ (extChartAt I x).symm := by
        ext y
        simp [writtenInExtChartAt]
      rw [hw]
      apply IsLocalMax.comp_continuous
      · rw [extChartAt_to_inv]
        exact hf
      · exact continuousAt_extChartAt_symm x
    rw [h0]
    ext v
    simp
  · exact mfderiv_zero_of_not_mdifferentiableAt hd

theorem exists_gt_of_mfderiv_ne_zero {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {f : M → ℝ} {x : M}
    (hx : I.IsInteriorPoint x) (hf : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) {U : Set M}
    (hU : U ∈ 𝓝 x) : ∃ y ∈ U, f x < f y := by
  by_contra h
  simp only [not_exists, not_and, not_lt] at h
  exact hf (mfderiv_eq_zero_of_isLocalMax hx (Filter.mem_of_superset hU h))

end DifferentialGeometry.Geometry.Manifold
