module

public import DifferentialGeometry.Geometry.Manifold.MFDeriv.Fermat
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

theorem exists_pos_and_neg_of_isRegularZero_of_isInteriorPoint {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {u : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ u x)
    (hx : I.IsInteriorPoint x) (hzero : u x = 0)
    (hreg : mfderiv I 𝓘(ℝ, ℝ) u x ≠ 0) {N : Set M} (hN : N ∈ 𝓝 x) :
    (∃ y ∈ N, 0 < u y) ∧ ∃ z ∈ N, u z < 0 := by
  have _ := hu
  constructor
  · obtain ⟨y, hyN, hy⟩ :=
      DifferentialGeometry.Geometry.Manifold.exists_gt_of_mfderiv_ne_zero hx hreg hN
    exact ⟨y, hyN, by linarith⟩
  · have hneg : mfderiv I 𝓘(ℝ, ℝ) (-u) x ≠ 0 := by
      rw [mfderiv_neg]
      exact neg_ne_zero.mpr hreg
    obtain ⟨z, hzN, hz⟩ :=
      DifferentialGeometry.Geometry.Manifold.exists_gt_of_mfderiv_ne_zero hx hneg hN
    simp only [Pi.neg_apply] at hz
    exact ⟨z, hzN, by linarith⟩

end DifferentialGeometry.Topology.Manifold
