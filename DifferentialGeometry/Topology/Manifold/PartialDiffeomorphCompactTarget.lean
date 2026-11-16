module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N M : Type*} [TopologicalSpace N] [ChartedSpace H N] [TopologicalSpace M] [ChartedSpace H' M]
  {n : WithTop ℕ∞}

theorem partialDiffeomorph_target_eq_univ_of_compactSpace [CompactSpace N] [Nonempty N]
    [ConnectedSpace M] [T2Space M] (j : PartialDiffeomorph I J N M n) (hsrc : j.source = univ) :
    j.target = univ := by
  have himage : j.target = j.toPartialEquiv '' univ := by
    rw [← hsrc]
    exact j.toPartialEquiv.image_source_eq_target.symm
  have hcont : Continuous (j : N → M) := by
    have h := j.contMDiffOn_toFun.continuousOn
    rw [hsrc] at h
    exact continuousOn_univ.mp h
  have hclosed : IsClosed j.target := by
    rw [himage]
    exact (isCompact_univ.image hcont).isClosed
  have hne : j.target.Nonempty := by
    rw [himage]
    exact univ_nonempty.image _
  exact (IsClopen.eq_univ ⟨hclosed, j.open_target⟩ hne)

theorem exists_diffeomorph_of_compactSpace [CompactSpace N] [Nonempty N] [ConnectedSpace M]
    [T2Space M] (j : PartialDiffeomorph I J N M n) (hsrc : j.source = univ) :
    ∃ d : Diffeomorph I J N M n, ∀ x, d x = j x := by
  have htgt := partialDiffeomorph_target_eq_univ_of_compactSpace j hsrc
  have hto : ContMDiff I J n (j : N → M) := by
    have h := j.contMDiffOn_toFun
    rw [hsrc] at h
    exact contMDiffOn_univ.mp h
  have hinv : ContMDiff J I n j.toPartialEquiv.symm := by
    have h := j.contMDiffOn_invFun
    rw [htgt] at h
    exact contMDiffOn_univ.mp h
  refine ⟨{ toFun := j
            invFun := j.toPartialEquiv.symm
            left_inv := fun x => j.toPartialEquiv.left_inv (by rw [hsrc]; exact mem_univ x)
            right_inv := fun y => j.toPartialEquiv.right_inv (by rw [htgt]; exact mem_univ y)
            contMDiff_toFun := hto
            contMDiff_invFun := hinv }, fun _ => rfl⟩

end DifferentialGeometry.Topology.Manifold
