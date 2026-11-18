module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Geometry.Manifold.Instances.Real

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Manifold Topology

namespace DifferentialGeometry.Manifold

theorem fderiv_eq_of_eqOn_halfspace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (hL : L ≠ 0)
    {F G : E → ℝ} {U : Set E} {x : E}
    (hU : IsOpen U) (hxU : x ∈ U) (hx : 0 ≤ L x)
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x)
    (heq : EqOn F G (U ∩ {z : E | 0 ≤ L z})) :
    fderiv ℝ F x = fderiv ℝ G x := by
  have hconv : Convex ℝ {z : E | 0 ≤ L z} :=
    (convex_Ici (0 : ℝ)).linear_preimage L.toLinearMap
  have hinter : {z : E | 0 < L z} ⊆ interior {z : E | 0 ≤ L z} := by
    intro z hz
    exact interior_maximal (fun y hy => le_of_lt hy)
      (isOpen_lt continuous_const L.continuous) hz
  have hne : ({z : E | 0 < L z}).Nonempty := by
    obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
      by_contra h
      have hzero : ∀ v, L v = 0 := fun v => by
        by_contra hv
        exact h ⟨v, hv⟩
      exact hL (ContinuousLinearMap.ext hzero)
    refine ⟨(1 / L v) • v, ?_⟩
    change 0 < L ((1 / L v) • v)
    rw [map_smul, smul_eq_mul]
    field_simp [hv]
    norm_num
  have hu : UniqueDiffOn ℝ {z : E | 0 ≤ L z} :=
    uniqueDiffOn_convex hconv (hne.mono hinter)
  have hs : UniqueDiffWithinAt ℝ (U ∩ {z : E | 0 ≤ L z}) x := by
    simpa only [inter_comm] using (hu x hx).inter (hU.mem_nhds hxU)
  rw [← fderivWithin_eq_fderiv hs hF, ← fderivWithin_eq_fderiv hs hG]
  exact fderivWithin_congr' heq ⟨hxU, hx⟩

theorem not_boundaryless_euclideanHalfSpace (n : ℕ) [NeZero n] : ¬ (𝓡∂ n).Boundaryless := by
  intro h
  have hmem : EuclideanSpace.single (0 : Fin n) (-1 : ℝ) ∈ Set.range (𝓡∂ n) := by
    rw [ModelWithCorners.range_eq_univ]
    exact Set.mem_univ _
  rw [range_modelWithCornersEuclideanHalfSpace, Set.mem_ofPred_eq] at hmem
  rw [PiLp.single_apply] at hmem
  norm_num at hmem

end DifferentialGeometry.Manifold
