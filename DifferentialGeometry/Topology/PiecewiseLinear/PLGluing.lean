/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.Defs
public import DifferentialGeometry.Topology.PiecewiseLinear.BallFrontier

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem preimage_boundary_subset_frontier_of_two_piece_glue
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {H : SingularTwoCell M} {BdM : Set M}
    {P Q R T : Set (EuclideanSpace ℝ (Fin 2))}
    {a b : EuclideanSpace ℝ (Fin 2)}
    {F₁ F₂ : EuclideanSpace ℝ (Fin 2) → M}
    (hHdomain : H.domain = P ∪ Q)
    (hleft : ∀ x ∈ P, F₁ x ∈ BdM → x ∈ frontier P)
    (hright : ∀ x ∈ Q, F₂ x ∈ BdM → x ∈ frontier Q)
    (hseam : ∀ x ∈ P ∩ Q, F₁ x ∈ BdM → x = a ∨ x = b)
    (hcutP : Schoenflies.IsCutPair (frontier P) a b (P ∩ Q) R)
    (hcutQ : Schoenflies.IsCutPair (frontier Q) a b (P ∩ Q) T)
    (hfront : frontier H.domain = R ∪ T)
    (hH₁ : EqOn H F₁ P) (hH₂ : EqOn H F₂ Q) :
    H.domain ∩ H ⁻¹' BdM ⊆ frontier H.domain := by
  rintro x ⟨hx, hxb⟩
  rw [hHdomain] at hx
  by_cases hxP : x ∈ P
  · have hFxb : F₁ x ∈ BdM := by
      rw [← hH₁ hxP]
      exact hxb
    by_cases hxQ : x ∈ Q
    · rcases hseam x ⟨hxP, hxQ⟩ hFxb with rfl | rfl
      · rw [hfront]
        exact Or.inl hcutP.snd.left_mem
      · rw [hfront]
        exact Or.inl hcutP.snd.right_mem
    · have hxfront : x ∈ frontier P := hleft x hxP hFxb
      rw [← hcutP.union_eq] at hxfront
      rw [hfront]
      exact Or.inl (hxfront.resolve_left fun hxPQ => hxQ hxPQ.2)
  · have hxQ : x ∈ Q := hx.resolve_left hxP
    have hFxb : F₂ x ∈ BdM := by
      rw [← hH₂ hxQ]
      exact hxb
    have hxfront : x ∈ frontier Q := hright x hxQ hFxb
    rw [← hcutQ.union_eq] at hxfront
    rw [hfront]
    exact Or.inr (hxfront.resolve_left fun hxPQ => hxP hxPQ.1)

theorem frontier_subset_preimage_boundary_of_two_piece_glue
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {H : SingularTwoCell M} {BdM : Set M}
    {P Q R T : Set (EuclideanSpace ℝ (Fin 2))}
    {a b : EuclideanSpace ℝ (Fin 2)}
    {F₁ F₂ : EuclideanSpace ℝ (Fin 2) → M}
    (hP : IsPLBall 2 P) (hQ : IsPLBall 2 Q)
    (hHdomain : H.domain = P ∪ Q)
    (hRboundary : ∀ x ∈ R, F₁ x ∈ BdM)
    (hTboundary : ∀ x ∈ T, F₂ x ∈ BdM)
    (hcutP : Schoenflies.IsCutPair (frontier P) a b (P ∩ Q) R)
    (hcutQ : Schoenflies.IsCutPair (frontier Q) a b (P ∩ Q) T)
    (hfront : frontier H.domain = R ∪ T)
    (hH₁ : EqOn H F₁ P) (hH₂ : EqOn H F₂ Q) :
    frontier H.domain ⊆ H.domain ∩ H ⁻¹' BdM := by
  intro x hx
  rw [hfront] at hx
  refine ⟨?_, ?_⟩
  · rw [hHdomain]
    rcases hx with hxR | hxT
    · exact Or.inl (hP.isPolyhedron.isClosed.frontier_subset
        (hcutP.snd_subset hxR))
    · exact Or.inr (hQ.isPolyhedron.isClosed.frontier_subset
        (hcutQ.snd_subset hxT))
  · rcases hx with hxR | hxT
    · have hxP : x ∈ P := hP.isPolyhedron.isClosed.frontier_subset
        (hcutP.snd_subset hxR)
      change H x ∈ BdM
      rw [hH₁ hxP]
      exact hRboundary x hxR
    · have hxQ : x ∈ Q := hQ.isPolyhedron.isClosed.frontier_subset
        (hcutQ.snd_subset hxT)
      change H x ∈ BdM
      rw [hH₂ hxQ]
      exact hTboundary x hxT

theorem preimage_boundary_eq_frontier_of_two_piece_glue
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {H : SingularTwoCell M} {BdM : Set M}
    {P Q R T : Set (EuclideanSpace ℝ (Fin 2))}
    {a b : EuclideanSpace ℝ (Fin 2)}
    {F₁ F₂ : EuclideanSpace ℝ (Fin 2) → M}
    (hP : IsPLBall 2 P) (hQ : IsPLBall 2 Q)
    (hHdomain : H.domain = P ∪ Q)
    (hleft : ∀ x ∈ P, F₁ x ∈ BdM → x ∈ frontier P)
    (hright : ∀ x ∈ Q, F₂ x ∈ BdM → x ∈ frontier Q)
    (hseam : ∀ x ∈ P ∩ Q, F₁ x ∈ BdM → x = a ∨ x = b)
    (hRboundary : ∀ x ∈ R, F₁ x ∈ BdM)
    (hTboundary : ∀ x ∈ T, F₂ x ∈ BdM)
    (hcutP : Schoenflies.IsCutPair (frontier P) a b (P ∩ Q) R)
    (hcutQ : Schoenflies.IsCutPair (frontier Q) a b (P ∩ Q) T)
    (hfront : frontier H.domain = R ∪ T)
    (hH₁ : EqOn H F₁ P) (hH₂ : EqOn H F₂ Q) :
    H.domain ∩ H ⁻¹' BdM = frontier H.domain :=
  Subset.antisymm
    (preimage_boundary_subset_frontier_of_two_piece_glue hHdomain hleft hright hseam hcutP hcutQ
      hfront hH₁ hH₂)
    (frontier_subset_preimage_boundary_of_two_piece_glue hP hQ hHdomain hRboundary hTboundary
      hcutP hcutQ hfront hH₁ hH₂)

end DifferentialGeometry.Topology.PiecewiseLinear
