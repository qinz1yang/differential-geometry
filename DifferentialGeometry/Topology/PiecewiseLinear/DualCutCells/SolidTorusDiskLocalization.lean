/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem disk_subset_ball_boundary_of_boundary_subset
    {T : Set E3} {ι : Type*} [Finite ι] (B : ι → Set E3) (i₀ : ι)
    (hB : ∀ i, IsPLBall 3 (B i))
    (hcover : (⋃ i, B i) = T)
    {D J : Set E3} (hD : IsPLBall 2 D) (hDT : D ⊆ frontier T)
    (hJD : J ⊆ D) (hJne : J.Nonempty) (hJB : J ⊆ B i₀)
    (hJdisj : ∀ i, i ≠ i₀ → Disjoint D (B i₀ ∩ B i)) :
    D ⊆ frontier (B i₀) := by
  have hB0closed : IsClosed (B i₀) := (hB i₀).isPolyhedron.isClosed
  have hTclosed : IsClosed T := by
    rw [← hcover]
    exact isClosed_iUnion_of_finite fun i => (hB i).isPolyhedron.isClosed
  let C : Set E3 := ⋃ i ∈ {i : ι | i ≠ i₀}, B i
  have hCclosed : IsClosed C := by
    exact (Set.toFinite {i : ι | i ≠ i₀}).isClosed_biUnion
      fun i _ => (hB i).isPolyhedron.isClosed
  have hcover' : D ⊆ B i₀ ∪ C := by
    intro x hxD
    have hxT : x ∈ T := hTclosed.frontier_subset (hDT hxD)
    have hxUnion : x ∈ ⋃ i, B i := by rwa [hcover]
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxUnion
    by_cases hi0 : i = i₀
    · exact Or.inl (hi0 ▸ hi)
    · exact Or.inr (mem_iUnion₂.mpr ⟨i, hi0, hi⟩)
  have hmeet : D ∩ (B i₀ ∩ C) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hxD, hxB0, hxC⟩
    obtain ⟨i, hi0, hxi⟩ := mem_iUnion₂.mp hxC
    exact Set.disjoint_left.mp (hJdisj i hi0) hxD ⟨hxB0, hxi⟩
  have hne0 : (D ∩ B i₀).Nonempty := by
    obtain ⟨x, hxJ⟩ := hJne
    exact ⟨x, hJD hxJ, hJB hxJ⟩
  have hDB0 : D ⊆ B i₀ := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hD.isConnected.isPreconnected
        (B i₀) C hB0closed hCclosed hcover' hmeet with h | h
    · exact h
    · obtain ⟨x, hxD, hxB0⟩ := hne0
      obtain ⟨i, hi0, hxi⟩ := mem_iUnion₂.mp (h hxD)
      exact (Set.disjoint_left.mp (hJdisj i hi0) hxD ⟨hxB0, hxi⟩).elim
  intro x hxD
  have hxT := hDT hxD
  have hxB0 := hDB0 hxD
  have hB0T : B i₀ ⊆ T := by
    rw [← hcover]
    exact subset_iUnion B i₀
  have hxnotInt : x ∉ interior (B i₀) := fun hx =>
    hxT.2 (interior_mono hB0T hx)
  rw [hB0closed.frontier_eq]
  exact ⟨hxB0, hxnotInt⟩

end DifferentialGeometry.Topology.PiecewiseLinear
