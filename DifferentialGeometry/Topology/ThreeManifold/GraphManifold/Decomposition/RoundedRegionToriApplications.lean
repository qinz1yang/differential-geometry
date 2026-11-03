module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RoundedRegionPortShrinkApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RoundedRegionTori

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace CircleRegion

variable {W : CompactCarrier.{u}} (R : CircleRegion W)

theorem exists_roundedRegion_rawPieces :
    ∃ (m : ℕ) (P : Fin m → PieceEmbedding W),
      (⋃ k, range (P k).map) = {x | x ∈ R.domain ∧ R.roundedFunction x ≤ 0} ∧
      Pairwise (fun k k' => Disjoint (range (P k).map) (range (P k').map)) ∧
      (∀ k q, (𝓡∂ 3).IsBoundaryPoint q ↔ R.roundedFunction ((P k).map q) = 0) ∧
      ∀ k, ∃ X : CompactCarrier.{u}, Nonempty (RawGraphPresentation X) ∧
        Nonempty (X.Carrier ≃ₘ⟮X.model, 𝓡∂ 3⟯ (P k).Piece) := by
  let e := Finite.equivFin (ConnectedComponents R.roundedBase)
  refine ⟨Nat.card (ConnectedComponents R.roundedBase), fun k => R.roundedRegionPiece (e.symm k),
    ?_, ?_, fun k q => roundedRegionPiece_isBoundaryPoint_iff,
    fun k => R.rawPiece_of_roundedRegionPiece (e.symm k)⟩
  · rw [← R.rounded_eq_sublevel, ← R.iUnion_range_roundedRegionPiece]
    exact e.symm.surjective.iUnion_comp fun j => range (R.roundedRegionPiece j).map
  · intro k k' hkk'
    exact R.pairwise_disjoint_range_roundedRegionPiece (e.symm.injective.ne hkk')

theorem exists_levelTorus_seams_owners (V : Set W.Carrier) (hV : IsOpen V)
    (hZV : R.roundedLevel ⊆ V) :
    ∃ (m : ℕ) (Q : Fin m → PieceEmbedding W),
      (⋃ k, range (Q k).map) = {x | x ∉ R.domain ∨ 0 ≤ R.roundedFunction x} ∧
      Pairwise (fun k k' => Disjoint (range (Q k).map) (range (Q k').map)) ∧
      ∃ (δ : ConnectedComponents R.BaseLevel → ℝ)
        (S : ConnectedComponents R.BaseLevel → TorusSeam W),
        (∀ c, 0 < δ c) ∧ (∀ c, (S c).collar.target ⊆ V ∩ R.domain) ∧
        (∀ c, range (fun t => (S c).collar (t, 0)) = R.levelTorus c) ∧
        Pairwise (fun c c' => Disjoint (S c).collar.target (S c').collar.target) ∧
        (∀ c, ∀ p ∈ signedCollarSource, R.roundedFunction ((S c).collar p) = δ c * p.2) ∧
        (∀ c, ∃ (k : Fin m) (L : PartialDiffeomorph halfCollarModel (𝓡∂ 3)
            (Torus × EuclideanHalfSpace 1) (Q k).Piece ∞),
          L.source = halfCollarSource ∧ L.target = (Q k).map ⁻¹' (S c).collar.target ∧
          ∀ t s (hs : 0 ≤ s), s < 1 → (Q k).map (L (t, halfSpacePoint s hs)) = (S c).collar (t, s)) ∧
        ∀ c, ∃ (j : ConnectedComponents R.roundedBase) (L : PartialDiffeomorph halfCollarModel
            (𝓡∂ 3) (Torus × EuclideanHalfSpace 1) (R.roundedRegionPiece j).Piece ∞),
          R.levelTorus c ⊆ range (R.roundedRegionPiece j).map ∧
          L.source = halfCollarSource ∧
          L.target = (R.roundedRegionPiece j).map ⁻¹' (S c).collar.target ∧
          ∀ t s (hs : 0 ≤ s), s < 1 →
            (R.roundedRegionPiece j).map (L (t, halfSpacePoint s hs)) = (S c).collar (t, -s) := by
  obtain ⟨m, Q, hQ, hQd, -⟩ := exists_pieces_of_interior_superlevel W R.domain R.domain_interior
    R.roundedFunction 0 R.contMDiffOn_roundedFunction R.roundedFunction_regular
    R.isCompact_roundedFunction_sublevel
  obtain ⟨δ, S, hδ, hS, hrange, hdisj, hval⟩ := R.exists_levelTorus_seams V hV hZV
  refine ⟨m, Q, hQ, hQd, δ, S, hδ, hS, hrange, hdisj, hval, fun c => ?_, fun c => ?_⟩
  · have hcov : ∀ x ∈ (R.domain : Set W.Carrier), 0 ≤ R.roundedFunction x →
        x ∈ ⋃ k, range (Q k).map := fun x _ hx => by
      rw [hQ]
      exact Or.inr hx
    have hsub : ∀ k, ∀ x ∈ range (Q k).map, x ∈ (R.domain : Set W.Carrier) →
        0 ≤ R.roundedFunction x := fun k x hx hxd => by
      have h : x ∈ ⋃ k, range (Q k).map := mem_iUnion.mpr ⟨k, hx⟩
      rw [hQ] at h
      exact h.resolve_left (not_not.mpr hxd)
    have hdisjU : Pairwise fun k k' => Disjoint (range (Q k).map ∩ R.domain)
        (range (Q k').map ∩ R.domain) := fun k k' hkk' =>
      (hQd hkk').mono inter_subset_left inter_subset_left
    obtain ⟨k, L, hsrc, htgt, -, heq⟩ := exists_positive_halfCollar_lift Q hcov hsub hdisjU (S c)
      (hδ c) (fun x hx => (hS c hx).2) (fun p hp => (hval c p hp).trans (zero_add _).symm)
    exact ⟨k, L, hsrc, htgt, heq⟩
  · obtain ⟨j, hj⟩ := R.exists_levelTorus_subset_range_roundedRegionPiece c
    have hz : (S c).collar ((1, 1), 0) ∈ R.levelTorus c := by
      rw [← hrange c]
      exact mem_range_self _
    obtain ⟨L, hsrc, htgt, -, heq⟩ := R.exists_negative_halfCollar (S c) (hδ c)
      (fun x hx => (hS c hx).2) (hval c) j (1, 1) (hj hz)
    exact ⟨j, L, hj, hsrc, htgt, heq⟩

end CircleRegion

namespace DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem exists_roundedBoundary_seams_shrinkPorts (D : DecompositionCertificate W E) :
    ∃ (δ₀ : ℝ) (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ ≤ 1)
      (δ : ConnectedComponents D.circ.BaseLevel → ℝ)
      (S : ConnectedComponents D.circ.BaseLevel → TorusSeam W),
      (∀ c, 0 < δ c) ∧ (∀ c, (S c).collar.target ⊆ D.circ.domain) ∧
      (∀ c i, Disjoint (S c).collar.target ((E.shrink hδ₀ hδ₁).collar i).target) ∧
      (∀ c, range (fun t => (S c).collar (t, 0)) = D.circ.levelTorus c) ∧
      Pairwise (fun c c' => Disjoint (S c).collar.target (S c').collar.target) ∧
      ∀ c, ∀ p ∈ signedCollarSource, D.circ.roundedFunction ((S c).collar p) = δ c * p.2 := by
  obtain ⟨δ₀, hδ₀, hδ₁, V, hV, hZV, hVE, -⟩ := D.exists_shrinkPorts_protectedNhds
  obtain ⟨δ, S, hδ, hS, hrange, hdisj, hval⟩ := D.circ.exists_levelTorus_seams V hV hZV
  exact ⟨δ₀, hδ₀, hδ₁, δ, S, hδ, fun c x hx => (hS c hx).2,
    fun c i => (hVE i).mono_left fun x hx => (hS c hx).1, hrange, hdisj, hval⟩

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
