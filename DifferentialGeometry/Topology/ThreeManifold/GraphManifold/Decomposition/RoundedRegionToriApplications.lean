module

public import DifferentialGeometry.Topology.Manifold.DiskSmaleApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DiskBundleTorus
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RoundedRegionPortShrinkApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RoundedRegionTori
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereRecSides

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance diskChartsDiskBundleTorusApplications : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmoothDiskBundleTorusApplications : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

theorem nonempty_solidTorus_diffeomorph_of_liftFlow_of_rim_identity {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    (p : M → Circle) (hp : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ p)
    (Φ : ℝ → (M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M))
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun x : ℝ × M => Φ x.1 x.2))
    (hΦadd : ∀ s t q, Φ (s + t) q = Φ s (Φ t q))
    (hΦp : ∀ t q, p (Φ t q) = Circle.exp t * p q)
    (fibre : ClosedCell 2 → M) (hfibre : IsSmoothEmbedding (𝓡∂ 2) (𝓡∂ 3) ∞ fibre)
    (hrange : range fibre = p ⁻¹' {1})
    (μ : ClosedCell 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ ClosedCell 2)
    (hμ : ∀ x, Φ (2 * Real.pi) (fibre (μ x)) = fibre x)
    (N : Set (ClosedCell 2)) (hN : IsOpen N) (hrim : diskRim ⊆ N) (hμN : ∀ x ∈ N, μ x = x) :
    Nonempty (solidTorusCarrier.{u}.Carrier ≃ₘ⟮solidTorusCarrier.{u}.model, 𝓡∂ 3⟯ M) := by
  obtain ⟨K, hK, hKi, -, ε, hε, hlo, hhi⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diskIsotopy_from_refl_fixing_rim μ N hN hrim hμN
  have htrans : ∀ (t : ℝ) (x : ClosedCell 2),
      1 - ε < t → Φ (2 * Real.pi) (fibre (K t x)) = fibre x :=
    fun t x ht => by rw [hhi t x ht]; exact hμ x
  exact nonempty_solidTorus_diffeomorph_of_liftFlow p hp Φ hΦ hΦadd hΦp fibre hfibre hrange K hK
    hKi hε hlo htrans

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

end

end

section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} (D : DecompositionCertificate W E)

theorem sphereSeam_sides (c : Fin D.sphereSeamCount) :
    D.sphereSide c true ≠ D.sphereSide c false ∧
      ∀ (b : Bool) (q : (D.vertex (D.sphereSide c b)).piece.Piece) (p : ClosureSphere.{u} × ℝ),
        p ∈ (D.sphereSeam c).collar.source →
          (D.vertex (D.sphereSide c b)).piece.map q = (D.sphereSeam c).collar p →
            0 ≤ (if b then (-1 : ℝ) else 1) * p.2 :=
  ⟨D.sphereSide_ne c, fun b _ _ hp h => by
    have hcut : GraphManifold.sideSign (sideCopy b) = if b then -1 else 1 := by
      rw [sideCopy, apply_ite GraphManifold.sideSign]
      rfl
    rw [← hcut]
    exact D.sideVertex_side c b hp h⟩

theorem exists_liftedData (c : Fin D.sphereSeamCount)
    (X : SphereCutCapped W (D.sphereSeam c) E) :
    ∃ (V : Fin D.vertexCount → PieceEmbedding X.Q) (H : Fin D.handleCount → EdgeHandle X.Q)
      (C : Fin D.edgeCircleCount → EdgeCirclePiece X.Q) (T : Fin D.torusSeamCount → TorusSeam X.Q)
      (R : Fin D.handleCount → Bool →
        PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) X.Q.model (Circle × (ℝ × ℝ)) X.Q.Carrier ∞),
      (∀ k, ∃ e : (V k).Piece ≃ (D.vertex k).piece.Piece,
        ∀ q, X.fold (X.coreInverse ((V k).map q)) = (D.vertex k).piece.map (e q)) ∧
      (∀ k, k ≠ D.sphereSide c true → k ≠ D.sphereSide c false →
        range (V k).map = X.transport '' (D.vertex k).image) ∧
      (∀ h p, (H h).map p = X.transport ((D.handle h).map p)) ∧
      (∀ e, range (C e).piece.map = X.transport '' range (D.edgeCircle e).piece.map) ∧
      (∀ d p, (T d).collar p = X.transport ((D.torusSeam d).collar p)) ∧
      ∀ h b, (R h b).source = (D.rimChart h b).source ∧
        ∀ p, R h b p = X.transport (D.rimChart h b p) :=
  ⟨D.liftVertex c X, D.liftHandle c X, D.liftEdgeCircle c X, D.liftTorusSeam c X,
    D.liftRimChart c X,
    fun k => ⟨Equiv.refl _, D.fold_coreInverse_liftVertex c X k⟩,
    fun _ h1 h2 => D.range_liftVertex_of_ne c X h1 h2,
    fun _ p => X.liftEdgeHandle_map _ _ p,
    fun e => X.range_liftPieceAway _
      (D.subset_compl_zeroSphere_of_disjoint (D.edgeCircle_image_disjoint_sphereCollar c e)),
    fun _ p => X.liftTorusSeam_collar_apply _ _ p,
    fun h b => ⟨D.liftRimChart_source c X h b, D.liftRimChart_apply c X h b⟩⟩

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

end

end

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
      ∀ k, ∃ X : CompactCarrier.{u}, Nonempty (Geometrization.GraphPresentation.RawGraphPresentation X) ∧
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

variable {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}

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
