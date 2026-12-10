module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CutRaw

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_rawGraphPresentation_of_torusProduct_pieces {W : CompactCarrier.{u}} {n : ℕ}
    {E : Geometrization.GraphPresentation.BoundaryTori W n} (D : RegularCutData W E)
    (he : ∀ j, Nonempty (annulusCircleCarrier.{u}.Carrier ≃ₘ⟮annulusCircleCarrier.{u}.model, 𝓡∂ 3⟯
      (D.piece j).Piece)) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) :=
  exists_rawGraphPresentation_of_regularCutData D fun j =>
    ⟨annulusCircleCarrier.{u}, ⟨annulusRawPresentation.{u}⟩, he j⟩

theorem exists_rawGraphPresentation_of_basicModel_pieces {W : CompactCarrier.{u}} {n : ℕ}
    {E : Geometrization.GraphPresentation.BoundaryTori W n} (D : RegularCutData W E)
    (he : ∀ j,
      Nonempty (solidTorusCarrier.{u}.Carrier ≃ₘ⟮solidTorusCarrier.{u}.model, 𝓡∂ 3⟯
        (D.piece j).Piece) ∨
      Nonempty (mobiusBundleCarrier.{u}.Carrier ≃ₘ⟮mobiusBundleCarrier.{u}.model, 𝓡∂ 3⟯
        (D.piece j).Piece) ∨
      Nonempty (annulusCircleCarrier.{u}.Carrier ≃ₘ⟮annulusCircleCarrier.{u}.model, 𝓡∂ 3⟯
        (D.piece j).Piece)) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) := by
  refine exists_rawGraphPresentation_of_regularCutData D fun j => ?_
  rcases he j with h | h | h
  · exact ⟨solidTorusCarrier.{u}, ⟨solidTorusRawPresentation.{u}⟩, h⟩
  · exact ⟨mobiusBundleCarrier.{u}, ⟨twistedIBundleRawPresentation.{u}⟩, h⟩
  · exact ⟨annulusCircleCarrier.{u}, ⟨annulusRawPresentation.{u}⟩, h⟩

theorem exists_rawGraphPresentation_of_selfSeam_torusProduct {W : CompactCarrier.{u}}
    (D : RegularCutData W (Geometrization.GraphPresentation.BoundaryTori.empty W)) (h1 : D.count = 1) (hs : D.seamCount = 1)
    (hself : ∀ c, D.side c true = D.side c false)
    (he : ∀ j, Nonempty (annulusCircleCarrier.{u}.Carrier ≃ₘ⟮annulusCircleCarrier.{u}.model, 𝓡∂ 3⟯
      (D.piece j).Piece)) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∧ ∃ T : TorusPresentation W,
      T.components.count = 1 ∧ T.pairing.count = 1 ∧ T.externalCount = 0 ∧
      (∀ c, T.leftPiece c = T.rightPiece c) ∧
      ∀ i, Nonempty ((T.Component i).Carrier ≃ₘ⟮(T.Component i).model,
        annulusCircleCarrier.{u}.model⟯ annulusCircleCarrier.{u}.Carrier) :=
  ⟨exists_rawGraphPresentation_of_torusProduct_pieces D he,
    D.toTorusPresentation, h1, hs, rfl, hself,
    fun i => ⟨((he i).some.trans (D.pieceDiffeomorph i)).symm⟩⟩

def annulusSelfPiece : PieceFold annulusCircleCarrier.{u} where
  Piece := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.productSet.{u} 2
  charts := (inferInstance : ChartedSpace (EuclideanHalfSpace 3) (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.productSet.{u} 2))
  manifold := (inferInstance : IsManifold (𝓡∂ 3) ∞ (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.productSet.{u} 2))
  compact := annulusCircleCarrier.{u}.compact
  connected := annulusCircleCarrierConnected
  map := id
  smooth := by
    change ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (id : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.productSet.{u} 2 → DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.productSet.{u} 2)
    exact contMDiff_id
  mfderiv_bijective q := by
    change Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (id : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.productSet.{u} 2 → DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.productSet.{u} 2) q)
    rw [mfderiv_id]
    exact bijective_id

def annulusRegularCutData :
    RegularCutData annulusCircleCarrier.{u} annulusRawPresentation.{u}.external where
  count := 1
  count_pos := Nat.one_pos
  piece _ := annulusSelfPiece.{u}
  covers := (iUnion_const _).trans range_id
  seamCount := 0
  seam c := c.elim0
  seam_disjoint c := c.elim0
  side c := c.elim0
  lift c := c.elim0
  lift_source c := c.elim0
  lift_eq c := c.elim0
  externalOwner _ := 0
  externalLift i := annulusRawPresentation.{u}.external.collar i
  externalLift_source i := annulusRawPresentation.{u}.external.source_eq i
  externalLift_eq _ _ _ := rfl
  boundary_exhausted j := by
    ext q
    constructor
    · intro hq
      have hq' : (q : annulusCircleCarrier.{u}.Carrier) ∈
          annulusRawPresentation.{u}.external.image := by
        rw [← annulusRawPresentation.{u}.external_exhausted]
        exact hq
      obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hq'
      obtain rfl : (0 : Fin 1) = j := Subsingleton.elim _ _
      exact Or.inr ⟨i, t, rfl, rfl⟩
    · rintro (⟨c, -⟩ | ⟨i, t, rfl, rfl⟩)
      · exact c.elim0
      · change annulusRawPresentation.{u}.external.torusMap i t ∈
          annulusCircleCarrier.{u}.model.boundary annulusCircleCarrier.{u}.Carrier
        rw [annulusRawPresentation.{u}.external_exhausted]
        exact mem_iUnion.mpr ⟨i, t, rfl⟩
  overlap j j' q q' h := by
    obtain rfl : j = j' := Subsingleton.elim _ _
    exact Or.inl (congrArg (Sigma.mk j) (show q = q' from h))
  external_exhausted := annulusRawPresentation.{u}.external_exhausted
  external_seam_disjoint _ c := c.elim0

theorem annulusRegularCutData_toTorusPresentation_and_rawGraphPresentation :
    annulusRegularCutData.{u}.toTorusPresentation.components.count = 1 ∧
      annulusRegularCutData.{u}.toTorusPresentation.pairing.count = 0 ∧
      annulusRegularCutData.{u}.toTorusPresentation.externalCount = 2 ∧
      (∀ i p, p ∈ halfCollarSource →
        annulusRegularCutData.{u}.toTorusPresentation.external.collar i p =
          annulusRawPresentation.{u}.external.collar i p) ∧
      Nonempty (Geometrization.GraphPresentation.RawGraphPresentation annulusCircleCarrier.{u}) :=
  ⟨rfl, rfl, rfl, fun i _ hp => annulusRegularCutData.toTorusPresentation_external_collar i hp,
    exists_rawGraphPresentation_of_torusProduct_pieces annulusRegularCutData.{u} fun _ =>
      ⟨Diffeomorph.refl annulusCircleCarrier.{u}.model annulusCircleCarrier.{u}.Carrier ∞⟩⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
