module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.MobiusOnePiece

public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_mobiusWholeCircleFibration_marked :
    ∃ F : Geometrization.GraphPresentation.CircleFibration mobiusBundleCarrier.{u} ⊤,
      ∃ hbase : F.base = mobiusSurface.{u},
        ∀ p : (Circle × unitInterval) × Circle,
          hbase ▸ F.projection ⟨mobiusRegularTotalCover.{u} p,
            Set.mem_univ (mobiusRegularTotalCover.{u} p)⟩ = mobiusRegularBaseParam.{u} p.1 :=
  exists_circleFibration_of_mobiusCover mobiusBundleCarrier.{u} mobiusRegularTotalCover
    isLocalDiffeomorph_mobiusRegularTotalCover mobiusRegularTotalCover_surjective
    mobiusRegularTotalCover_eq_iff

theorem exists_mobiusSinglePieceRaw_marked :
    let : ConnectedSpace mobiusBundleCarrier.{u}.Carrier :=
      mobiusRegularTotalCover_surjective.connectedSpace
        contMDiff_mobiusRegularTotalCover.continuous
    ∃ F : Geometrization.GraphPresentation.CircleFibration mobiusBundleCarrier.{u} ⊤,
      ∃ hbase : F.base = mobiusSurface.{u},
        (∀ p : (Circle × unitInterval) × Circle,
          hbase ▸ F.projection ⟨mobiusRegularTotalCover.{u} p,
            Set.mem_univ (mobiusRegularTotalCover.{u} p)⟩ = mobiusRegularBaseParam.{u} p.1) ∧
        ∃ G : Geometrization.GraphPresentation.RawGraphPresentation mobiusBundleCarrier.{u},
          G = singlePieceRawPresentation mobiusBundleCarrier.{u} F
            mobiusPresentation.external mobiusPresentation.external_exhausted ∧
          G.components.count = 1 ∧ G.pairing.count = 0 ∧ G.externalCount = 1 := by
  let : ConnectedSpace mobiusBundleCarrier.{u}.Carrier :=
    mobiusRegularTotalCover_surjective.connectedSpace
      contMDiff_mobiusRegularTotalCover.continuous
  dsimp only
  obtain ⟨F, hbase, hprojection⟩ := exists_mobiusWholeCircleFibration_marked.{u}
  let G := singlePieceRawPresentation mobiusBundleCarrier.{u} F
    mobiusPresentation.external mobiusPresentation.external_exhausted
  exact ⟨F, hbase, hprojection, G, rfl,
    singlePieceRawPresentation_components_count mobiusBundleCarrier.{u} F
      mobiusPresentation.external mobiusPresentation.external_exhausted,
    singlePieceRawPresentation_pairing_count mobiusBundleCarrier.{u} F
      mobiusPresentation.external mobiusPresentation.external_exhausted,
    singlePieceRawPresentation_external_count mobiusBundleCarrier.{u} F
      mobiusPresentation.external mobiusPresentation.external_exhausted⟩



end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
