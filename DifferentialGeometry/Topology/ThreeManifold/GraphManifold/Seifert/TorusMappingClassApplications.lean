module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FillingEquivalence
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveAbsorbProof
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveMergeProof
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.UnionGeometryDispatch

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology

universe u v

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

theorem torusDiffeomorph_isotopic_iff_torusMatrix_eq
    {φ ψ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus} :
    IsotopicDiffeomorph φ ψ ↔ DehnFilling.torusMatrix φ = DehnFilling.torusMatrix ψ :=
  isotopic_iff_torusMatrix_eq_of_torusMappingClassLinear torusMappingClassLinear_holds

theorem moveMerge : MoveMerge.{u} :=
  moveMerge' torusMappingClassLinear_holds

theorem progress_of_split_of_terminal (hS : MoveSplit.{u}) (hT : MoveTerminal.{u}) :
    Progress.{u} :=
  progress_of_moves moveMerge hS moveAbsorb hT

theorem seifertRefinement_of_elementarizeClosed_of_split_of_terminal
    (hE : ElementarizeClosed.{u}) (hS : MoveSplit.{u}) (hT : MoveTerminal.{u}) :
    SeifertRefinement.{u} :=
  seifertRefinement_of_elementarizeClosed_of_progress hE (progress_of_split_of_terminal hS hT)

namespace ElementaryPresentation

variable {W : CompactCarrier.{u}}

theorem exists_hasLinearSeams_preserving_complexity (E : ElementaryPresentation W) :
    ∃ (E' : ElementaryPresentation W)
      (hc : E'.toTorus.pairing.count = E.toTorus.pairing.count)
      (hp : E'.toTorus.components.count = E.toTorus.components.count),
      E'.HasLinearSeams ∧ E'.toTorus.cutCarrier = E.toTorus.cutCarrier ∧
      E'.complexity = E.complexity ∧
      (∀ i, E'.kind i = E.kind (Fin.cast hp i)) ∧
      (∀ j, Fin.cast hp (E'.toTorus.leftPiece j) = E.toTorus.leftPiece (Fin.cast hc j)) ∧
      (∀ j, Fin.cast hp (E'.toTorus.rightPiece j) = E.toTorus.rightPiece (Fin.cast hc j)) ∧
      (∀ j, torusUnit (E'.toTorus.pairing.matching j) =
        torusUnit (E.toTorus.pairing.matching (Fin.cast hc j))) ∧
      (∀ j b, E'.fillingDistance j b = E.fillingDistance (Fin.cast hc j) b) ∧
      ∀ j, (E'.toTorus.seam j).target = (E.toTorus.seam (Fin.cast hc j)).target :=
  E.exists_hasLinearSeams_of_torusMappingClassLinear torusMappingClassLinear_holds

variable {Q : ConnectedClosedOrientedManifold.{u} 3}

theorem exists_solidExtension_of_meridianStabilizer
    (f : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)
    (hf : torusUnit f • meridianSlope = meridianSlope) :
    ∃ D : (UnitDisc.{0} × Circle) ≃ₘ⟮(𝓡∂ 2).prod (𝓡 1), (𝓡∂ 2).prod (𝓡 1)⟯
        UnitDisc.{0} × Circle,
      ∀ t v : Circle, D (fillingDiscBoundary t, v) =
        (fillingDiscBoundary (f (t, v)).1, (f (t, v)).2) :=
  Seifert.exists_solidExtension_of_meridianStabilizer torusMappingClassLinear_holds f hf

theorem exists_fillingSelectedCharts_of_hostKind_eq_three
    (E : ElementaryPresentation (Geometrization.carrier Q)) (j : Fin E.toTorus.pairing.count)
    (b : Bool) (h : E.IsMergeSeam j b) (hk3 : E.kind (E.hostPiece j b) = 3) :
    ∃ q : ℤ, E.mergeSlope j b = Seifert.sectionSlope q ∧
      Nonempty (BlockCharts.SeifertBlockCharts (fillingProductCarrier E j) (selectedNormalData q)) :=
  exists_fillingSelectedCharts_of_torusMappingClassLinear torusMappingClassLinear_holds E j b h hk3

theorem fillingProductCarrier_linearize_eq_self
    (E : ElementaryPresentation (Geometrization.carrier Q)) (j : Fin E.toTorus.pairing.count) :
    fillingProductCarrier (E.linearize torusMappingClassLinear_holds) j =
      fillingProductCarrier E j :=
  E.fillingProductCarrier_linearize_of_torusMappingClassLinear torusMappingClassLinear_holds j

theorem exists_fillingProductDiffeomorph_of_hostKind_eq_three
    (E : ElementaryPresentation (Geometrization.carrier Q)) (j : Fin E.toTorus.pairing.count)
    (b : Bool) (h : E.IsMergeSeam j b) (hk3 : E.kind (E.hostPiece j b) = 3) :
    Nonempty ((planarSet.{u} 2 × Circle) ≃ₘ⟮(𝓡∂ 2).prod (𝓡 1),
      (fillingProductCarrier E j).model⟯ (fillingProductCarrier E j).Carrier) :=
  exists_fillingProductDiffeomorph_of_torusMappingClassLinear torusMappingClassLinear_holds E j b h hk3

theorem exists_fillingProduct_of_hostKind_eq_three
    (E : ElementaryPresentation (Geometrization.carrier Q))
    (j : Fin E.toTorus.pairing.count) (b : Bool) (h : E.IsMergeSeam j b)
    (hk3 : E.kind (E.hostPiece j b) = 3) :
    ∃ B : PlanarBase.{u} 2, Nonempty
      ((B.surface.Carrier × Circle) ≃ₘ⟮(Geometrization.GraphPresentation.SurfaceModel.model B.surface.kind).prod (𝓡 1),
        (fillingProductCarrier E j).model⟯ (fillingProductCarrier E j).Carrier) :=
  E.exists_fillingProduct_of_hostKind_eq_three_of_torusMappingClassLinear
    torusMappingClassLinear_holds j b h hk3

theorem exists_planarBase_diffeomorph_merge
    (E : ElementaryPresentation (Geometrization.carrier Q))
    (j : Fin E.toTorus.pairing.count) (b : Bool) (h : E.IsMergeSeam j b)
    (hf : E.HostSelfSeamFree j b) :
    ∃ B : PlanarBase.{u} (E.kind (E.hostPiece j b) - 1), Nonempty
      ((B.surface.Carrier × Circle) ≃ₘ⟮(Geometrization.GraphPresentation.SurfaceModel.model B.surface.kind).prod (𝓡 1),
        (E.mergeContraction j b h hf
          (TorusPresentation.externalPiece_not_mem_of_closed _ _)).cutCarrier.model⟯
        (E.mergeContraction j b h hf
          (TorusPresentation.externalPiece_not_mem_of_closed _ _)).components.piece
        (E.mergeLast j b h hf (TorusPresentation.externalPiece_not_mem_of_closed _ _))) :=
  E.exists_planarBase_diffeomorph_merge_of_torusMappingClassLinear
    torusMappingClassLinear_holds j b h hf

theorem exists_merge_of_selfSeamFree
    (E : ElementaryPresentation (Geometrization.carrier Q))
    (j : Fin E.toTorus.pairing.count) (b : Bool) (h : E.IsMergeSeam j b)
    (hf : E.HostSelfSeamFree j b) :
    ∃ E' : ElementaryPresentation (Geometrization.carrier Q),
      E'.complexity + 1 = E.complexity :=
  E.exists_merge_of_selfSeamFree_of_torusMappingClassLinear torusMappingClassLinear_holds j b h hf

theorem exists_complexity_one_of_selfSeam_core_of_sidePieces_eq_host
    (E : ElementaryPresentation (Geometrization.carrier Q))
    (j : Fin E.toTorus.pairing.count) (b : Bool) (h : E.IsMergeSeam j b)
    (k : Fin E.toTorus.pairing.count)
    (hl : E.toTorus.leftPiece k = E.hostPiece j b)
    (hr : E.toTorus.rightPiece k = E.hostPiece j b) :
    ∃ E' : ElementaryPresentation (Geometrization.carrier Q), E'.complexity = 1 :=
  E.exists_complexity_one_of_selfSeam_core_of_torusMappingClassLinear j b h k hl hr torusMappingClassLinear_holds

theorem exists_complexity_one_of_selfSeam_redundant_of_hostKind_eq_three
    (E : ElementaryPresentation (Geometrization.carrier Q))
    (j : Fin E.toTorus.pairing.count) (b : Bool) (h : E.IsMergeSeam j b)
    (k : Fin E.toTorus.pairing.count)
    (hl : E.toTorus.leftPiece k = E.hostPiece j b)
    (hr : E.toTorus.rightPiece k = E.hostPiece j b)
    (hH : E.kind (E.hostPiece j b) = 3) (hc : E.toTorus.components.count = 2)
    (hn : E.complexity = 2) :
    ∃ E' : ElementaryPresentation (Geometrization.carrier Q), E'.complexity = 1 :=
  E.exists_complexity_one_of_selfSeam_redundant_of_torusMappingClassLinear j b h k hl hr hH hc hn
    torusMappingClassLinear_holds

end ElementaryPresentation

namespace SeifertBlock

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData}

theorem nonempty_seifertBlockCharts (B : SeifertBlock W d) :
    Nonempty (BlockCharts.SeifertBlockCharts W d) :=
  B.exists_charts_of_torusMappingClassLinear torusMappingClassLinear_holds

theorem nonempty_seifertBlockCharts_of_ports_eq_zero (B : SeifertBlock W d) (h : d.ports = 0) :
    Nonempty (BlockCharts.SeifertBlockCharts W d) :=
  B.exists_closed_charts_of_torusMappingClassLinear torusMappingClassLinear_holds h

def twistedIBundleInteriorGeometryOfOnePortTwoCones (B : SeifertBlock W d) (q₁ q₂ : ℤ)
    (hports : d.ports = 1) (hcones : d.cones = [(2, q₁), (2, q₂)]) :
    W.InteriorGeometry ⊤ :=
  B.twistedIBundleInteriorGeometryOfTorusMappingClassLinear torusMappingClassLinear_holds q₁ q₂ hports hcones

theorem twistedIBundleInteriorGeometry_model_eq_euclidean (B : SeifertBlock W d) (q₁ q₂ : ℤ)
    (hports : d.ports = 1) (hcones : d.cones = [(2, q₁), (2, q₂)]) :
    letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
    letI := Manifold.interiorIsManifold W.model ∞ (M := W.pieceInterior ⊤)
    (B.twistedIBundleInteriorGeometryOfOnePortTwoCones q₁ q₂ hports hcones).model =
      ThurstonModel.euclidean :=
  B.twistedIBundleInteriorGeometry_model_of_torusMappingClassLinear torusMappingClassLinear_holds q₁ q₂ hports hcones

theorem exists_openInteriorGeometry_model_eq_openGeometryModel (B : SeifertBlock W d)
    (hB : B.IsGoodBlock) (hopen : 0 < d.ports) (hA : FilledPantsBlockGeometry.{u}) :
    ∃ G : W.InteriorGeometry ⊤,
      let := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
      let := Manifold.interiorIsManifold W.model ∞ (M := W.pieceInterior ⊤)
      G.model = d.openGeometryModel :=
  B.exists_openInteriorGeometry_model_of_torusMappingClassLinear hB hopen torusMappingClassLinear_holds hA

theorem nonempty_openInteriorGeometry_of_goodBlock (B : SeifertBlock W d) (hB : B.IsGoodBlock)
    (hopen : 0 < d.ports) (hA : FilledPantsBlockGeometry.{u}) :
    Nonempty (W.InteriorGeometry ⊤) :=
  B.exists_openInteriorGeometry_of_torusMappingClassLinear hB hopen torusMappingClassLinear_holds hA

def openInteriorGeometryOfGoodBlock (B : SeifertBlock W d) (hB : B.IsGoodBlock)
    (hopen : 0 < d.ports) (hA : FilledPantsBlockGeometry.{u}) : W.InteriorGeometry ⊤ :=
  B.openInteriorGeometryOfTorusMappingClassLinear hB hopen torusMappingClassLinear_holds hA

end SeifertBlock

namespace BlockedPresentation

variable {Q : ConnectedClosedOrientedManifold.{u} 3}

def geometricDecompositionOfGoodBlockedPresentationWithPositivePorts
    (B : BlockedPresentation (Geometrization.carrier Q)) (hB : B.IsGood)
    (hp : ∀ i, 0 < (B.data i).ports) (hA : FilledPantsBlockGeometry.{u}) :
    GeometricDecomposition Q :=
  B.geometricDecompositionOfPositivePortsOfTorusMappingClassLinear hB hp torusMappingClassLinear_holds hA

end BlockedPresentation

theorem geometricDecomposition_or_closedSmallBlock_of_goodBlockUnion
    (hA : FilledPantsBlockGeometry.{u}) (hC : ClosedTriangleBlockGeometry.{u})
    (Q : ConnectedClosedOrientedManifold.{u} 3) (hQ : GoodBlockUnion Q) :
    Nonempty (GeometricDecomposition Q) ∨
      ∃ d : Seifert.Data.SeifertData, d.ports = 0 ∧ d.cones.length ≤ 2 ∧
        Nonempty (SeifertBlock (Geometrization.carrier Q) d) :=
  goodBlockUnionGeometry_or_closedSmallBlock_of_torusMappingClassLinear torusMappingClassLinear_holds hA hC Q hQ

theorem exists_meridianPreserving_solidTorusDiffeomorph
    (φ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)
    (hμ : torusUnit φ • meridianSlope = meridianSlope) :
    ∃ (F : solidTorusSet.{u} ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ solidTorusSet.{u}) (δ : ℝ),
      0 < δ ∧ δ ≤ 1 ∧ ∀ p ∈ halfCollarSource, p.2.val 0 < δ →
        F (solidTorusCollar p) = solidTorusCollar (φ p.1, p.2) :=
  exists_meridianPreserving_solidTorusDiffeomorph_of_mappingClassLinear
    torusMappingClassLinear_holds φ hμ

theorem SolidTorusPiece.exists_comparison_germ
    {W : CompactCarrier.{u}} {T : TorusPresentation W} {i : Fin T.components.count}
    {V : CompactCarrier.{v}} {E : TorusPresentation V} {l : Fin E.components.count}
    (P : SolidTorusPiece T i) (Q : SolidTorusPiece E l)
    (φ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)
    (hμ : torusUnit φ • meridianSlope = meridianSlope) :
    ∃ δ > (0 : ℝ), ∃ H : T.components.piece i ≃ₘ⟮T.cutCarrier.model, E.cutCarrier.model⟯
      E.components.piece l,
      ∀ p ∈ halfCollarSource, p.2.val 0 < δ →
        H (T.pieceCollar i (P.port 0) p) = E.pieceCollar l (Q.port 0) (φ p.1, p.2) :=
  P.exists_comparison_germ_of_mappingClassLinear torusMappingClassLinear_holds Q φ hμ

theorem exists_primitiveFillingComparison
    {W W' : CompactCarrier.{u}} {n r : ℕ}
    (B : PrimitiveFillingPresentation W n r) (B' : PrimitiveFillingPresentation W' n r)
    (ψ : Fin r ⊕ Fin n → (Torus ≃ₘ⟮torusModel, torusModel⟯ Torus))
    (h : B.presentation.components.piece (B.piece none) ≃ₘ⟮B.presentation.cutCarrier.model,
      B'.presentation.cutCarrier.model⟯
        B'.presentation.components.piece (B'.piece none))
    (ho : h.preservesOrientation
      (B.presentation.cutCarrier.orientation.restrictOpen
        (B.presentation.components.piece (B.piece none)))
      (B'.presentation.cutCarrier.orientation.restrictOpen
        (B'.presentation.components.piece (B'.piece none))))
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1)
    (hgerm : ∀ a p, p ∈ halfCollarSource → p.2.val 0 < δ₀ →
      h (B.presentation.pieceCollar (B.piece none) (B.product.port (B.port a)) p) =
        B'.presentation.pieceCollar (B'.piece none) (B'.product.port (B'.port a))
          (ψ a p.1, p.2))
    (hslope : ∀ m, torusUnit (ψ (.inr m)) • B.slope m = B'.slope m) :
    ∃ (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
      ∃ (H : B.presentation.cutCarrier.Carrier ≃ₘ⟮B.presentation.cutCarrier.model,
          B'.presentation.cutCarrier.model⟯
            B'.presentation.cutCarrier.Carrier)
        (F : W.Carrier ≃ₘ⟮W.model, W'.model⟯ W'.Carrier)
        (q : B.presentation.pairing.QuotientSpace ≃ₜ B'.presentation.pairing.QuotientSpace),
      F.preservesOrientation W.orientation W'.orientation ∧
      (∀ x : B.presentation.components.piece (B.piece none), H x.val = (h x).val) ∧
      (∀ i : Option (Fin n), H '' (B.presentation.components.piece (B.piece i) : Set _) =
        (B'.presentation.components.piece (B'.piece i) : Set _)) ∧
      (∀ m p, p ∈ halfCollarSource → p.2.val 0 < δ →
        H (B.presentation.pairing.leftCollar (B.seam m) p) =
          B'.presentation.pairing.leftCollar (B'.seam m)
            (DehnFilling.primitiveFillingCorrection (B.presentation.pairing.matching (B.seam m))
              (B'.presentation.pairing.matching (B'.seam m)) (ψ (.inr m)) p.1, p.2)) ∧
      (∀ x, q (B.presentation.pairing.quotientMap x) =
        B'.presentation.pairing.quotientMap (H x)) ∧
      (∀ z, F (B.presentation.reconstruction z) = B'.presentation.reconstruction (q z)) ∧
      (∀ a p, p ∈ halfCollarSource → p.2.val 0 < δ →
        F (B.presentation.external.collar (B.free a) p) =
          B'.presentation.external.collar (B'.free a) (ψ (.inl a) p.1, p.2)) :=
  exists_primitiveFillingComparison_of_mappingClassLinear torusMappingClassLinear_holds
    B B' ψ h ho δ₀ hδ₀ hδ₀1 hgerm hslope

theorem exists_collarFillingDiffeomorph
    {W W' : CompactCarrier.{u}} {d : Seifert.Data.SeifertData}
    (B : SeifertBlock W d) (B' : SeifertBlock W' d) (hport : B.port = B'.port)
    (ho : (B.product.pieceDiffeomorph B'.product).preservesOrientation
      (B.presentation.cutCarrier.orientation.restrictOpen
        (B.presentation.components.piece (B.piece none)))
      (B'.presentation.cutCarrier.orientation.restrictOpen
        (B'.presentation.components.piece (B'.piece none)))) :
    ∃ F : W.Carrier ≃ₘ⟮W.model, W'.model⟯ W'.Carrier,
      F.preservesOrientation W.orientation W'.orientation ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        ∀ r p, p ∈ halfCollarSource → p.2.val 0 < δ →
          F (B.presentation.external.collar (B.free r) p) =
            B'.presentation.external.collar (B'.free r) p :=
  exists_collarFillingDiffeomorph_of_mappingClassLinear torusMappingClassLinear_holds
    B B' hport ho

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
