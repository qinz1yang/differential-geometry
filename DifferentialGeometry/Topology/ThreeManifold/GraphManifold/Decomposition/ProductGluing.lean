module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementarizeProof
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def rawGraphPresentationOfProductCutSystem {W : CompactCarrier.{u}} {k : CarrierModel}
    (S : EmbeddedCutSystem W k) (C : S.ProductCertificate) : Geometrization.GraphPresentation.RawGraphPresentation W :=
  (S.toElementaryPresentation C).toRaw

theorem rawGraphPresentationOfProductCutSystem_seam {W : CompactCarrier.{u}}
    {k : CarrierModel} (S : EmbeddedCutSystem W k) (C : S.ProductCertificate)
    (j : Fin S.seamCount) :
    (rawGraphPresentationOfProductCutSystem S C).seam j = S.seam j := rfl

theorem rawGraphPresentationOfProductCutSystem_matching {W : CompactCarrier.{u}}
    {k : CarrierModel} (S : EmbeddedCutSystem W k) (C : S.ProductCertificate)
    (j : Fin S.seamCount) :
    (rawGraphPresentationOfProductCutSystem S C).pairing.matching j = S.matching j := rfl

theorem rawGraphPresentationOfProductCutSystem_external_collar {W : CompactCarrier.{u}}
    {k : CarrierModel} (S : EmbeddedCutSystem W k) (C : S.ProductCertificate)
    (i : Fin S.externalCount) (p : Torus × EuclideanHalfSpace 1) :
    (rawGraphPresentationOfProductCutSystem S C).external.collar i p =
      S.fold (S.sideCollar (S.externalSide i) p) :=
  S.toTorusPresentation_external_collar (W := W) (k := k) i p

theorem rawGraphPresentationOfProductCutSystem_counts {W : CompactCarrier.{u}}
    {k : CarrierModel} (S : EmbeddedCutSystem W k) (C : S.ProductCertificate) :
    (rawGraphPresentationOfProductCutSystem S C).components.count = S.count ∧
    (rawGraphPresentationOfProductCutSystem S C).pairing.count = S.seamCount ∧
    (rawGraphPresentationOfProductCutSystem S C).externalCount = S.externalCount :=
  ⟨rfl, rfl, rfl⟩

def rawGraphPresentationOfProductRefinement {W : CompactCarrier.{u}}
    (T : TorusPresentation W) (R : T.ProductRefinement) : Geometrization.GraphPresentation.RawGraphPresentation W :=
  R.toElementaryPresentation.toRaw

theorem rawGraphPresentationOfProductRefinement_external_collar {W : CompactCarrier.{u}}
    (T : TorusPresentation W) (R : T.ProductRefinement) (i : Fin T.externalCount)
    {p : Torus × EuclideanHalfSpace 1} (hp : p ∈ halfCollarSource) :
    (rawGraphPresentationOfProductRefinement T R).external.collar i p =
      T.external.collar i p :=
  R.toElementaryPresentation_external_collar (W := W) (T := T) i hp

theorem rawGraphPresentationOfProductRefinement_seam_old {W : CompactCarrier.{u}}
    (T : TorusPresentation W) (R : T.ProductRefinement) (j : Fin T.pairing.count) :
    (rawGraphPresentationOfProductRefinement T R).seam (finSumFinEquiv (.inr j)) =
      T.seam j :=
  R.toRefinement.splice_seam_old (W := W) (T := T) j

theorem rawGraphPresentationOfProductRefinement_matching_old {W : CompactCarrier.{u}}
    (T : TorusPresentation W) (R : T.ProductRefinement) (j : Fin T.pairing.count) :
    (rawGraphPresentationOfProductRefinement T R).pairing.matching
      (finSumFinEquiv (.inr j)) = T.pairing.matching j :=
  R.toRefinement.splice_matching_old (W := W) (T := T) j

theorem rawGraphPresentationOfProductRefinement_counts {W : CompactCarrier.{u}}
    (T : TorusPresentation W) (R : T.ProductRefinement) :
    (rawGraphPresentationOfProductRefinement T R).components.count = R.count ∧
    (rawGraphPresentationOfProductRefinement T R).pairing.count =
      R.newSeamCount + T.pairing.count ∧
    (rawGraphPresentationOfProductRefinement T R).externalCount = T.externalCount :=
  ⟨rfl, rfl, rfl⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
