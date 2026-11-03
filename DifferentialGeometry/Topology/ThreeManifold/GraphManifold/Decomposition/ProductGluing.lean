module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementarizeProof
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def rawGraphPresentation_of_productCutSystem {W : CompactCarrier.{u}} {k : CarrierModel}
    (S : EmbeddedCutSystem W k) (C : S.ProductCertificate) : RawGraphPresentation W :=
  (S.toElementaryPresentation C).toRaw

theorem rawGraphPresentation_of_productCutSystem_seam {W : CompactCarrier.{u}}
    {k : CarrierModel} (S : EmbeddedCutSystem W k) (C : S.ProductCertificate)
    (j : Fin S.seamCount) :
    (rawGraphPresentation_of_productCutSystem S C).seam j = S.seam j := rfl

theorem rawGraphPresentation_of_productCutSystem_matching {W : CompactCarrier.{u}}
    {k : CarrierModel} (S : EmbeddedCutSystem W k) (C : S.ProductCertificate)
    (j : Fin S.seamCount) :
    (rawGraphPresentation_of_productCutSystem S C).pairing.matching j = S.matching j := rfl

theorem rawGraphPresentation_of_productCutSystem_external_collar {W : CompactCarrier.{u}}
    {k : CarrierModel} (S : EmbeddedCutSystem W k) (C : S.ProductCertificate)
    (i : Fin S.externalCount) (p : Torus × EuclideanHalfSpace 1) :
    (rawGraphPresentation_of_productCutSystem S C).external.collar i p =
      S.fold (S.sideCollar (S.externalSide i) p) :=
  S.toTorusPresentation_external_collar (W := W) (k := k) i p

theorem rawGraphPresentation_of_productCutSystem_counts {W : CompactCarrier.{u}}
    {k : CarrierModel} (S : EmbeddedCutSystem W k) (C : S.ProductCertificate) :
    (rawGraphPresentation_of_productCutSystem S C).components.count = S.count ∧
    (rawGraphPresentation_of_productCutSystem S C).pairing.count = S.seamCount ∧
    (rawGraphPresentation_of_productCutSystem S C).externalCount = S.externalCount :=
  ⟨rfl, rfl, rfl⟩

def rawGraphPresentation_of_productRefinement {W : CompactCarrier.{u}}
    (T : TorusPresentation W) (R : T.ProductRefinement) : RawGraphPresentation W :=
  R.toElementaryPresentation.toRaw

theorem rawGraphPresentation_of_productRefinement_external_collar {W : CompactCarrier.{u}}
    (T : TorusPresentation W) (R : T.ProductRefinement) (i : Fin T.externalCount)
    {p : Torus × EuclideanHalfSpace 1} (hp : p ∈ halfCollarSource) :
    (rawGraphPresentation_of_productRefinement T R).external.collar i p =
      T.external.collar i p :=
  R.toElementaryPresentation_external_collar (W := W) (T := T) i hp

theorem rawGraphPresentation_of_productRefinement_seam_old {W : CompactCarrier.{u}}
    (T : TorusPresentation W) (R : T.ProductRefinement) (j : Fin T.pairing.count) :
    (rawGraphPresentation_of_productRefinement T R).seam (finSumFinEquiv (.inr j)) =
      T.seam j :=
  R.toRefinement.splice_seam_old (W := W) (T := T) j

theorem rawGraphPresentation_of_productRefinement_matching_old {W : CompactCarrier.{u}}
    (T : TorusPresentation W) (R : T.ProductRefinement) (j : Fin T.pairing.count) :
    (rawGraphPresentation_of_productRefinement T R).pairing.matching
      (finSumFinEquiv (.inr j)) = T.pairing.matching j :=
  R.toRefinement.splice_matching_old (W := W) (T := T) j

theorem rawGraphPresentation_of_productRefinement_counts {W : CompactCarrier.{u}}
    (T : TorusPresentation W) (R : T.ProductRefinement) :
    (rawGraphPresentation_of_productRefinement T R).components.count = R.count ∧
    (rawGraphPresentation_of_productRefinement T R).pairing.count =
      R.newSeamCount + T.pairing.count ∧
    (rawGraphPresentation_of_productRefinement T R).externalCount = T.externalCount :=
  ⟨rfl, rfl, rfl⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
