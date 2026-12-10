module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.SurfaceCoreDecomposition
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementarizeInstances
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementarizeWiringMobius

public section

set_option autoImplicit false

noncomputable section
open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

theorem mobiusBranch_hE :
    ∃ E : ElementaryPresentation mobiusBundleCarrier.{u}, ∃ h : E.toTorus.externalCount = 1,
      ∀ p, p ∈ halfCollarSource → E.toTorus.external.collar (Fin.cast h.symm 0) p =
        mobiusExternalCollar p :=
  ⟨acceptanceMobius, rfl, fun _ _ => rfl⟩

theorem elementarizeOnSubCollar_of_mobiusPiece
    (hMD5 : ∀ {C : CompactCarrier.{u}} {U : TopologicalSpace.Opens C.Carrier}
      (F : Geometrization.GraphPresentation.CircleFibration C U) (M : MobiusBase.{u}) {ι : M.surface.Carrier → F.base.Carrier}
      (_hι : Manifold.IsSmoothEmbedding
        (Geometrization.GraphPresentation.SurfaceModel.model M.surface.kind) (Geometrization.GraphPresentation.SurfaceModel.model F.base.kind) ∞ ι)
      (c : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Geometrization.GraphPresentation.SurfaceModel.model F.base.kind) (Circle × ℝ)
        F.base.Carrier ∞)
      (_hc : c.source = {p | -1 < p.2 ∧ p.2 < 1}) (b : Bool) (σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle)
      (_hcol : ∀ t s (hs : 0 ≤ s), s < 1 →
        ι (M.collar (t, halfSpacePoint s hs)) = c (σ t, if b then s else -s))
      (_hint : ∀ q, (Geometrization.GraphPresentation.SurfaceModel.model F.base.kind).IsInteriorPoint (ι q))
      (L : LiftedBicollar F c),
      ∃ χ : mobiusBundleCarrier.{u}.Carrier → U, ContMDiff (𝓡∂ 3) C.model ∞ (fun q => (χ q).val) ∧
        Function.Injective χ ∧
        (∀ q, Function.Bijective (mfderiv (𝓡∂ 3) C.model (fun q => (χ q).val) q)) ∧
        range χ = F.projection ⁻¹' range ι ∧
        range (fun t => χ (mobiusExternalCollar (t, halfZero))) =
          F.projection ⁻¹' range (fun θ => c (θ, 0)) ∧
        ∃ δ > 0, ∀ t s (hs : 0 ≤ s), s < δ → χ (mobiusExternalCollar (t, halfSpacePoint s hs)) =
          L.flow (if b then s else -s) (χ (mobiusExternalCollar (t, halfZero)))) :
    ElementarizeOnSubCollar.{u} :=
  elementarizeOnSubCollar_of_mobiusBranch
    (fun _ D => Seifert.exists_planarMobiusDecomposition_core_of_shrink D) hMD5
    mobiusBranch_hE

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
