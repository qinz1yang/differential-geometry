module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.PrimeStructureElementarize
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTerminalCoverEuler

public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold

universe u

theorem graphPrimeStructure_of_cappedSolidTori
    (hN4 : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3)
      (E : ElementaryPresentation (Geometrization.carrier Q)) {j : Fin E.toTorus.pairing.count}
      {b : Bool} (h : E.IsSplitSeam j b) (hlin : E.IsLinearSeam j)
      {T : SphericalTubeSystem Q.toClosedOrientedManifold}
      (_ : T = E.splitSeamTube j b h hlin) {N : ClosedOrientedManifold.{u} 3}
      (K : SphericalCapping Q.toClosedOrientedManifold N T) (a : T.Index),
        ∃ δ₀ > (0 : ℝ), ∀ δ₂, 0 < δ₂ → δ₂ ≤ δ₀ → Nonempty (E.SideData h K a δ₂)) :
    GraphManifold.GraphPrimeStructure.{u} :=
  graphPrimeStructure_of_sideData_of_nonneg_of_elementarize hN4 (fun Q d B hclosed hcones _ => closedTriangle_fibre_nontrivial Q d B hclosed hcones)

theorem exists_prime_decomposition_of_rawGraphPresentation_of_cappedSolidTori
    (hN4 : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3)
      (E : ElementaryPresentation (Geometrization.carrier Q)) {j : Fin E.toTorus.pairing.count}
      {b : Bool} (h : E.IsSplitSeam j b) (hlin : E.IsLinearSeam j)
      {T : SphericalTubeSystem Q.toClosedOrientedManifold}
      (_ : T = E.splitSeamTube j b h hlin) {N : ClosedOrientedManifold.{u} 3}
      (K : SphericalCapping Q.toClosedOrientedManifold N T) (a : T.Index),
        ∃ δ₀ > (0 : ℝ), ∀ δ₂, 0 < δ₂ → δ₂ ≤ δ₀ → Nonempty (E.SideData h K a δ₂))
    (M : ConnectedClosedOrientedManifold.{u} 3) (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier M)) :
    ∃ D : PrimeDecomposition M,
      ∀ i : Fin D.factors.length,
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier (D.factors.get i))) :=
  exists_prime_decomposition_of_rawGraphPresentation_of_graphPrimeStructure
    (graphPrimeStructure_of_cappedSolidTori hN4) M G

theorem geometrizes_of_rawGraphPresentation_of_cappedSolidTori
    (hN4 : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3)
      (E : ElementaryPresentation (Geometrization.carrier Q)) {j : Fin E.toTorus.pairing.count}
      {b : Bool} (h : E.IsSplitSeam j b) (hlin : E.IsLinearSeam j)
      {T : SphericalTubeSystem Q.toClosedOrientedManifold}
      (_ : T = E.splitSeamTube j b h hlin) {N : ClosedOrientedManifold.{u} 3}
      (K : SphericalCapping Q.toClosedOrientedManifold N T) (a : T.Index),
        ∃ δ₀ > (0 : ℝ), ∀ δ₂, 0 < δ₂ → δ₂ ≤ δ₀ → Nonempty (E.SideData h K a δ₂))
    (hgeo : ∀ P : ConnectedClosedOrientedManifold.{u} 3, IsPrime P →
      Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier P) → Nonempty (GeometricDecomposition P))
    (M : ConnectedClosedOrientedManifold.{u} 3) (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier M)) :
    Geometrizes M :=
  geometrizes_of_rawGraphPresentation_of_graphPrimeStructure
    (graphPrimeStructure_of_cappedSolidTori hN4) hgeo M G

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold
