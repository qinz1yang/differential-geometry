module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.PrimeStructureNonneg
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MobiusBranch

public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold

universe u

theorem graphPrimeStructure_of_normalize_of_elementarize
    (hM2 : MoveSplitTerminalRaw.{u})
    (hfin : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : GraphManifold.Seifert.Data.SeifertData),
      SeifertBlock (Geometrization.carrier Q) d → d.ports = 0 → d.cones.length = 3 → 0 < d.orbChi →
        Finite (FundamentalGroup Q.Carrier (chosenPoint Q)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : GraphManifold.Seifert.Data.SeifertData)
      (B : SeifertBlock (Geometrization.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1) :
    GraphManifold.GraphPrimeStructure.{u} :=
  graphPrimeStructure_of_normalize hM2 GraphManifold.Seifert.elementarizeOnSubCollar hfin hnon

theorem graphPrimeStructure_of_sideData_of_nonneg_of_elementarize
    (hN4 : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3)
      (E : ElementaryPresentation (Geometrization.carrier Q)) {j : Fin E.toTorus.pairing.count}
      {b : Bool} (h : E.IsSplitSeam j b) (hlin : E.IsLinearSeam j)
      {T : SphericalTubeSystem Q.toClosedOrientedManifold}
      (_ : T = E.splitSeamTube j b h hlin) {N : ClosedOrientedManifold.{u} 3}
      (K : SphericalCapping Q.toClosedOrientedManifold N T) (a : T.Index),
        ∃ δ₀ > (0 : ℝ), ∀ δ₂, 0 < δ₂ → δ₂ ≤ δ₀ → Nonempty (E.SideData h K a δ₂))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : GraphManifold.Seifert.Data.SeifertData)
      (B : SeifertBlock (Geometrization.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1) :
    GraphManifold.GraphPrimeStructure.{u} :=
  graphPrimeStructure_of_sideData_of_nonneg hN4 GraphManifold.Seifert.elementarizeOnSubCollar hnon

theorem exists_prime_decomposition_of_sideData_of_elementarize
    (hN4 : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3)
      (E : ElementaryPresentation (Geometrization.carrier Q)) {j : Fin E.toTorus.pairing.count}
      {b : Bool} (h : E.IsSplitSeam j b) (hlin : E.IsLinearSeam j)
      {T : SphericalTubeSystem Q.toClosedOrientedManifold}
      (_ : T = E.splitSeamTube j b h hlin) {N : ClosedOrientedManifold.{u} 3}
      (K : SphericalCapping Q.toClosedOrientedManifold N T) (a : T.Index),
        ∃ δ₀ > (0 : ℝ), ∀ δ₂, 0 < δ₂ → δ₂ ≤ δ₀ → Nonempty (E.SideData h K a δ₂))
    (hfin : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : GraphManifold.Seifert.Data.SeifertData),
      SeifertBlock (Geometrization.carrier Q) d → d.ports = 0 → d.cones.length = 3 → 0 < d.orbChi →
        Finite (FundamentalGroup Q.Carrier (chosenPoint Q)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : GraphManifold.Seifert.Data.SeifertData)
      (B : SeifertBlock (Geometrization.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (M : ConnectedClosedOrientedManifold.{u} 3) (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier M)) :
    ∃ D : PrimeDecomposition M,
      ∀ i : Fin D.factors.length,
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier (D.factors.get i))) :=
  exists_prime_decomposition_of_sideData hN4 GraphManifold.Seifert.elementarizeOnSubCollar hfin hnon M G

theorem exists_prime_decomposition_of_sideData_of_nonneg_of_elementarize
    (hN4 : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3)
      (E : ElementaryPresentation (Geometrization.carrier Q)) {j : Fin E.toTorus.pairing.count}
      {b : Bool} (h : E.IsSplitSeam j b) (hlin : E.IsLinearSeam j)
      {T : SphericalTubeSystem Q.toClosedOrientedManifold}
      (_ : T = E.splitSeamTube j b h hlin) {N : ClosedOrientedManifold.{u} 3}
      (K : SphericalCapping Q.toClosedOrientedManifold N T) (a : T.Index),
        ∃ δ₀ > (0 : ℝ), ∀ δ₂, 0 < δ₂ → δ₂ ≤ δ₀ → Nonempty (E.SideData h K a δ₂))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : GraphManifold.Seifert.Data.SeifertData)
      (B : SeifertBlock (Geometrization.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (M : ConnectedClosedOrientedManifold.{u} 3) (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier M)) :
    ∃ D : PrimeDecomposition M,
      ∀ i : Fin D.factors.length,
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier (D.factors.get i))) :=
  exists_prime_decomposition_of_sideData_of_nonneg hN4 GraphManifold.Seifert.elementarizeOnSubCollar hnon M G

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold
