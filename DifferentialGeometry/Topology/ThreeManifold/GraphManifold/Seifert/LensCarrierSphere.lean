module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.LensCarrierLinear
public import DifferentialGeometry.Topology.ThreeManifold.LensSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem exists_orientedDiffeomorph_sphere_of_lens_one_matching
    {Q : ConnectedClosedOrientedManifold.{u} 3}
    (T : TorusPresentation (NoCuts.carrier Q)) (hc : T.components.count = 2)
    (P : ∀ i, SolidTorusPiece T i) (j : Fin T.pairing.count)
    (q : ℤ) (hpq : IsCoprime (1 : ℤ) q)
    (hm : T.pairing.matching j = linearTorusDiffeomorph (lensMatrixUnit 1 q hpq)) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph Q.toClosedOrientedManifold
      standardThreeSphereLift.{u}.toClosedOrientedManifold) := by
  obtain ⟨f⟩ := exists_diffeomorph_lens_of_linearTwoSolidTori 1 q hpq T hc P j hm
  obtain ⟨g⟩ := DifferentialGeometry.Topology.ThreeManifold.exists_orientedDiffeomorph_lensSpace_one_sphere.{u} q hpq
  rcases (f.trans g.1).preservesOrientation_or_preservesOrientation_opposite Q.orientation
    standardThreeSphereLift.{u}.orientation with h | h
  · exact ⟨⟨f.trans g.1, h⟩⟩
  · obtain ⟨r⟩ := standardThreeSphereLift_orientationReversing_diffeomorph.{u}
    let e : ClosedOrientedManifold.OrientedDiffeomorph Q.toClosedOrientedManifold
        standardThreeSphereLift.{u}.opposite.toClosedOrientedManifold := ⟨f.trans g.1, h⟩
    exact ⟨e.trans r⟩

end DifferentialGeometry.Topology.ThreeManifold.Seifert
