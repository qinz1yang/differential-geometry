import DifferentialGeometry.Topology.ThreeManifold.Geometrization.CentrePrime
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTerminalFibre
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.UnionGeometryDispatch

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace BlockedPresentation

variable {Q : ConnectedClosedOrientedManifold.{u} 3}

theorem ports_eq_zero_of_pairing_count_eq_zero (B : BlockedPresentation (NoCuts.carrier Q))
    (hzero : B.base.pairing.count = 0) (i : Fin B.base.components.count) :
    (B.data i).ports = 0 := by
  have : IsEmpty (B.base.OwnedSide i) := ⟨fun s => by
    rcases s with ⟨k | k | k, -⟩
    · exact Fin.elim0 (Fin.cast hzero k)
    · exact Fin.elim0 (Fin.cast hzero k)
    · exact Fin.elim0 (Fin.cast B.base.externalCount_eq_zero k)⟩
  rw [← (B.block i).externalCount_eq, B.externalCount_eq i, Fintype.card_eq_zero]

end BlockedPresentation

theorem cones_length_le_two_or_eq_three (d : SeifertData) :
    d.cones.length ≤ 2 ∨ d.cones.length = 3 := by
  have h := d.ports_add_length_add_length
  have hk := d.k_le_three
  omega

end DifferentialGeometry.Topology.ThreeManifold.Seifert
