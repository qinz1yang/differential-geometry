import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.QuotientGroup.Finite
import DifferentialGeometry.Topology.Algebra.Group.FiniteExtension

set_option autoImplicit false
noncomputable section
open scoped commutatorElement
universe u
namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

variable {G : Type u} [Group G]

theorem finite_commutatorSet_of_finite_centerQuotient
    [Finite (G ⧸ Subgroup.center G)] : Finite (commutatorSet G) := by
  exact DifferentialGeometry.Topology.Algebra.Group.finite_commutatorSet_of_finite_centerQuotient
    (G := G)

theorem finite_of_finite_centralQuotient_abelianization (H : Subgroup G)
    (hH : H ≤ Subgroup.center G) [Finite (G ⧸ H)] [Finite (Abelianization G)] : Finite G := by
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (Subgroup.center G).FiniteIndex := Subgroup.finiteIndex_of_le hH
  exact DifferentialGeometry.Topology.Algebra.Group.finite_of_finite_center_quotient_abelianization
    (G := G)

theorem finite_of_finite_fibreQuotient_abelianization (z : G)
    (hz : ∀ g, g * z = z * g) [Finite (G ⧸ Subgroup.zpowers z)]
    [Finite (Abelianization G)] : Finite G := by
  apply finite_of_finite_centralQuotient_abelianization (Subgroup.zpowers z)
  exact Subgroup.zpowers_le.mpr (Subgroup.mem_center_iff.mpr hz)

end DifferentialGeometry.Topology.ThreeManifold.Seifert
