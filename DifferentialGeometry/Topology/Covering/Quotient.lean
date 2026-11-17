module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Geometry.Manifold.Algebra.SMul

@[expose] public section

namespace MulAction

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]

private theorem isCancelSMul_of_torsion_free [ProperlyDiscontinuousSMul G X]
    (hG : ∀ g : G, IsOfFinOrder g → g = 1) : IsCancelSMul G X := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro g x hg
  let S := stabilizer G x
  let _ : Finite S := (ProperlyDiscontinuousSMul.finite_stabilizer (Γ := G) x).to_subtype
  exact hG g (S.subtype.isOfFinOrder (isMulTorsion_of_finite (⟨g, hg⟩ : S)))

theorem isCoveringMap_quotientMk_of_torsion_free [ProperlyDiscontinuousSMul G X]
    [LocallyCompactSpace X] [T2Space X] [ContinuousConstSMul G X]
    (hG : ∀ g : G, IsOfFinOrder g → g = 1) :
    IsCoveringMap (Quotient.mk (MulAction.orbitRel G X)) := by
  let _ : IsCancelSMul G X := isCancelSMul_of_torsion_free hG
  exact (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G)).isCoveringMap

end MulAction

namespace DifferentialGeometry.Topology

open scoped Manifold ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable (Γ M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [Group Γ] [MulAction Γ M] [ProperlyDiscontinuousSMul Γ M] [ContinuousConstSMul Γ M]
  [IsCancelSMul Γ M] [T2Space M] [LocallyCompactSpace M] [ContMDiffConstSMul I ∞ Γ M]

theorem isCoveringMap_quotient_mk :
    IsCoveringMap (Quotient.mk'' : M → MulAction.orbitRel.Quotient Γ M) :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.isCoveringMap

end DifferentialGeometry.Topology
