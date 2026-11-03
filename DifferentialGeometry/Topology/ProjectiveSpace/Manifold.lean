module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Topology.Manifold.Quotient
public import DifferentialGeometry.Topology.ProjectiveSpace.Real
public import DifferentialGeometry.Topology.Covering.NonSimplyConnectedQuotient

@[expose] public section

set_option autoImplicit false

open scoped Manifold ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {n : Nat} [Fact (Module.finrank Real E = n + 1)]

instance realProjectiveSpaceAntipodalGroupContMDiffConstSMul :
    ContMDiffConstSMul (𝓡 n) ∞ (realProjectiveSpaceAntipodalGroup E)
      (Metric.sphere (0 : E) 1) where
  contMDiff_const_smul gamma := by
    change ContMDiff (𝓡 n) (𝓡 n) ∞
      (gamma.1 : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    rcases realProjectiveSpaceAntipodalGroup_eq_one_or_generator gamma with h | h
    · rw [h]
      exact contMDiff_id
    · rw [h]
      exact contMDiff_neg_sphere

theorem realProjectiveSpaceQuotientMap_isLocalDiffeomorph :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞
      (realProjectiveSpaceQuotientMap (E := E)) :=
  MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul (𝓡 n)

theorem not_simplyConnectedSpace_realProjectiveSpace (hn : 1 ≤ n) :
    ¬ SimplyConnectedSpace (RealProjectiveSpace E) := by
  have hdim : 1 < Module.finrank Real E := by
    rw [show Module.finrank Real E = n + 1 from Fact.out]
    omega
  have hrank : 1 < Module.rank Real E := Module.one_lt_rank_of_one_lt_finrank hdim
  let _ : PathConnectedSpace (Metric.sphere (0 : E) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere hrank 0 zero_le_one)
  let p : Metric.sphere (0 : E) 1 → RealProjectiveSpace E :=
    realProjectiveSpaceQuotientMap (E := E)
  let tau : deck p :=
    ⟨realProjectiveSpaceAntipodalHomeomorph E, by
      funext z
      exact realProjectiveSpaceQuotientMap_eq_iff.mpr
        (Or.inr (realProjectiveSpaceAntipodalHomeomorph_coe z))⟩
  have htau : tau ≠ 1 := by
    intro h
    let y : Metric.sphere (0 : E) 1 := Classical.ofNonempty
    have hy : realProjectiveSpaceAntipodalHomeomorph E y = y := by
      have hc := congrArg
        (fun t : deck p =>
          (t : Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1) y) h
      simpa using hc
    exact realProjectiveSpaceAntipodalHomeomorph_fixed_point_free y hy
  exact Topology.not_simplyConnectedSpace_of_nontrivialCovering
    (realProjectiveSpaceQuotientMap_isCoveringMap (E := E)) tau htau

theorem not_simplyConnectedSpace_realProjectivePlane :
    ¬ SimplyConnectedSpace RealProjectivePlane := by
  let _ : Fact (Module.finrank Real (EuclideanSpace Real (Fin 3)) = 2 + 1) :=
    ⟨by simp⟩
  exact not_simplyConnectedSpace_realProjectiveSpace (E := EuclideanSpace Real (Fin 3))
    (n := 2) (by decide)

end DifferentialGeometry
