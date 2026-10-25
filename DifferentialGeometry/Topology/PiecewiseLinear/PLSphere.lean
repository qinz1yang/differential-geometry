import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldSubcomplexBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInvariance
import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.closure_sdiff_closure_sdiff_eq_of_isPLBall {n : ℕ} (hn : 1 ≤ n)
    {S D : Set E} (hS : IsPLSphere n S) (hD : IsPLBall n D) (hDS : D ⊆ S) :
    closure (S \ closure (S \ D)) = D := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨K, hKfin, hKS⟩ := hS.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  obtain ⟨A, hAfin, hAD⟩ := hD.isPolyhedron.exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  have hKsphere : IsPLSphere (m + 1) K.space := hKS.symm ▸ hS
  have hAball : IsPLBall (m + 1) A.space := hAD.symm ▸ hD
  have hK : IsCombinatorialManifoldWithBoundary (m + 1) K :=
    hKsphere.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
  have hA : IsCombinatorialManifoldWithBoundary (m + 1) A :=
    hAball.isCombinatorialManifoldWithBoundary
  have hAK : A.space ⊆ K.space := by
    rw [hAD, hKS]
    exact hDS
  have h := IsCombinatorialManifoldWithBoundary.closure_sdiff_closure_sdiff_eq K A hK hA hAK
  rw [hKS, hAD] at h
  exact h

end DifferentialGeometry.Topology.PiecewiseLinear
