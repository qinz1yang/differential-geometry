import DifferentialGeometry.Topology.PiecewiseLinear.SphereInnermostDisk
import DifferentialGeometry.Topology.PiecewiseLinear.SphereSchoenflies
import DifferentialGeometry.Topology.PiecewiseLinear.LocalInnermostDisk

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.exists_innermost_disk_subset {S P : Set E} (hS : IsPLSphere 2 S)
    (hPS : P ⊆ S) {ι : Type*} [Finite ι] {J : ι → Set E}
    (hJ : ∀ i, IsPLSphere 1 (J i)) (hJS : ∀ i, J i ⊆ S)
    (hdisj : Pairwise fun i j => Disjoint (J i) (J j))
    (hexists : ∃ (i : ι) (D : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ P ∧
        q '' stdSimplexBoundary 2 = J i) :
    ∃ (i : ι) (D : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ P ∧
        q '' stdSimplexBoundary 2 = J i ∧ ∀ j, j ≠ i → Disjoint D (J j) := by
  obtain ⟨i₀, D₀, q₀, hq₀, hD₀P, hq₀J⟩ := hexists
  obtain ⟨i, D, q, hq, hDD₀, hqJ, hdisj'⟩ :=
    hS.exists_innermost_disk_subset_of_eventually_eq (T := S) hq₀ (hD₀P.trans hPS)
      (fun _ _ => Filter.Eventually.of_forall fun _ => Iff.rfl) hJ hJS hdisj i₀ hq₀J
  exact ⟨i, D, q, hq, hDD₀.trans hD₀P, hqJ, hdisj'⟩

end DifferentialGeometry.Topology.PiecewiseLinear
