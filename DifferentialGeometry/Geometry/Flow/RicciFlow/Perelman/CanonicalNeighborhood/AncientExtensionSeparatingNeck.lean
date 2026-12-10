module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FarPointSeparatingNeckFrontier

public section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransversePath.start_not_mem {p z : M} {sphere : Set M}
    (c : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransversePath p z sphere) : p ∉ sphere := by
  intro hp
  have h0 : (0 : ℝ) ∈ c.crossings :=
    (c.crossings_eq 0 ⟨le_rfl, zero_le_one⟩).mp (by rw [c.start]; exact hp)
  exact absurd (c.crossings_interior 0 h0).1 (lt_irrefl 0)

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransversePath.finish_not_mem {p z : M} {sphere : Set M}
    (c : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransversePath p z sphere) : z ∉ sphere := by
  intro hz
  have h1 : (1 : ℝ) ∈ c.crossings :=
    (c.crossings_eq 1 ⟨zero_le_one, le_rfl⟩).mp (by rw [c.finish]; exact hz)
  exact absurd (c.crossings_interior 1 h1).2 (lt_irrefl 1)

theorem normalizedSequence_false_of_sigma_nonpos {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsigma : sigma ≤ 0) (X : NormalizedSequence.{u} eps kappa sigma Phi) : False := by
  have h := (X.noncollapse 0).1
  have hle : Real.sqrt (X.scale 0) * sigma ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hsigma
  exact absurd h (not_lt.mpr hle)

theorem farPointSeparatingNeckInput_of_sigma_nonpos {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsigma : sigma ≤ 0) : FarPointSeparatingNeckInput.{u} kappa sigma Phi := by
  refine ⟨1, one_pos, fun eps _ _ X _ _ _ _ _ _ _ _ => ?_⟩
  exact (normalizedSequence_false_of_sigma_nonpos hsigma X).elim

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
