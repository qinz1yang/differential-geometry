module

public import DifferentialGeometry.Topology.Manifold.FamilyIsotopyFlow
public import DifferentialGeometry.Topology.Manifold.Isotopy.Homeomorph
public import DifferentialGeometry.Topology.Manifold.Isotopy.Extension

@[expose] public section

set_option autoImplicit false
open scoped Manifold ContDiff Topology
open Set Function Filter Bundle
noncomputable section
namespace DifferentialGeometry.RicciFlow.LongTime

theorem exists_thickening_Icc_subset {J : Set ℝ} (hJ : IsOpen J) {a b : ℝ} (hab : a ≤ b)
    (hJab : Icc a b ⊆ J) : ∃ δ : ℝ, 0 < δ ∧ Icc (a - 2 * δ) (b + 2 * δ) ⊆ J := by
  obtain ⟨ε, hε, hsub⟩ := isCompact_Icc.exists_cthickening_subset_open hJ hJab
  refine ⟨ε / 2, by positivity, fun y hy => hsub ?_⟩
  have h1 := hy.1
  have h2 := hy.2
  refine Metric.mem_cthickening_of_dist_le y (max a (min y b)) ε _
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩ ?_
  rw [Real.dist_eq, abs_le]
  constructor <;> rcases le_total y b with h | h <;> rcases le_total a y with h' | h' <;>
    simp [*] <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

end DifferentialGeometry.RicciFlow.LongTime
