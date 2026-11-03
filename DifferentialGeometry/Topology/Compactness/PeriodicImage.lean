module

public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem isCompact_image_of_periodic {Y : Type*} [TopologicalSpace Y]
    {Φ : ℝ → ℝ → Y} {s v : ℝ}
    (hper : ∀ x t, Φ (x + 1) t = Φ x t)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2) (Icc 0 1 ×ˢ Icc s v)) :
    IsCompact ((fun p : ℝ × ℝ => Φ p.1 p.2) '' (univ ×ˢ Icc s v)) := by
  have heq : (fun p : ℝ × ℝ => Φ p.1 p.2) '' (univ ×ˢ Icc s v) =
      (fun p : ℝ × ℝ => Φ p.1 p.2) '' (Icc 0 1 ×ˢ Icc s v) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x, t⟩, hxt, rfl⟩
      have hp : Function.Periodic (fun y => Φ y t) 1 := fun y => hper y t
      obtain ⟨y, hy, hxy⟩ := hp.exists_mem_Ico₀ (by norm_num : (0 : ℝ) < 1) x
      exact ⟨(y, t), ⟨⟨hy.1, hy.2.le⟩, hxt.2⟩, hxy.symm⟩
    · exact image_mono (prod_mono (subset_univ _) Subset.rfl)
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hcont

end DifferentialGeometry.Topology
