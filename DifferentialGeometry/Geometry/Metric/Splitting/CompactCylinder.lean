module

public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingEnclosure
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section

open Metric Set WithLp
open scoped Topology

namespace DifferentialGeometry.Geometry

theorem isCompact_splitting_cylinder {N W : Type*} [MetricSpace N] [MetricSpace W] [CompactSpace W]
    (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) (b : ℝ) :
    IsCompact {x : N | |(Φ x).fst| ≤ b} := by
  have hc : Continuous fun q : ℝ × W => Φ.symm (toLp 2 q) :=
    Φ.symm.continuous.comp (WithLp.prod_continuous_toLp 2 ℝ W)
  have heq : {x : N | |(Φ x).fst| ≤ b} =
      (fun q : ℝ × W => Φ.symm (toLp 2 q)) '' (Icc (-b) b ×ˢ univ) := by
    ext x
    constructor
    · intro hx
      refine ⟨((Φ x).fst, (Φ x).snd), ⟨abs_le.mp hx, mem_univ _⟩, ?_⟩
      apply Φ.injective
      rw [Φ.apply_symm_apply]
      rfl
    · rintro ⟨⟨t, w⟩, ⟨ht, -⟩, rfl⟩
      change |(Φ (Φ.symm (toLp 2 (t, w)))).fst| ≤ b
      rw [Φ.apply_symm_apply]
      exact abs_le.mpr ht
  rw [heq]
  exact (isCompact_Icc.prod isCompact_univ).image hc

theorem dist_le_of_splitting_zero_factor {N W : Type*} [MetricSpace N] [MetricSpace W] {D : ℝ}
    (hD : ∀ a b : W, dist a b ≤ D) (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) {q x : N}
    (hq : (Φ q).fst = 0) {c : ℝ} (hx : |(Φ x).fst| ≤ c) :
    dist x q ≤ Real.sqrt (c ^ 2 + D ^ 2) := by
  rw [← Φ.dist_eq]
  apply dist_withLp_le_sqrt _ (hD _ _)
  rw [hq, sub_zero]
  exact hx

end DifferentialGeometry.Geometry
