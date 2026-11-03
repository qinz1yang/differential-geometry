module

public import DifferentialGeometry.Geometry.Metric.CloudManifold

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.MetricGeometry

universe u

theorem affineSubspace_mk'_coe_of_mem {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (L : Submodule ℝ H) {x : H} (hx : x ∈ L) :
    (AffineSubspace.mk' x L : Set H) = L := by
  ext y
  change y ∈ AffineSubspace.mk' x L ↔ y ∈ L
  rw [AffineSubspace.mem_mk', vsub_eq_sub]
  exact L.sub_mem_iff_left hx

theorem exists_cloudManifold_flat (k K : ℕ) (ε : ℝ) (hε : 0 < ε) (hεsmall : ε ≤ 1 / 10) :
    ∃ cw : ℝ, 0 ≤ cw ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
        (L : Submodule ℝ H), Module.finrank ℝ L = k →
        Nonempty (CloudManifold k K ε cw ((L : Set H) ∩ closedBall 0 1) (L : Set H)
          (fun _ => 1) (fun _ => L)) := by
  obtain ⟨cw, hcw, δ₀, hδ₀, h⟩ := exists_cloudManifold.{u} k K 1 ε le_rfl hε hεsmall
  refine ⟨cw, hcw, fun H _ _ _ L hL => ?_⟩
  refine h H _ _ inter_subset_left
    ((isCompact_closedBall (0 : H) 1).totallyBounded.subset inter_subset_right) (fun _ => 1)
    (fun _ => L) (fun _ _ => hL) 1 1 δ₀ one_pos (fun _ _ => le_rfl) (fun _ _ => le_rfl) hδ₀
    le_rfl (fun _ _ _ _ _ => by norm_num) ?_
  intro x hx
  rw [affineSubspace_mk'_coe_of_mem L hx.1, hausdorffEDist_self]
  exact zero_le

theorem flat_zeroSet_subset {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {k K : ℕ} {ε cw : ℝ} (L : Submodule ℝ H)
    (O : CloudManifold k K ε cw ((L : Set H) ∩ closedBall 0 1) (L : Set H) (fun _ => 1)
      (fun _ => L)) : O.zeroSet ⊆ L :=
  O.zeroSet_subset_stageQ L (fun _ hx => hx.1) (fun _ _ => le_rfl)

end DifferentialGeometry.MetricGeometry
