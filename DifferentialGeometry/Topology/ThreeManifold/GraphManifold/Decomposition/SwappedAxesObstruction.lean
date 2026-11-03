module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.GlobalFaceFunctionsWithCorners
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Regression

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}}

theorem isEmpty_corner_compatibility_swap_axes {n : ℕ} {E : BoundaryTori W n} {Pr : PreparedGraphManifoldRows W E}
    {H : EdgeLayer W} {circ : CircleRegion W} {K : RimChartLayer W H circ}
    (L : CornerCompatibility Pr H circ K) (h : Fin H.handleCount) :
    IsEmpty (CornerCompatibility Pr H (swapAxesRegion circ) K.swap) := by
  refine ⟨fun L' => ?_⟩
  have hbox : ((1 : ℝ), (0 : ℝ)) ∈ rimBox 2 := by
    refine ⟨?_, ?_⟩ <;> norm_num [abs_lt]
  have hp : ((1 : Circle), ((1 : ℝ), (0 : ℝ))) ∈ (K.rimChart h false).source :=
    (K.rim_source h false).2 hbox
  have hp' : ((1 : Circle), ((0 : ℝ), (1 : ℝ))) ∈ (K.swap.rimChart h false).source :=
    (K.swap.rim_source h false).2 (swap_mem_rimBox_iff.1 hbox)
  obtain ⟨hx, h1⟩ := L.height_eq h false _ hp
  obtain ⟨hx', h2⟩ := L'.height_eq h false _ hp'
  have hscale := circ.cornerScale_pos (K.handleCorner h false)
  change Pr.rows.edge.height ⟨K.rimChart h false ((1 : Circle), ((1 : ℝ), (0 : ℝ))), hx'⟩ -
      Pr.rows.edge.level = circ.cornerScale (K.handleCorner h false) * 0 at h2
  rw [h1] at h2
  simp only [mul_one, mul_zero] at h2
  exact hscale.ne' h2

theorem swapped_axes_corner_compatibility_empty {n : ℕ} {E : BoundaryTori W n} {Pr : PreparedGraphManifoldRows W E}
    {H : EdgeLayer W} {circ : CircleRegion W} (K : RimChartLayer W H circ)
    (L : CornerCompatibility Pr H circ K) (h : Fin H.handleCount) (b : Bool)
    (V₀ : Set W.Carrier) (θ : Circle)
    (hv : ∀ {p}, p ∈ (K.rimChart h b).source → (K.rimChart h b p ∈ V₀ ↔ p.2.2 ≤ 0)) :
    (DryCircleLink Pr.rows.edge Pr.rows.circle circ →
        DryCircleLink Pr.rows.edge Pr.rows.circle (swapAxesRegion circ)) ∧
      Nonempty (RimChartLayer W H (swapAxesRegion circ)) ∧
      (¬ ∀ {p}, p ∈ (K.swap.rimChart h b).source → (K.swap.rimChart h b p ∈ V₀ ↔ p.2.2 ≤ 0)) ∧
      IsEmpty (CornerCompatibility Pr H (swapAxesRegion circ) K.swap) :=
  ⟨DryCircleLink.swapAxes, ⟨K.swap⟩, not_rimVertex_swap K h b V₀ θ hv,
    isEmpty_corner_compatibility_swap_axes L h⟩

theorem CornerCompatibility.dryCircleLink {n : ℕ} {E : BoundaryTori W n}
    {Pr : PreparedGraphManifoldRows W E} {H : EdgeLayer W} {circ : CircleRegion W}
    {K : RimChartLayer W H circ} (L : CornerCompatibility Pr H circ K) :
    DryCircleLink Pr.rows.edge Pr.rows.circle circ := by
  refine ⟨L.circleLink.region_eq, L.circleLink.ι, L.circleLink.ι_isOpenEmbedding,
    L.circleLink.proj_eq, fun k => ?_, fun c hc => ?_⟩
  · refine ⟨(L.endOfCorner k).1, (L.endOfCorner k).2, ?_⟩
    rw [L.corner_center k]
    exact Pr.rows.junctions.rim_fibre _ (Pr.rows.edge.frontier_cbase_subset (L.endOfCorner k).2)
  · let e : Pr.rows.edge.EdgeEnd := ⟨c, hc⟩
    refine ⟨L.endOfCorner.symm e, ?_⟩
    have he : (L.endOfCorner (L.endOfCorner.symm e)).1 = c := by
      rw [Equiv.apply_symm_apply]
    rw [L.corner_center, he]
    exact Pr.rows.junctions.rim_fibre c (Pr.rows.edge.frontier_cbase_subset hc)

theorem CornerCompatibility.dryCircleLink_swap {n : ℕ} {E : BoundaryTori W n}
    {Pr : PreparedGraphManifoldRows W E} {H : EdgeLayer W} {circ : CircleRegion W}
    {K : RimChartLayer W H circ} (L : CornerCompatibility Pr H circ K) :
    DryCircleLink Pr.rows.edge Pr.rows.circle (swapAxesRegion circ) :=
  L.dryCircleLink.swapAxes

theorem swapped_axes_corner_compatibility_empty_and_dryCircleLink {n : ℕ} {E : BoundaryTori W n} {Pr : PreparedGraphManifoldRows W E}
    {H : EdgeLayer W} {circ : CircleRegion W} (K : RimChartLayer W H circ)
    (L : CornerCompatibility Pr H circ K) (h : Fin H.handleCount) (b : Bool)
    (V₀ : Set W.Carrier) (θ : Circle)
    (hv : ∀ {p}, p ∈ (K.rimChart h b).source → (K.rimChart h b p ∈ V₀ ↔ p.2.2 ≤ 0)) :
    DryCircleLink Pr.rows.edge Pr.rows.circle circ ∧
      DryCircleLink Pr.rows.edge Pr.rows.circle (swapAxesRegion circ) ∧
      Nonempty (RimChartLayer W H (swapAxesRegion circ)) ∧
      (¬ ∀ {p}, p ∈ (K.swap.rimChart h b).source → (K.swap.rimChart h b p ∈ V₀ ↔ p.2.2 ≤ 0)) ∧
      IsEmpty (CornerCompatibility Pr H (swapAxesRegion circ) K.swap) := by
  obtain ⟨h1, h2, h3, h4⟩ := swapped_axes_corner_compatibility_empty K L h b V₀ θ hv
  exact ⟨L.dryCircleLink, h1 L.dryCircleLink, h2, h3, h4⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
