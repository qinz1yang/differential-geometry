module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellCapDeletion

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem invFunOn_image_polyhedralSpheres
    {M ι : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) {A B : Set M} (hAP : A ⊆ u '' P)
    {Γ : ι → Set M} (hΓ : ∀ i, IsPolyhedralSphere (n := 3) 1 (Γ i))
    (hdis : Pairwise fun i j => Disjoint (Γ i) (Γ j)) (hfull : A ∩ B = ⋃ i, Γ i) :
    (∀ i, IsPLSphere 1 (Function.invFunOn u P '' Γ i)) ∧
      (Pairwise fun i j => Disjoint (Function.invFunOn u P '' Γ i)
        (Function.invFunOn u P '' Γ j)) ∧
      (P ∩ u ⁻¹' B) ∩ (Function.invFunOn u P '' A) =
        ⋃ i, Function.invFunOn u P '' Γ i := by
  let τ := Function.invFunOn u P
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hτmap : MapsTo τ (u '' P) P := hu.injOn.bijOn_image.surjOn.mapsTo_invFunOn
  have hΓP (i : ι) : Γ i ⊆ u '' P :=
    (subset_iUnion Γ i).trans (hfull.symm.subset.trans (inter_subset_left.trans hAP))
  refine ⟨fun i => hu.isPLSphere_invFunOn_image (hΓ i) (hΓP i), ?_, ?_⟩
  · intro i j hij
    refine disjoint_left.mpr ?_
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have heq : y = x := (hright (hΓP j hy)).symm.trans
      ((congrArg u hyx).trans (hright (hΓP i hx)))
    exact disjoint_left.mp (hdis hij) hx (heq ▸ hy)
  · change (P ∩ u ⁻¹' B) ∩ (τ '' A) = ⋃ i, τ '' Γ i
    rw [← image_iUnion, ← hfull]
    ext x
    constructor
    · rintro ⟨⟨hxP, hxB⟩, a, ha, hax⟩
      have hxa : u x = a := hax ▸ hright (hAP ha)
      exact ⟨a, ⟨ha, hxa ▸ hxB⟩, hax⟩
    · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
      refine ⟨⟨hτmap (hAP ha), ?_⟩, a, ha, rfl⟩
      change u (τ a) ∈ B
      rw [hright (hAP ha)]
      exact hb

end DifferentialGeometry.Topology.PiecewiseLinear
