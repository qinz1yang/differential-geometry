module

public import DifferentialGeometry.Topology.PiecewiseLinear.NestedJordanCurves

@[expose] public section

open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.Topology

theorem exists_jordan_curve_inside_of_isCompact_of_isOpen_sdiff (curves : Finset (Set Schoenflies.Plane))
    (hcurves : ∀ γ ∈ curves, Schoenflies.IsJordanCurve γ)
    (hdisj : ∀ γ ∈ curves, ∀ γ' ∈ curves, γ ≠ γ' → Disjoint γ γ') {C : Set Schoenflies.Plane}
    (hC : IsCompact C) (hopen : IsOpen (C \ ⋃ γ ∈ curves, γ))
    {c : Schoenflies.Plane} (hc : c ∈ C) (hc_curves : ∀ γ ∈ curves, c ∉ γ) :
    ∃ γ ∈ curves, c ∈ Schoenflies.inside γ := by
  classical
  have hcU : c ∉ ⋃ γ ∈ curves, γ := by
    simp only [mem_iUnion, not_exists]
    exact fun γ hγ => hc_curves γ hγ
  have hkey : ∀ A : Set Schoenflies.Plane, IsPreconnected A → Disjoint A (⋃ γ ∈ curves, γ) →
      c ∈ A → A ⊆ C := by
    intro A hA hAU hcA
    have hsub := hA.subset_left_of_subset_union hopen hC.isClosed.isOpen_compl
      (Set.disjoint_left.mpr fun z hz hz' => hz' hz.1)
      (fun z hz => by
        by_cases hzC : z ∈ C
        · exact Or.inl ⟨hzC, Set.disjoint_left.mp hAU hz⟩
        · exact Or.inr hzC)
      ⟨c, hcA, hc, hcU⟩
    exact hsub.trans sdiff_subset
  by_contra hnone
  push Not at hnone
  have hA := isPreconnected_compl_union_iUnion_closure_inside curves hcurves hdisj isClosed_empty
    (by rw [compl_empty]; exact isPreconnected_univ) (fun γ _ => Set.empty_disjoint _)
  rw [empty_union] at hA
  have hcA : c ∈ (⋃ γ ∈ curves, closure (Schoenflies.inside γ))ᶜ := by
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    intro γ hγ hcγ
    rw [closure_inside_eq_union (hcurves γ hγ)] at hcγ
    rcases hcγ with h | h
    · exact hnone γ hγ h
    · exact hc_curves γ hγ h
  have hAU : Disjoint (⋃ γ ∈ curves, closure (Schoenflies.inside γ))ᶜ (⋃ γ ∈ curves, γ) := by
    rw [Set.disjoint_compl_left_iff_subset]
    exact iUnion₂_mono fun γ hγ => by
      rw [closure_inside_eq_union (hcurves γ hγ)]
      exact subset_union_right
  have hsub := hkey _ hA hAU hcA
  have hcpt : IsCompact (C ∪ ⋃ γ ∈ curves, closure (Schoenflies.inside γ)) :=
    hC.union (curves.isCompact_biUnion fun γ hγ =>
      (Schoenflies.jordan_curve_theorem (hcurves γ hγ)).isBounded_inside.isCompact_closure)
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).mp hcpt.ne_univ
  exact hz (Or.inl (hsub fun hz' => hz (Or.inr hz')))

end DifferentialGeometry.Topology
