import DifferentialGeometry.Topology.PiecewiseLinear.DiskCrosscut
import DifferentialGeometry.Topology.PiecewiseLinear.CrosscutExitSides
import DifferentialGeometry.Topology.PiecewiseLinear.PlanarCrosscuts

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem IsPLHomeomorphOn.image_Ioo_subset_interior_of_boundary_inter
    {γ : ℝ → E2} {J N : Set E2} (hγ : IsPLHomeomorphOn γ (Icc 0 1) J)
    (hJN : J ⊆ N) (hends : J ∩ frontier N = {γ 0, γ 1}) :
    γ '' Ioo 0 1 ⊆ interior N := by
  rintro _ ⟨s, hs, rfl⟩
  have hsJ := hγ.bijOn.mapsTo ⟨hs.1.le, hs.2.le⟩
  apply (mem_interior_iff_notMem_frontier (hJN hsJ)).mpr
  intro hsN
  rcases hends.subset ⟨hsJ, hsN⟩ with h | h
  · have := hγ.bijOn.injOn ⟨hs.1.le, hs.2.le⟩ (by norm_num : (0 : ℝ) ∈ Icc 0 1) h
    exact hs.1.ne' this
  · have := hγ.bijOn.injOn ⟨hs.1.le, hs.2.le⟩ (by norm_num : (1 : ℝ) ∈ Icc 0 1) h
    exact hs.2.ne this

theorem exists_bigon_side_disk_of_two_crossing_charts
    {N J L : Set E2} (hN : IsPLBall 2 N) {γ δ : ℝ → E2}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) J) (hJN : J ⊆ N)
    (hJends : J ∩ frontier N = {γ 0, γ 1})
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) L) (hLN : L ⊆ N)
    (hLends : L ∩ frontier N = {δ 0, δ 1})
    (t : Fin 2 → ℝ) (h₀ : 0 < t 0) (h₀₁ : t 0 < t 1) (h₁ : t 1 < 1)
    (htrace : J ∩ L = {γ (t 0), γ (t 1)})
    (e : Fin 2 → OpenPartialHomeomorph (ℝ × ℝ) E2) (ε : Fin 2 → ℝ)
    (hε : ∀ i, 0 < ε i)
    (hsource : ∀ i, Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i) ⊆ (e i).source)
    (hcenter : ∀ i, e i (0, 0) = γ (t i))
    (hcurve : ∀ i, ∀ p ∈ Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i),
      e i p ∈ L ↔ p.2 = 0)
    (haxis : ∀ i, ∀ s ∈ Ioo (-ε i) (ε i), e i (0, s) ∈ J) :
    ∃ A : Set E2, IsPLBall 2 A ∧ A ⊆ N ∧
      A ∩ (L ∪ frontier N) ⊆ frontier A ∧
      γ 0 ∈ frontier A ∧ γ 1 ∈ frontier A ∧ γ 0 ∉ L ∧ γ 1 ∉ L := by
  have ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1 := by
    intro i
    fin_cases i
    · exact ⟨h₀, h₀₁.trans h₁⟩
    · exact ⟨h₀.trans h₀₁, h₁⟩
  exact exists_isPLBall_side_of_two_crossing_crosscuts hN hγ hδ hJN hLN hJends hLends
    t ht h₀₁.ne htrace e ε hε hsource hcenter hcurve haxis

end DifferentialGeometry.Topology.PiecewiseLinear
