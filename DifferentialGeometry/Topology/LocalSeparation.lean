module

public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology

theorem side_of_frontier_of_isHomeomorphOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X U : Set E} {x : E} {φ : E → ℝ × ℝ × ℝ} {ρ : ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hbij : BijOn φ U (Metric.ball 0 ρ))
    (hinv : ContinuousOn (Function.invFunOn φ U) (Metric.ball 0 ρ))
    (hφx : φ x = 0) (hBU : ∀ y ∈ U, y ∈ frontier X ↔ (φ y).2.1 = 0)
    (hXc : IsClosed X) (hX : x ∈ closure (interior X)) :
    (∀ y ∈ U, y ∈ X ↔ 0 ≤ (φ y).2.1) ∨ ∀ y ∈ U, y ∈ X ↔ (φ y).2.1 ≤ 0 := by
  let ψ := Function.invFunOn φ U
  have hψU : ∀ z ∈ Metric.ball (0 : ℝ × ℝ × ℝ) ρ, ψ z ∈ U ∧ φ (ψ z) = z := fun z hz =>
    ⟨hbij.surjOn.mapsTo_invFunOn hz, hbij.invOn_invFunOn.2 hz⟩
  let Dp : Set (ℝ × ℝ × ℝ) := Metric.ball 0 ρ ∩ {z | 0 < z.2.1}
  let Dm : Set (ℝ × ℝ × ℝ) := Metric.ball 0 ρ ∩ {z | z.2.1 < 0}
  have hDp : IsPreconnected Dp := ((convex_ball (0 : ℝ × ℝ × ℝ) ρ).inter
    (convex_halfSpace_gt (f := fun z : ℝ × ℝ × ℝ => z.2.1)
      ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).isLinear 0)).isPreconnected
  have hDm : IsPreconnected Dm := ((convex_ball (0 : ℝ × ℝ × ℝ) ρ).inter
    (convex_halfSpace_lt (f := fun z : ℝ × ℝ × ℝ => z.2.1)
      ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).isLinear 0)).isPreconnected
  have hcov (D' : Set (ℝ × ℝ × ℝ)) (hD' : D' ⊆ Metric.ball 0 ρ)
      (hne : ∀ z ∈ D', z.2.1 ≠ 0) : ψ '' D' ⊆ interior X ∪ Xᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hzU, hφz⟩ := hψU z (hD' hz)
    have hnot : ψ z ∉ frontier X := fun hfr => hne z hz (hφz ▸ (hBU _ hzU).mp hfr)
    by_cases hzX : ψ z ∈ X
    · exact Or.inl ((mem_interior_iff_notMem_frontier hzX).mpr hnot)
    · exact Or.inr hzX
  have hsplit (D' : Set (ℝ × ℝ × ℝ)) (hpc : IsPreconnected D') (hD' : D' ⊆ Metric.ball 0 ρ)
      (hne : ∀ z ∈ D', z.2.1 ≠ 0) : ψ '' D' ⊆ interior X ∨ ψ '' D' ⊆ Xᶜ :=
    (hpc.image ψ (hinv.mono hD')).subset_or_subset isOpen_interior hXc.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) (hcov D' hD' hne)
  have hmemp {y : E} (hy : y ∈ U) (hpos : 0 < (φ y).2.1) : y ∈ ψ '' Dp :=
    ⟨φ y, ⟨hbij.mapsTo hy, hpos⟩, hbij.invOn_invFunOn.1 hy⟩
  have hmemm {y : E} (hy : y ∈ U) (hneg : (φ y).2.1 < 0) : y ∈ ψ '' Dm :=
    ⟨φ y, ⟨hbij.mapsTo hy, hneg⟩, hbij.invOn_invFunOn.1 hy⟩
  have hfrX : ∀ y ∈ U, (φ y).2.1 = 0 → y ∈ X := fun y hy h0 =>
    hXc.closure_subset (frontier_subset_closure ((hBU y hy).mpr h0))
  have hxfr : x ∈ frontier X := (hBU x hxU).mpr (by simp [hφx])
  have hnotboth : ¬ (ψ '' Dp ⊆ interior X ∧ ψ '' Dm ⊆ interior X) := by
    rintro ⟨hp, hm⟩
    have hUX : U ⊆ X := by
      intro y hy
      rcases lt_trichotomy (φ y).2.1 0 with hneg | h0 | hpos
      · exact interior_subset (hm (hmemm hy hneg))
      · exact hfrX y hy h0
      · exact interior_subset (hp (hmemp hy hpos))
    exact hxfr.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hU.mem_nhds hxU) hUX))
  have hnotnone : ¬ (ψ '' Dp ⊆ Xᶜ ∧ ψ '' Dm ⊆ Xᶜ) := by
    rintro ⟨hp, hm⟩
    obtain ⟨y, hyU, hyint⟩ := mem_closure_iff_nhds.mp hX U (hU.mem_nhds hxU)
    have hyfr : y ∉ frontier X := fun hfr => hfr.2 hyint
    have hy0 : (φ y).2.1 ≠ 0 := fun h0 => hyfr ((hBU y hyU).mpr h0)
    rcases lt_or_gt_of_ne hy0 with hneg | hpos
    · exact hm (hmemm hyU hneg) (interior_subset hyint)
    · exact hp (hmemp hyU hpos) (interior_subset hyint)
  have hne_p : ∀ z ∈ Dp, z.2.1 ≠ 0 := fun z hz => hz.2.ne'
  have hne_m : ∀ z ∈ Dm, z.2.1 ≠ 0 := fun z hz => hz.2.ne
  rcases hsplit Dp hDp inter_subset_left hne_p with hp | hp <;>
    rcases hsplit Dm hDm inter_subset_left hne_m with hm | hm
  · exact (hnotboth ⟨hp, hm⟩).elim
  · left
    intro y hy
    constructor
    · intro hyX
      by_contra hneg
      exact hm (hmemm hy (not_le.mp hneg)) hyX
    · intro hnn
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · exact hfrX y hy h0.symm
      · exact interior_subset (hp (hmemp hy hpos))
  · right
    intro y hy
    constructor
    · intro hyX
      by_contra hpos
      exact hp (hmemp hy (not_le.mp hpos)) hyX
    · intro hnp
      rcases eq_or_lt_of_le hnp with h0 | hneg
      · exact hfrX y hy h0
      · exact interior_subset (hm (hmemm hy hneg))
  · exact (hnotnone ⟨hp, hm⟩).elim

end DifferentialGeometry.Topology
