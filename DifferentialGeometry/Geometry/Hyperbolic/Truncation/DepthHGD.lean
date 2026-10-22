import DifferentialGeometry.Geometry.Hyperbolic.Truncation.DepthTowerGlobalHGD
import DifferentialGeometry.Geometry.Hyperbolic.TruncationEnds

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open Set MeasureTheory Filter DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Hyperbolic

universe u

theorem range_inclusion_eq_of_compl_tail_HGD {H : FiniteVolumeHyperbolicModel.{u}}
    (Tr₀ Tr : HyperbolicTruncation H) {S : ℝ} (hS : 0 ≤ S)
    (h : (range Tr.inclusion)ᶜ =
      ⋃ i, Tr₀.cuspMap i '' {p : CuspHalfSpace | S < p.2.val 0}) :
    range Tr.inclusion =
      range Tr₀.inclusion ∪ ⋃ i, Tr₀.cuspMap i '' {p : CuspHalfSpace | p.2.val 0 ≤ S} := by
  rw [← compl_compl (range Tr.inclusion), h]
  ext x
  simp only [mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq, mem_union, not_exists, not_and]
  constructor
  · intro hx
    have hx' : x ∈ range Tr₀.inclusion ∪ ⋃ i, range (Tr₀.cuspMap i) := by
      rw [Tr₀.exhausts]
      exact mem_univ x
    rcases hx' with hcore | hcusp
    · exact Or.inl hcore
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.mp hcusp
      exact Or.inr ⟨i, p, not_lt.mp (fun hp => hx i p hp rfl), rfl⟩
  · rintro (hcore | ⟨i, p, hp, rfl⟩) j q hq hqx
    · have hint : x ∈ range Tr₀.inclusion ∩ range (Tr₀.cuspMap j) :=
        ⟨hcore, ⟨q, hqx⟩⟩
      rw [Tr₀.intersection j] at hint
      obtain ⟨t, ht⟩ := hint
      have heq := (Tr₀.cuspEmbedding j).isEmbedding.injective (ht.trans hqx.symm)
      have hz : q.2.val 0 = 0 := by
        rw [← heq]
        rfl
      linarith
    · have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (Tr₀.cusp_disjoint hne) ⟨p, rfl⟩ ⟨q, hqx⟩
      subst hij
      have hpq := (Tr₀.cuspEmbedding i).isEmbedding.injective hqx
      subst hpq
      linarith

theorem exists_truncation_depth_HGD (H : FiniteVolumeHyperbolicModel.{u}) :
    ∃ Tr₀ : HyperbolicTruncation H, ∀ S : ℝ, 0 ≤ S → ∃ Tr : HyperbolicTruncation H,
      Tr.count = Tr₀.count ∧
      (range Tr.inclusion)ᶜ = ⋃ i, Tr₀.cuspMap i '' {p : CuspHalfSpace | S < p.2.val 0} ∧
      range Tr.inclusion =
        range Tr₀.inclusion ∪ ⋃ i, Tr₀.cuspMap i '' {p : CuspHalfSpace | p.2.val 0 ≤ S} := by
  obtain ⟨Tr₀, hT⟩ := exists_depth_tower_HGD H
  refine ⟨Tr₀, fun S hS => ?_⟩
  obtain ⟨Tr, hTr⟩ := hT S hS
  refine ⟨Tr, ?_, hTr, range_inclusion_eq_of_compl_tail_HGD Tr₀ Tr hS hTr⟩
  have h := Tr.endCount_eq_count.symm.trans Tr₀.endCount_eq_count
  exact_mod_cast h

end DifferentialGeometry.Geometry.Hyperbolic
