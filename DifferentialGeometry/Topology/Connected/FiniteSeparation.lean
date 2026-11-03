module

public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Topology.Order.FiniteSeparation

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem exists_finite_regular_levels_separating_finite_set {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) {C : Set X} (hC : C.Finite) (hinj : InjOn f C) :
    ∃ L : Set ℝ, L.Finite ∧ (∀ t ∈ L, ∀ x ∈ C, f x ≠ t) ∧
      ∀ S : Set X, IsPreconnected S → Disjoint S (f ⁻¹' L) →
        (S ∩ C).Subsingleton := by
  obtain ⟨L, hL, hdisj, hbetween⟩ := hC.image f |>.exists_finite_disjoint_inter_Ioo_nonempty
  refine ⟨L, hL, ?_, ?_⟩
  · intro t ht x hx hxt
    exact disjoint_left.mp hdisj (mem_image_of_mem f hx) (hxt ▸ ht)
  · intro S hS havoid p hp q hq
    apply hinj hp.2 hq.2
    have horder : OrdConnected (f '' S) := (hS.image f hf.continuousOn).ordConnected
    have hnot (a : X) (ha : a ∈ S) (hac : a ∈ C)
        (b : X) (hb : b ∈ S) (hbc : b ∈ C) (hab : f a < f b) : False := by
      obtain ⟨t, htL, ht⟩ :=
        hbetween (f a) (mem_image_of_mem f hac) (f b) (mem_image_of_mem f hbc) hab
      have htimage : t ∈ f '' S :=
        horder.out (mem_image_of_mem f ha) (mem_image_of_mem f hb) ⟨ht.1.le, ht.2.le⟩
      obtain ⟨x, hx, hxt⟩ := htimage
      exact disjoint_left.mp havoid hx (show f x ∈ L by rw [hxt]; exact htL)
    rcases lt_trichotomy (f p) (f q) with hlt | heq | hgt
    · exact False.elim (hnot p hp.1 hp.2 q hq.1 hq.2 hlt)
    · exact heq
    · exact False.elim (hnot q hq.1 hq.2 p hp.1 hp.2 hgt)

end DifferentialGeometry.Topology
