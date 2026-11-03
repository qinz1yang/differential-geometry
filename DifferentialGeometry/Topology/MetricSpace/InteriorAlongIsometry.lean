module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Order.CompleteLatticeIntervals
public import DifferentialGeometry.Topology.Connected.Frontier

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem mem_interior_of_isometry_of_frontier_subset_closedBall
    {X : Type*} [MetricSpace X] {U : Set X} {a b c R : ℝ}
    (hab : a < b) (hbc : b ≤ c) {γ : C(Icc a c, X)} (hγ : Isometry γ)
    (hfront : frontier U ⊆ Metric.closedBall (γ ⟨a, ⟨le_rfl, hab.le.trans hbc⟩⟩) R)
    (hR : R < b - a)
    (hstart : γ ⟨b, ⟨hab.le, hbc⟩⟩ ∈ interior U) :
    ∀ v : Icc a c, b ≤ v → γ v ∈ interior U := by
  intro v hv
  have : Fact (a ≤ c) := ⟨hab.le.trans hbc⟩
  let b' : Icc a c := ⟨b, ⟨hab.le, hbc⟩⟩
  have hnotmem : ∀ w : Icc a c, b ≤ w → γ w ∉ frontier U := by
    intro w hw hwfront
    have hdist := hfront hwfront
    rw [Metric.mem_closedBall, hγ.dist_eq, Subtype.dist_eq, Real.dist_eq] at hdist
    have hwsub : 0 ≤ (w : ℝ) - a := sub_nonneg.mpr (hab.le.trans hw)
    rw [abs_of_nonneg hwsub] at hdist
    have hbw : b - a ≤ (w : ℝ) - a := sub_le_sub_right hw a
    linarith
  have hI : IsPreconnected (γ '' Icc b' v) :=
    (isPreconnected_Icc (a := b') (b := v)).image γ hγ.continuous.continuousOn
  have hdisj : Disjoint (γ '' Icc b' v) (frontier U) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨w, hw, rfl⟩ hx
    exact hnotmem w hw.1 hx
  have hmeet : (γ '' Icc b' v ∩ interior U).Nonempty := by
    refine ⟨γ b', ?_, ?_⟩
    · exact ⟨b', ⟨le_rfl, hv⟩, rfl⟩
    · simpa using hstart
  have hsub := subset_interior_of_isPreconnected_of_disjoint_frontier hI hdisj hmeet
  exact hsub ⟨v, ⟨hv, le_rfl⟩, rfl⟩

end DifferentialGeometry.Topology
