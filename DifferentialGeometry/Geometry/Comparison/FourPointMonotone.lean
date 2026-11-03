module

public import DifferentialGeometry.Geometry.Comparison.ModelAngleMonotone

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem fourPointComparison.of_le {X : Type*} [MetricSpace X] {κ κ' : ℝ} {s : Set X}
    (h : fourPointComparison κ s) (hκ : 0 ≤ κ) (hκκ' : κ ≤ κ') :
    fourPointComparison κ' s := by
  intro x hx a ha b hb c hc hax hbx hcx
  have hangle (u v : X) (hu : u ≠ x) (hv : v ≠ x) :
      comparisonAngleNegCurvature κ' (dist x u) (dist x v) (dist u v) ≤
        comparisonAngleNegCurvature κ (dist x u) (dist x v) (dist u v) :=
    comparisonAngleNegCurvature_le_of_le hκ hκκ' (dist_pos.mpr hu.symm) (dist_pos.mpr hv.symm)
  have hh := h x hx a ha b hb c hc hax hbx hcx
  linarith [hangle a b hax hbx, hangle b c hbx hcx, hangle c a hcx hax]

theorem fourPointComparison.local_of_le {X : Type*} [MetricSpace X] {κ κ' : ℝ} {U : Set X}
    (h : ∀ z ∈ U, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ z ∈ Ω)
    (hκ : 0 ≤ κ) (hκκ' : κ ≤ κ') :
    ∀ z ∈ U, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ' Ω ∧ z ∈ Ω := by
  intro z hz
  obtain ⟨Ω, hΩ, hcomp, hzΩ⟩ := h z hz
  exact ⟨Ω, hΩ, hcomp.of_le hκ hκκ', hzΩ⟩

theorem fourPointComparison.forall_ge {X : Type*} [MetricSpace X] {κ : ℝ} {s : Set X}
    (h : fourPointComparison κ s) (hκ : 0 ≤ κ) :
    ∀ K : ℝ, κ ≤ K → fourPointComparison K s :=
  fun _ hK => h.of_le hκ hK

end DifferentialGeometry.Geometry.Comparison.Toponogov
