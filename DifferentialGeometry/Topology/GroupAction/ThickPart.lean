module

public import Mathlib.Topology.MetricSpace.IsometricSMul
public import DifferentialGeometry.Geometry.Metric.Isometry.Topology
public import DifferentialGeometry.Topology.GroupAction.CompactLifting

@[expose] public section

namespace DifferentialGeometry.GroupAction

open Filter

theorem not_isCompact_thickPart_of_invariant_tendsto {X : Type*} [MetricSpace X] [WeaklyLocallyCompactSpace X]
    (Γ : Subgroup (X ≃ᵢ X)) (δ : ℝ) (F : X → ℝ) (hF : Continuous F)
    (hinv : ∀ (γ : Γ) (x : X), F ((γ : X ≃ᵢ X) x) = F x)
    (c : ℝ → X) (hc : Tendsto (F ∘ c) atTop atTop)
    (hthick : ∀ᶠ t in atTop, ∀ γ : Γ, γ ≠ 1 →
      δ ≤ dist (c t) ((γ : X ≃ᵢ X) (c t))) :
    ¬ IsCompact ((Quotient.mk (MulAction.orbitRel Γ X)) ''
      {x : X | ∀ γ : Γ, γ ≠ 1 → δ ≤ dist x ((γ : X ≃ᵢ X) x)}) := by
  intro hcompact
  obtain ⟨S, hS, hrep⟩ := MulAction.exists_compact_representatives hcompact
  obtain ⟨R, hR⟩ := hS.bddAbove_image hF.continuousOn
  obtain ⟨t, htlarge, htthick⟩ :=
    ((hc.eventually (Filter.eventually_gt_atTop R)).and hthick).exists
  obtain ⟨γ, hγ⟩ := hrep (c t) ⟨c t, htthick, rfl⟩
  have hbound : F ((γ : X ≃ᵢ X) (c t)) ≤ R := hR ⟨γ • c t, hγ, rfl⟩
  rw [hinv] at hbound
  exact (not_lt_of_ge hbound) htlarge

end DifferentialGeometry.GroupAction
