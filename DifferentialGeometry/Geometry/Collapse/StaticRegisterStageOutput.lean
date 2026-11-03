module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterSharedModulus
public import DifferentialGeometry.Geometry.Fibration.SelectionMeanBounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

theorem earlyDataShared_stageOutput {K : ℕ} (st : ClosedStage (earlyDataShared K))
    (j : Fin 3) :
    ∃ cw : ℝ, 0 ≤ cw ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
        (S T : Set H), S ⊆ T → TotallyBounded S →
        ∀ (r : H → ℝ) (P : H → Submodule ℝ H),
        (∀ x ∈ S, Module.finrank ℝ (P x) = gafStageDim j) →
        ∀ rmin R : ℝ, 0 < rmin → (∀ x ∈ S, rmin ≤ r x) → (∀ x ∈ S, r x ≤ R) →
        (∀ x ∈ T, ∀ y ∈ T,
          dist y x ≤ 128 * ((earlyDataShared K).Ξ j (st.Γ j))⁻¹ * max (r y) (r x) →
          r x / (5 / 3) ≤ r y ∧ r y ≤ (5 / 3) * r x) →
        (∀ x ∈ S, hausdorffEDist (T ∩ ball x (r x / st.Γ j))
          ((AffineSubspace.mk' x (P x) : Set H) ∩ ball x (r x / st.Γ j)) ≤
            ENNReal.ofReal (st.Γ j * r x)) →
        Nonempty (CloudManifold (gafStageDim j) K ((earlyDataShared K).Ξ j (st.Γ j)) cw
          S T r P) :=
  exists_stage_output_of_modulus (Ξ := (earlyDataShared K).Ξ j) (st.Γ_pos j)
    (modulusShared_smoothing_modulus_at K j (st.Γ_pos j) (st.Γ_lt_sharedRange j))
    (earlyDataShared_stage_mean st j).1

end DifferentialGeometry.Geometry.Collapse
