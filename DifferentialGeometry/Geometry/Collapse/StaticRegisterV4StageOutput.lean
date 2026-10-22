import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4Provenance
import DifferentialGeometry.Geometry.Fibration.ActualCfs15StageOutputMean

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

theorem earlyDataSharedV4_stageOutput_C15 {K : ℕ} (st : ClosedStage (earlyDataSharedV4 K))
    (j : Fin 3) :
    ∃ cw : ℝ, 0 ≤ cw ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
        (S T : Set H), S ⊆ T → TotallyBounded S →
        ∀ (r : H → ℝ) (P : H → Submodule ℝ H),
        (∀ x ∈ S, Module.finrank ℝ (P x) = gafStageDim j) →
        ∀ rmin R : ℝ, 0 < rmin → (∀ x ∈ S, rmin ≤ r x) → (∀ x ∈ S, r x ≤ R) →
        (∀ x ∈ T, ∀ y ∈ T,
          dist y x ≤ 128 * ((earlyDataSharedV4 K).Ξ j (st.Γ j))⁻¹ * max (r y) (r x) →
          r x / (5 / 3) ≤ r y ∧ r y ≤ (5 / 3) * r x) →
        (∀ x ∈ S, hausdorffEDist (T ∩ ball x (r x / st.Γ j))
          ((AffineSubspace.mk' x (P x) : Set H) ∩ ball x (r x / st.Γ j)) ≤
            ENNReal.ofReal (st.Γ j * r x)) →
        Nonempty (Cfs15StageOutput (gafStageDim j) K ((earlyDataSharedV4 K).Ξ j (st.Γ j)) cw
          S T r P) :=
  cfs15StageOutput_of_modulusAtV2_C15 (Ξ := (earlyDataSharedV4 K).Ξ j) (st.Γ_pos j)
    (modulusSharedV4_atV2_VAL6 K j (st.Γ_pos j) (st.Γ_lt_sharedRange_VAL6 j))
    (earlyDataSharedV4_stage_mean_VAL6 st j).1

end DifferentialGeometry.Geometry.Collapse
