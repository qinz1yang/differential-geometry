module

public import DifferentialGeometry.Geometry.Metric.CloudManifoldLocality
public import DifferentialGeometry.Analysis.Calculus.AdjustmentFactorization

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.MetricGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace CloudManifold

variable {k Kj : ℕ} {ε cw : ℝ} {S T : Set H} {r : H → ℝ} {P : H → Submodule ℝ H}

theorem kernel (O : CloudManifold k Kj ε cw S T r P) (Q : Submodule ℝ H)
    (J : H →L[ℝ] F) (hJQ : ∀ w, J w = 0 → J (Q.starProjection w) = 0) {x : H} (hx : x ∈ S)
    (hZL : ∀ i ∈ O.I, (closedBall i (80 * ε⁻¹ * r i) ∩ ball x (8 * ε⁻¹ * r x)).Nonempty →
      J i = 0 ∧ P i ≤ LinearMap.ker (J : H →ₗ[ℝ] F)) :
    (∀ z ∈ ball x (8 * ε⁻¹ * r x), J (cloudSpectralSection ε r P O.hI z) = J z) ∧
    (∀ w ∈ O.zeroSet ∩ ball x (3 * ε⁻¹ * r x), J w = 0) ∧
    (∀ z ∈ ball x (r x), J (Q.starProjection (O.ambient z)) = 0) ∧
    ∀ (ψ : H → ℝ) (z : H), Q.starProjection z ∈ ball x (r x) → J z = 0 →
      J (adjustmentMap Q (fun y => Q.starProjection (O.ambient y)) ψ z) = 0 := by
  obtain ⟨h1, h2, h3, -, -⟩ := O.linear_kernel hx J hZL
  have h38 : 3 * ε⁻¹ * r x ≤ 8 * ε⁻¹ * r x :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 8)
        (inv_nonneg.mpr (le_of_lt O.eps_pos)))
      (le_of_lt (O.radius_pos x hx))
  have hP : ∀ z ∈ ball x (r x), J (Q.starProjection (O.ambient z)) = 0 :=
    fun z hz => hJQ _ (h3 z hz)
  refine ⟨h1, fun w hw => h2 ⟨hw.1, _root_.Metric.ball_subset_ball h38 hw.2⟩, hP, fun ψ z hz hJz => ?_⟩
  rw [adjustmentMap_apply, map_add, map_smul, map_sub, hP _ hz, hJQ z hJz, hJz]
  simp

end CloudManifold

end DifferentialGeometry.MetricGeometry
