module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialPhysicalPolicy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.StepRetention

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.Surgery
open Set Filter

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

private theorem preparedSpatialPhysicalQualityRequest_cofinal_C11HC
    (request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ) (rNext : ℕ → ℝ)
    (hCof : ∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
      let req := request Aact E rTerm qDeriv ρ
      req.1 ≤ (E + 1)⁻¹ ∧ E ≤ req.2.1 ∧ E ≤ (req.2.2.1 : ℝ))
    (hrNext : ∀ n, 0 < rNext n) :
    ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      D ≤ (preparedSpatialPhysicalQualityRequest request k (rNext k)).2.1 ∧
        (preparedSpatialPhysicalQualityRequest request k (rNext k)).1 ≤ ζ ∧
        m ≤ (preparedSpatialPhysicalQualityRequest request k (rNext k)).2.2.1 := by
  intro D ζ m hζ
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).eventually_ge_atTop
      (max (max D ζ⁻¹) (m : ℝ) ^ 2))
  refine ⟨k₀, fun k hk => ?_⟩
  have hX : max (max D ζ⁻¹) (m : ℝ) ≤ Real.sqrt ((3 : ℝ) ^ k) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (hk₀ k hk))
  have hDX : D ≤ Real.sqrt ((3 : ℝ) ^ k) :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hζX : ζ⁻¹ ≤ Real.sqrt ((3 : ℝ) ^ k) :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hmX : (m : ℝ) ≤ Real.sqrt ((3 : ℝ) ^ k) := (le_max_right _ _).trans hX
  have hr := hrNext k
  obtain ⟨hε, hD, hm⟩ := hCof
    (preparedSpatialPhysicalActionFactor (12 * (3 : ℝ) ^ k) * Real.sqrt (2 * (3 : ℝ) ^ k))
    (Real.sqrt ((3 : ℝ) ^ k)) (rNext k / 100) ((rNext k ^ 2)⁻¹) 1
    (Real.sqrt_nonneg _) (div_pos hr (by norm_num))
    (inv_pos.mpr (pow_pos hr 2)) zero_lt_one
  simp only [preparedSpatialPhysicalQualityRequest, ite_eq_left hr]
  refine ⟨hDX.trans hD, hε.trans ?_, Nat.cast_le.1 (hmX.trans hm)⟩
  exact (inv_le_comm₀
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one) hζ).2
    (hζX.trans (le_add_of_nonneg_right zero_le_one))

theorem hcof_of_cofinal_request {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (S : History.PreparedSpatialChain pBase C P g)
    (request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ) (rNext : ℕ → ℝ)
    (hCof : ∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
      let req := request Aact E rTerm qDeriv ρ
      req.1 ≤ (E + 1)⁻¹ ∧ E ≤ req.2.1 ∧ E ≤ (req.2.2.1 : ℝ))
    (hrNext : ∀ n, 0 < rNext n)
    (W : ∀ n, History.PreparedSpatial.PreparedSpatialStepRetention (S.state n) (S.state (n + 1)) (S.accuracy n)
      (1 / ((n : ℝ) + 2)) (preparedSpatialPhysicalQualityRequest request n (rNext n)).1
      (preparedSpatialPhysicalQualityRequest request n (rNext n)).2.1
      (preparedSpatialPhysicalQualityRequest request n (rNext n)).2.2.1) :
    ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      D ≤ (W k).fineParameters.modelRadius ∧ (W k).fineParameters.modelAccuracy ≤ ζ ∧
        m ≤ (W k).fineParameters.modelOrder := by
  intro D ζ m hζ
  obtain ⟨k₀, hk₀⟩ := preparedSpatialPhysicalQualityRequest_cofinal_C11HC
    request rNext hCof hrNext D ζ m hζ
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨hD, hε, hm⟩ := hk₀ k hk
  exact ⟨hD.trans (W k).fine_radius, (W k).fine_accuracy.trans hε,
    hm.trans (W k).fine_order⟩

end DifferentialGeometry.RicciFlow.LongTime
