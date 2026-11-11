module

public import DifferentialGeometry.Analysis.InnerProductSpace.DirectionalComparison
public import DifferentialGeometry.Analysis.InnerProductSpace.DirectionalSaturation
public import DifferentialGeometry.Geometry.Metric.SupportComparisonLists

@[expose] public section

set_option autoImplicit false
open Metric

namespace DifferentialGeometry.Geometry.Collapse

theorem slim_comparison_list_bounds {X : Type*} [PseudoMetricSpace X] {ρ : X → ℝ}
    {Λ : NNReal} (hρ : LipschitzWith Λ ρ) {p z : X} (hp : 0 < ρ p) (hz : 0 < ρ z) {L : ℝ}
    (hL : 0 ≤ L) (hΛ : L * Λ < 1 / 100000)
    (hmeet : (closedBall z (95 / 100 * L * ρ z) ∩ ball p (95 / 100 * L * ρ p)).Nonempty) :
    99 / 100 < ρ z / ρ p ∧ ρ z / ρ p < 101 / 100 ∧ dist p z < 2 * L * ρ p := by
  have hb : 250 * ((Λ : ℝ) * (95 / 100 * L)) ≤ 1 := by nlinarith
  obtain ⟨h1, h2, h3, -⟩ := DifferentialGeometry.MetricGeometry.support_meeting_sharp_bounds hρ hp hz
    (by positivity) (by positivity) hb hb hmeet
  refine ⟨h1, h2, h3.trans_le ?_⟩
  have := mul_nonneg hL hp.le
  nlinarith

private theorem sqrt_sq_add_sq_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Real.sqrt (A ^ 2 + B ^ 2) ≤ A + B := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

theorem slim_plateau_inside_comparison_ball {Δ : ℝ} (hΔ : 0 < Δ) :
    Real.sqrt ((8 * (100000 * Δ) + Δ / 100) ^ 2 + (1000 * Δ) ^ 2) + Δ / 100 <
      81 / 100 * (1000000 * Δ) := by
  have := sqrt_sq_add_sq_le (A := 8 * (100000 * Δ) + Δ / 100) (B := 1000 * Δ)
    (by positivity) (by positivity)
  linarith

theorem slim_model_support_inside {Δ : ℝ} (hΔ : 1 ≤ Δ) :
    Real.sqrt ((9 * (100000 * Δ) + 1) ^ 2 + (1000 * Δ) ^ 2) + Δ / 100 <
      91 / 100 * (1000000 * Δ) := by
  have := sqrt_sq_add_sq_le (A := 9 * (100000 * Δ) + 1) (B := 1000 * Δ)
    (by positivity) (by positivity)
  linarith

theorem slim_value_comparison {s v E θ : ℝ} (hs : s < 101 / 100) (hv0 : 0 ≤ v)
    (hv : v < θ / 100) (hE : E < θ / 100) : s * v + E + v < θ := by
  have h := mul_le_mul_of_nonneg_right hs.le hv0
  nlinarith

theorem slim_derivative_comparison {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f g : StrongDual ℝ E) {θ σ δ e L : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hσ0 : 0 ≤ σ) (hσ : σ < θ ^ 2 / 10 ^ 6) (hδ0 : 0 ≤ δ) (hδ : δ < θ ^ 2 / 10 ^ 6)
    (he0 : 0 ≤ e) (he : e < θ ^ 2 / 10 ^ 6) (hL : 1 ≤ L)
    (hf : ‖f‖ ≤ 1 + σ) (hg : ‖g‖ ≤ 1 + σ) (w : E) (hw : ‖w‖ = 1)
    (hfw : 1 - (σ + (3 * δ + 2 * e) / (10 * L - 2 * δ)) ≤ f w)
    (hgw : 1 - (σ + (3 * δ + 2 * e) / (10 * L - 2 * δ)) ≤ g w) : ‖f - g‖ < θ := by
  set ε := σ + (3 * δ + 2 * e) / (10 * L - 2 * δ) with hεdef
  have hθ2 : θ ^ 2 < 1 := by nlinarith
  have hden : 9 < 10 * L - 2 * δ := by nlinarith
  have hfrac0 : 0 ≤ (3 * δ + 2 * e) / (10 * L - 2 * δ) := by positivity
  have hfrac : (3 * δ + 2 * e) / (10 * L - 2 * δ) < θ ^ 2 / 10 ^ 6 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hε0 : 0 ≤ ε := by positivity
  have hε : ε < 2 * (θ ^ 2 / 10 ^ 6) := by rw [hεdef]; linarith
  have hfε : ‖f‖ ≤ 1 + ε := by linarith
  have hgε : ‖g‖ ≤ 1 + ε := by linarith
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hu₀ : ‖e₀‖ = 1 := by simp [e₀]
  let F : E →L[ℝ] EuclideanSpace ℝ (Fin 1) := f.smulRight e₀
  let G : E →L[ℝ] EuclideanSpace ℝ (Fin 1) := g.smulRight e₀
  have hF : ‖F‖ ≤ 1 + ε := by
    rw [show ‖F‖ = ‖f‖ * ‖e₀‖ by simp [F], hu₀, mul_one]
    exact hfε
  have hG : ‖G‖ ≤ 1 + ε := by
    rw [show ‖G‖ = ‖g‖ * ‖e₀‖ by simp [G], hu₀, mul_one]
    exact hgε
  have hA : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).comp
      (ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_id]
  have hrow : ∀ a : Fin 1,
      ‖(EuclideanSpace.proj a : StrongDual ℝ _).comp F‖ ≤ 1 + ε := by
    intro a
    fin_cases a
    change ‖(EuclideanSpace.proj (0 : Fin 1) : StrongDual ℝ _).comp F‖ ≤ 1 + ε
    have hcomp : (EuclideanSpace.proj (0 : Fin 1) : StrongDual ℝ _).comp F = f := by
      ext x
      simp [F, e₀]
    rwa [hcomp]
  have htest : ∀ a : Fin 1, ∃ v : E, ‖v‖ = 1 ∧ 1 - ε ≤ (F v) a ∧
      1 - ε ≤ ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) (G v)) a := by
    intro a
    fin_cases a
    refine ⟨w, hw, ?_, ?_⟩
    · simpa [F, e₀] using hfw
    · simpa [G, e₀] using hgw
  have hmain := DifferentialGeometry.Analysis.norm_sub_le_of_common_directions F G
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) hA hε0 hrow hG htest
  have hmain' : ‖F - G‖ ≤ 2 * Real.sqrt (4 * ε + ε ^ 2) := by
    simpa only [ContinuousLinearMap.id_comp, Nat.cast_one, one_mul] using hmain
  have hFG : F - G = (f - g).smulRight e₀ := by
    ext x
    simp [F, G, sub_smul]
  have hnorm : ‖F - G‖ = ‖f - g‖ := by
    rw [hFG, ContinuousLinearMap.norm_smulRight_apply, hu₀, mul_one]
  rw [hnorm] at hmain'
  have hsq : 4 * ε + ε ^ 2 < (θ / 2) ^ 2 := by nlinarith
  have hroot : Real.sqrt (4 * ε + ε ^ 2) < θ / 2 :=
    (Real.sqrt_lt' (by positivity)).mpr hsq
  linarith [hmain']

end DifferentialGeometry.Geometry.Collapse
