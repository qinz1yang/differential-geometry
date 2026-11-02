import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ChartJetsL1
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ChartJets
import DifferentialGeometry.Geometry.Metric.Convergence.ReferenceChange
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CompGeometry
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HModel
import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CkComposition
import DifferentialGeometry.Geometry.Coordinates.ChartContinuity

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open Set Metric Filter
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem chart_C0_of_dist (H : FiniteVolumeHyperbolicModel.{u}) (c : H.Carrier)
    {K : Set H.Carrier} (hK : IsCompact K) (hKs : K ⊆ (extChartAt (𝓡 3) c).source)
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ p ∈ K, ∀ q : H.Carrier,
      riemannianEDistOf H.metric p q < ENNReal.ofReal θ →
      q ∈ (extChartAt (𝓡 3) c).source ∧
        ‖extChartAt (𝓡 3) c q - extChartAt (𝓡 3) c p‖ < θ₀ :=
  DifferentialGeometry.Geometry.exists_dist_lt_of_chart_sub_lt H.metric c hK hKs hθ₀


theorem exists_riemannianEDist_lt_of_norm_sub_lt (H : FiniteVolumeHyperbolicModel.{u}) (c : H.Carrier)
    {Kc : Set E3} (hKc : IsCompact Kc) (hKct : Kc ⊆ (extChartAt (𝓡 3) c).target)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ y ∈ Kc, ∀ z : E3, ‖z - y‖ < τ →
      z ∈ (extChartAt (𝓡 3) c).target ∧
        riemannianEDistOf H.metric ((extChartAt (𝓡 3) c).symm y)
          ((extChartAt (𝓡 3) c).symm z) < ENNReal.ofReal ρ :=
  DifferentialGeometry.Geometry.exists_riemannianEDist_lt_of_chart_sub_lt
    H.metric c hKc hKct hρ

theorem approximatesLinearOn_of_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → E} {s : Set E} (hs : Convex ℝ s) (hd : ∀ y ∈ s, DifferentiableAt ℝ u y)
    (hD : ∀ y ∈ s, ‖fderiv ℝ u y‖ ≤ 1 / 2) :
    ApproximatesLinearOn (fun y => y + u y) ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) :
      E →L[ℝ] E) s (1 / 2 : ℝ≥0) := by
  intro x hx y hy
  have h := hs.norm_image_sub_le_of_norm_fderiv_le hd hD hy hx
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply, hcoe]
  have : x + u x - (y + u y) - (x - y) = u x - u y := by abel
  rw [this]
  exact h

theorem exists_preimage_of_small {u : E3 → E3} {y₀ : E3} {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ y ∈ closedBall y₀ ε, DifferentiableAt ℝ u y)
    (hD : ∀ y ∈ closedBall y₀ ε, ‖fderiv ℝ u y‖ ≤ 1 / 2) (h0 : ‖u y₀‖ ≤ ε / 2) :
    ∃ y ∈ closedBall y₀ ε, y + u y = y₀ := by
  have hf := approximatesLinearOn_of_fderiv (convex_closedBall y₀ ε) hd hD
  have hS := hf.surjOn_closedBall_of_nonlinearRightInverse
    (ContinuousLinearEquiv.refl ℝ E3).toNonlinearRightInverse hε.le subset_rfl
  have hN : (((ContinuousLinearEquiv.refl ℝ E3).toNonlinearRightInverse.nnnorm : ℝ≥0) : ℝ) = 1 := by
    simp [ContinuousLinearEquiv.toNonlinearRightInverse]
  rw [hN] at hS
  have hmem : y₀ ∈ closedBall (y₀ + u y₀) (((1 : ℝ)⁻¹ - ((1 / 2 : ℝ≥0) : ℝ)) * ε) := by
    rw [mem_closedBall, dist_eq_norm]
    have : y₀ - (y₀ + u y₀) = -u y₀ := by abel
    rw [this, norm_neg]
    norm_num
    linarith
  obtain ⟨y, hy, hyy⟩ := hS hmem
  exact ⟨y, hy, hyy⟩

end DifferentialGeometry.RicciFlow.LongTime
