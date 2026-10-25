import Mathlib.Analysis.Calculus.ContDiff.RCLike
import DifferentialGeometry.Analysis.Elliptic.Coefficients
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.PositiveDefinite.Basic
import DifferentialGeometry.Analysis.Elliptic.Scaling

noncomputable section

open Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise NNReal

namespace DifferentialGeometry.Analysis

open DeGiorgi Laplacian.MetricExtension Parabolic.Euclidean

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

theorem exists_uniform_rescaled_conductivity_bounds
    {Ω : Set E} (hΩ : IsOpen Ω) (h0 : (0 : E) ∈ Ω)
    (K : E → Mat)
    (hK : ∀ i j, ContDiffOn ℝ 1 (fun x => K x i j) Ω)
    (hpos : ∀ x ∈ Ω, (K x).PosDef)
    (hdet : ∀ x ∈ Ω, (K x).det = 1) :
    ∃ (ρ₀ lam Λ : ℝ) (L : ℝ≥0),
      0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ closedBall (0 : E) ρ₀ ⊆ Ω ∧
      0 < lam ∧ lam ≤ Λ ∧ 1 ≤ Λ ∧
      (∀ (ρ : ℝ), 0 < ρ → ρ ≤ ρ₀ → ∀ x ∈ closedBall (0 : E) 1,
        ρ • x ∈ Ω ∧ (K (ρ • x)).PosDef ∧ (K (ρ • x)).det = 1 ∧
        (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, matMulE (K (ρ • x)) ξ⟫_ℝ) ∧
        (∀ ξ : E, Λ⁻¹ * ‖ξ‖ ^ 2 ≤ ⟪ξ, matMulE ((K (ρ • x))⁻¹) ξ⟫_ℝ) ∧
        ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (K (ρ • x))‖ ≤ Λ ∧
        (∀ hp : (K (ρ • x)).PosDef,
          ‖(spdSqrtEquiv (K (ρ • x)) hp : E →L[ℝ] E)‖ ≤ max 1 (Real.sqrt Λ) ∧
          ‖((spdSqrtEquiv (K (ρ • x)) hp).symm : E →L[ℝ] E)‖ ≤
            max 1 (Real.sqrt lam)⁻¹)) ∧
      (∀ (ρ : ℝ), 0 < ρ → ρ ≤ ρ₀ →
        ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1, ∀ ξ : E,
          ‖matMulE (K (ρ • x)) ξ - matMulE (K (ρ • y)) ξ‖ ≤
            ρ * (L : ℝ) * dist x y * ‖ξ‖) := by
  have hKmat : ContDiffOn ℝ 1 K Ω :=
    contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (fun j => hK i j))
  obtain ⟨ρ₀, lam, Λ, L, hρ₀, hρ₀1, hball, hlam, hlamΛ, hΛ1, hmain, hLip⟩ :=
    exists_uniform_scaled_spd_bounds hΩ h0 K hKmat hpos
  refine ⟨ρ₀, lam, Λ, L, hρ₀, hρ₀1, hball, hlam, hlamΛ, hΛ1, ?_, hLip⟩
  intro ρ hρ hρle x hx
  obtain ⟨hxΩ, hposx, hcoer, hinv, hnorm, hsqrt⟩ := hmain ρ hρ hρle x hx
  exact ⟨hxΩ, hposx, hdet _ hxΩ, hcoer, hinv, hnorm, hsqrt⟩

end DifferentialGeometry.Analysis
