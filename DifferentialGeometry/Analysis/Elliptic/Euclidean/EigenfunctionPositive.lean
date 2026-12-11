module

public import DifferentialGeometry.Analysis.Elliptic.Euclidean.PositiveFirstEigenfunction

public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace InnerProductSpace ContDiff

namespace DifferentialGeometry.Analysis.Elliptic.Euclidean.EigenfunctionPositive

local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem exists_positive_first_eigenfunction_core
    {Ω U : Set E2} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsPreconnected Ω)
    (hne : Ω.Nonempty) (hU : IsOpen U) (hΩU : closure Ω ⊆ U) {ρ W : E2 → ℝ}
    (hρm : Measurable ρ) (hWm : Measurable W)
    (hρs : ContDiffOn ℝ (⊤ : ℕ∞) ρ U) (hWs : ContDiffOn ℝ (⊤ : ℕ∞) W U)
    (hρpos : ∀ x ∈ closure Ω, 0 < ρ x)
    (hstab : ∀ φ : E2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      0 ≤ (∫ x in Ω, ∑ i : Fin 2, (fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2) +
        ∫ x in Ω, W x * φ x ^ 2) :
    ∃ (u : E2 → ℝ) (μ : ℝ), DeGiorgi.MemW01p 2 u Ω ∧ ContDiffOn ℝ (⊤ : ℕ∞) u Ω ∧
      (∀ x ∈ Ω, 0 < u x) ∧ 0 ≤ μ ∧ (∫ x in Ω, ρ x * u x ^ 2) = 1 ∧
      (∀ x ∈ Ω, -Laplacian.laplacian u x + W x * u x = μ * ρ x * u x) ∧
      ∀ v : E2 → ℝ, DeGiorgi.MemW01p 2 v Ω → ∀ hv : DeGiorgi.MemW1pWitness 2 v Ω,
        μ * (∫ x in Ω, ρ x * v x ^ 2) ≤
          (∫ x in Ω, ‖hv.weakGrad x‖ ^ 2) + ∫ x in Ω, W x * v x ^ 2 := by
  have hρm0 : Measurable ρ := hρm
  have hWm0 : Measurable W := hWm
  exact _root_.DifferentialGeometry.Analysis.Elliptic.Euclidean.PositiveFirstEigenfunction.exists_positive_first_eigenfunction (d := 2) hΩ hΩb hΩc hne hU hΩU hρs hWs hρpos hstab

theorem exists_positive_first_eigenfunction
    {Ω U : Set E2} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsPreconnected Ω)
    (hne : Ω.Nonempty) (hU : IsOpen U) (hΩU : closure Ω ⊆ U) {ρ W : E2 → ℝ}
    (hρs : ContDiffOn ℝ (⊤ : ℕ∞) ρ U) (hWs : ContDiffOn ℝ (⊤ : ℕ∞) W U)
    (hρpos : ∀ x ∈ closure Ω, 0 < ρ x)
    (hstab : ∀ φ : E2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      0 ≤ (∫ x in Ω, ∑ i : Fin 2, (fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2) +
        ∫ x in Ω, W x * φ x ^ 2) :
    ∃ (u : E2 → ℝ) (μ : ℝ), DeGiorgi.MemW01p 2 u Ω ∧ ContDiffOn ℝ (⊤ : ℕ∞) u Ω ∧
      (∀ x ∈ Ω, 0 < u x) ∧ 0 ≤ μ ∧ (∫ x in Ω, ρ x * u x ^ 2) = 1 ∧
      (∀ x ∈ Ω, -Laplacian.laplacian u x + W x * u x = μ * ρ x * u x) ∧
      ∀ v : E2 → ℝ, DeGiorgi.MemW01p 2 v Ω → ∀ hv : DeGiorgi.MemW1pWitness 2 v Ω,
        μ * (∫ x in Ω, ρ x * v x ^ 2) ≤
          (∫ x in Ω, ‖hv.weakGrad x‖ ^ 2) + ∫ x in Ω, W x * v x ^ 2 := by
  exact _root_.DifferentialGeometry.Analysis.Elliptic.Euclidean.PositiveFirstEigenfunction.exists_positive_first_eigenfunction (d := 2) hΩ hΩb hΩc hne hU hΩU hρs hWs hρpos hstab


end DifferentialGeometry.Analysis.Elliptic.Euclidean.EigenfunctionPositive

section

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace DifferentialGeometry.Analysis.Elliptic.Euclidean.EigenfunctionPositive

local notation "D" => Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1

theorem exists_positive_dirichlet_eigenfunction_ball :
    ∃ (u : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ), DeGiorgi.MemW01p 2 u D ∧
      ContDiffOn ℝ (⊤ : ℕ∞) u D ∧ (∀ x ∈ D, 0 < u x) ∧ 0 ≤ μ ∧ (∫ x in D, u x ^ 2) = 1 ∧
      ∀ x ∈ D, -Laplacian.laplacian u x = μ * u x :=by
  obtain ⟨u, μ, hu0, hu, hpos, hμ, hN, hEq, -⟩ :=
    (show ∃ (u : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ),
        DeGiorgi.MemW01p 2 u D ∧ ContDiffOn ℝ (⊤ : ℕ∞) u D ∧
          (∀ x ∈ D, 0 < u x) ∧ 0 ≤ μ ∧ _ from
      exists_positive_first_eigenfunction (Ω := D)
        (U := Set.univ) Metric.isOpen_ball Metric.isBounded_ball
        (convex_ball _ _).isPreconnected ⟨0, Metric.mem_ball_self one_pos⟩ isOpen_univ
        (Set.subset_univ _) (ρ := fun _ => (1 : ℝ)) (W := fun _ => (0 : ℝ)) contDiffOn_const
        contDiffOn_const (fun _ _ => one_pos) (fun φ _ _ _ => by
          simp only [zero_mul, integral_zero, add_zero]
          exact integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _))
  refine ⟨u, μ, hu0, hu, hpos, hμ, by simpa using hN, fun x hx => ?_⟩
  have hPointwise : -Laplacian.laplacian u x = μ * u x := by
    simpa only [zero_mul, add_zero, one_mul, mul_one] using hEq x hx
  exact hPointwise

end DifferentialGeometry.Analysis.Elliptic.Euclidean.EigenfunctionPositive

end

end
