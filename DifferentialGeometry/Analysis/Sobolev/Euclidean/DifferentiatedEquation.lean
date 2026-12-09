module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.WeakDerivativeCommutation

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_lp_differentiated_equation
    {ν : Measure (ℝ × E)} [IsFiniteMeasure ν]
    {O P : Set (ℝ × E)} (hP : IsOpen P) (hPO : P ⊆ O)
    {ρ : ℝ × E → ℝ} {A : Fin d → Fin d → ℝ × E → ℝ}
    (hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ O)
    (hA : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (A i j) O)
    {V : ℝ × E → ℝ} (hV : MemLp V 2 ν)
    (H : Fin d → Lp ℝ 2 ν) (K : Fin d → Fin d → Lp ℝ 2 ν)
    (R F : Lp ℝ 2 ν) (DF : Fin d → Lp ℝ 2 ν)
    (hH : ∀ i, ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ P → (∫ p, V p * fderiv ℝ φ p (0, EuclideanSpace.single i 1) ∂ν) =
        -∫ p, H i p * φ p ∂ν)
    (hK : ∀ i j, ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ P → (∫ p, H i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) =
        -∫ p, K i j p * φ p ∂ν)
    (hR : ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ P → (∫ p, V p * fderiv ℝ φ p (1, 0) ∂ν) = -∫ p, R p * φ p ∂ν)
    (hDF : ∀ l, ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ P → (∫ p, F p * fderiv ℝ φ p (0, EuclideanSpace.single l 1) ∂ν) =
        -∫ p, DF l p * φ p ∂ν)
    (l : Fin d)
    (hDA : ∀ i j, MemLp
      (fun p => fderiv ℝ (A i j) p (0, EuclideanSpace.single l 1)) ∞ ν)
    (hDDA : ∀ i j, MemLp
      (fun p => fderiv ℝ
        (fun y => fderiv ℝ (A i j) y (0, EuclideanSpace.single l 1)) p
          (0, EuclideanSpace.single j 1)) ∞ ν)
    (hDρ : MemLp
      (fun p => fderiv ℝ ρ p (0, EuclideanSpace.single l 1)) ∞ ν)
    (hTDρ : MemLp
      (fun p => fderiv ℝ
        (fun y => fderiv ℝ ρ y (0, EuclideanSpace.single l 1)) p (1, 0)) ∞ ν)
    (hbase : ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ P → (∫ p, ρ p * V p * fderiv ℝ φ p (1, 0) ∂ν) =
        (∑ i, ∑ j, ∫ p, A i j p * H i p *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, F p * φ p ∂ν) :
    ∃ S : Lp ℝ 2 ν,
      (S =ᵐ[ν] fun p => DF l p +
        (∑ i, ∑ j, (fderiv ℝ (A i j) p (0, EuclideanSpace.single l 1) * K i j p +
          fderiv ℝ (fun y => fderiv ℝ (A i j) y (0, EuclideanSpace.single l 1)) p
            (0, EuclideanSpace.single j 1) * H i p)) -
        (fderiv ℝ ρ p (0, EuclideanSpace.single l 1) * R p +
          fderiv ℝ (fun y => fderiv ℝ ρ y (0, EuclideanSpace.single l 1)) p (1, 0) * V p)) ∧
      ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ P →
        (∫ p, ρ p * H l p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i l p *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, S p * φ p ∂ν := by
  have : IsLocallyFiniteMeasure ν := inferInstance
  have hbase' : ∀ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ P → (∫ p, ρ p * V p * fderiv ℝ ψ p (1, 0) ∂ν) =
        (∑ ij : Fin d × Fin d, ∫ p, A ij.1 ij.2 p * H ij.1 p *
          fderiv ℝ ψ p (0, EuclideanSpace.single ij.2 1) ∂ν) - ∫ p, F p * ψ p ∂ν := by
    simpa only [Fintype.sum_prod_type] using hbase
  have hs := Sobolev.exists_lp_weak_deriv_weighted_divergence Finset.univ hP
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (0, EuclideanSpace.single l 1) (1, 0)
    (fun ij : Fin d × Fin d => (0, EuclideanSpace.single ij.2 1))
    hV ((Lp.memLp (H l)).locallyIntegrable (by norm_num)) (Lp.memLp R) (Lp.memLp (DF l))
    (fun ij _ => Lp.memLp (H ij.1))
    (fun ij _ => (Lp.memLp (K ij.1 l)).locallyIntegrable (by norm_num))
    (fun ij _ => Lp.memLp (K ij.1 ij.2))
    (hρ.mono hPO) (fun ij _ => (hA ij.1 ij.2).mono hPO)
    (fun ij _ => hDA ij.1 ij.2)
    (fun ij _ => hDDA ij.1 ij.2)
    hDρ hTDρ
    (hH l) hR (fun ij _ => hK ij.1 l) (fun ij _ => hK ij.1 ij.2) (hDF l) hbase'
  simpa only [Fintype.sum_prod_type] using hs

end DifferentialGeometry.Analysis.Sobolev.Euclidean
