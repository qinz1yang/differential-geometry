module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.FieldSimp
public import DifferentialGeometry.Geometry.Comparison.AdaptedCoordinateTransfer
public import DifferentialGeometry.Geometry.Metric.Distance.RadialNormalization

public section

set_option autoImplicit false
open Set Metric
namespace DifferentialGeometry.Geometry.Metric.Scaling

theorem abs_scale_ratio_sub_one_le {X : Type*} [MetricSpace X]
    {ρ : X → ℝ} {Λ : NNReal} (hρ : LipschitzWith Λ ρ)
    {p a : X} (hp : 0 < ρ p) :
    |ρ a / ρ p - 1| ≤ Λ * (dist a p / ρ p) := by
  have h := hρ.dist_le_mul a p
  rw [Real.dist_eq] at h
  have heq : ρ a / ρ p - 1 = (ρ a - ρ p) / ρ p := by field_simp
  rw [heq, abs_div, abs_of_pos hp]
  exact (div_le_div_of_nonneg_right h hp.le).trans_eq (by ring)

theorem lipschitz_rescale_radial_function {X : Type*} [PseudoMetricSpace X] {p q : X}
    {η φ : X → ℝ} {ε t γ ζ lam : ℝ} {B : Set X}
    (hlip : ∀ x y, |(η x - dist x p) - (η y - dist y p)| ≤ ε * dist x y)
    (hlam : 0 < lam) (hε : 0 ≤ ε) (ht : 0 ≤ t) (hζ : γ + (t + ε) ≤ ζ)
    (hB : ∀ x ∈ B, lam * dist q x < 1) (hφq : φ q = 0)
    (hφ : ∀ x ∈ B, ∀ y ∈ B, |φ x - φ y| ≤ (1 + γ) * (lam * dist x y))
    (hφ1 : ∀ x ∈ B, Metric.infDist (φ x) (Ioo (-1 : ℝ) 1) ≤ γ)
    (hφ2 : ∀ s ∈ Ioo (-1 : ℝ) 1, Metric.infDist s (φ '' B) ≤ γ)
    (hcomp : ∀ x y, |((lam * dist p x - lam * dist p q) - φ x) -
      ((lam * dist p y - lam * dist p q) - φ y)| ≤ t * (lam * dist x y)) :
    (∀ x ∈ B, ∀ y ∈ B, |lam * (η x - η q) - lam * (η y - η q)| ≤ (1 + ζ) * (lam * dist x y)) ∧
      (∀ x ∈ B, Metric.infDist (lam * (η x - η q)) (Ioo (-1 : ℝ) 1) ≤ ζ) ∧
      ∀ s ∈ Ioo (-1 : ℝ) 1, Metric.infDist s ((fun x => lam * (η x - η q)) '' B) ≤ ζ := by
  obtain ⟨-, -, hnorm, -, -⟩ :=
    DifferentialGeometry.Geometry.Metric.Distance.centered_radial_normalization hlip q hlam
  set ψ : X → ℝ := fun x => lam * (η x - η q) with hψ
  set u : X → ℝ := fun x => lam * dist p x - lam * dist p q with hu
  have hdiff : ∀ x y, |(ψ x - φ x) - (ψ y - φ y)| ≤ (t + ε) * (lam * dist x y) := by
    intro x y
    have e : (ψ x - φ x) - (ψ y - φ y) =
        ((ψ x - u x) - (ψ y - u y)) + ((u x - φ x) - (u y - φ y)) := by ring
    rw [e]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ ε * (lam * dist x y) + t * (lam * dist x y) := add_le_add (hnorm x y) (hcomp x y)
      _ = (t + ε) * (lam * dist x y) := by ring
  have hq0 : ψ q - φ q = 0 := by simp [hψ, hφq]
  have hval : ∀ x ∈ B, |ψ x - φ x| ≤ t + ε := by
    intro x hx
    have h := hdiff x q
    rw [hq0, sub_zero, dist_comm x q] at h
    have hd := hB x hx
    nlinarith [mul_nonneg hlam.le (dist_nonneg (x := q) (y := x))]
  refine ⟨?_, DifferentialGeometry.Geometry.Comparison.image_clauses_of_perturbation hζ (by positivity) hval hφ1 hφ2⟩
  intro x hx y hy
  change |ψ x - ψ y| ≤ (1 + ζ) * (lam * dist x y)
  have e : ψ x - ψ y = (φ x - φ y) + ((ψ x - φ x) - (ψ y - φ y)) := by ring
  rw [e]
  have hd : 0 ≤ lam * dist x y := mul_nonneg hlam.le dist_nonneg
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ (1 + γ) * (lam * dist x y) + (t + ε) * (lam * dist x y) :=
      add_le_add (hφ x hx y hy) (hdiff x y)
    _ ≤ (1 + ζ) * (lam * dist x y) := by nlinarith

end DifferentialGeometry.Geometry.Metric.Scaling
