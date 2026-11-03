module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

set_option autoImplicit false

open Set Metric Real

namespace DifferentialGeometry.Geometry.Comparison

theorem lipschitz_clause_of_perturbation {X : Type*} [PseudoMetricSpace X] {B : Set X}
    {φ ψ : X → ℝ} {γ h ζ : ℝ} (hζ : γ + h ≤ ζ)
    (hφ : ∀ x ∈ B, ∀ y ∈ B, |φ x - φ y| ≤ (1 + γ) * dist x y)
    (hdiff : ∀ x ∈ B, ∀ y ∈ B, |(ψ x - φ x) - (ψ y - φ y)| ≤ h * dist x y) :
    ∀ x ∈ B, ∀ y ∈ B, |ψ x - ψ y| ≤ (1 + ζ) * dist x y := by
  intro x hx y hy
  have h1 := hφ x hx y hy
  have h2 := hdiff x hx y hy
  have h3 : ψ x - ψ y = (φ x - φ y) + ((ψ x - φ x) - (ψ y - φ y)) := by ring
  rw [h3]
  calc |(φ x - φ y) + ((ψ x - φ x) - (ψ y - φ y))|
      ≤ |φ x - φ y| + |(ψ x - φ x) - (ψ y - φ y)| := abs_add_le _ _
    _ ≤ (1 + γ) * dist x y + h * dist x y := add_le_add h1 h2
    _ ≤ (1 + ζ) * dist x y := by nlinarith [dist_nonneg (x := x) (y := y)]

theorem image_clauses_of_perturbation {X : Type*} {B : Set X} {φ ψ : X → ℝ} {γ h ζ : ℝ}
    (hζ : γ + h ≤ ζ) (hh : 0 ≤ h) (hval : ∀ x ∈ B, |ψ x - φ x| ≤ h)
    (hφ1 : ∀ x ∈ B, infDist (φ x) (Ioo (-1 : ℝ) 1) ≤ γ)
    (hφ2 : ∀ t ∈ Ioo (-1 : ℝ) 1, infDist t (φ '' B) ≤ γ) :
    (∀ x ∈ B, infDist (ψ x) (Ioo (-1 : ℝ) 1) ≤ ζ) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, infDist t (ψ '' B) ≤ ζ := by
  constructor
  · intro x hx
    have h1 := infDist_le_infDist_add_dist (x := ψ x) (y := φ x) (s := Ioo (-1 : ℝ) 1)
    rw [Real.dist_eq] at h1
    linarith [hφ1 x hx, hval x hx]
  · intro t ht
    rcases B.eq_empty_or_nonempty with hB | hB
    · simp only [hB, image_empty, infDist_empty]
      linarith [hφ2 t ht, infDist_nonneg (x := t) (s := φ '' B)]
    · have hne : (φ '' B).Nonempty := hB.image φ
      have key : infDist t (ψ '' B) ≤ infDist t (φ '' B) + h := by
        apply le_of_forall_gt
        intro r hr
        obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ :=
          (infDist_lt_iff hne).mp (show infDist t (φ '' B) < r - h by linarith)
        have h2 := infDist_le_dist_of_mem (x := t) (mem_image_of_mem ψ hx)
        have h3 : dist t (ψ x) ≤ dist t (φ x) + h := by
          have := dist_triangle t (φ x) (ψ x)
          rw [Real.dist_eq (φ x) (ψ x), abs_sub_comm] at this
          linarith [hval x hx]
        linarith
      linarith [hφ2 t ht]

theorem derivative_clause_of_perturbation {a b s γ h ζ : ℝ} (hζ : γ + h ≤ ζ)
    (ha : |a - s| < γ) (hab : |b - a| ≤ h) : |b - s| < ζ := by
  have := abs_sub_le b a s
  linarith

theorem ball_inv_subset_of_le {X : Type*} [PseudoMetricSpace X] (q : X) {γ ζ : ℝ}
    (hγ : 0 < γ) (hγζ : γ ≤ ζ) : ball q ζ⁻¹ ⊆ ball q γ⁻¹ :=
  ball_subset_ball (inv_anti₀ hγ hγζ)

theorem norm_add_unit_sq_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F v : V} {e : ℝ} (hF : ‖F‖ ≤ 1 + e) (hv : ‖v‖ = 1)
    (hFv : inner ℝ F v ≤ -1 + e) : ‖F + v‖ ^ 2 ≤ 4 * e + e ^ 2 := by
  rw [norm_add_sq_real, hv]
  have hF2 : ‖F‖ ^ 2 ≤ (1 + e) ^ 2 := pow_le_pow_left₀ (norm_nonneg F) hF 2
  nlinarith

theorem norm_sub_le_of_calibrated_directions {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {F G v : V} {γ ε : ℝ} (hv : ‖v‖ = 1)
    (hF : ‖F‖ ≤ 1 + γ) (hFv : inner ℝ F v ≤ -1 + γ)
    (hG : ‖G‖ ≤ 1 + ε) (hGv : inner ℝ G v ≤ -1 + ε) :
    ‖F - G‖ ≤ sqrt (4 * γ + γ ^ 2) + sqrt (4 * ε + ε ^ 2) := by
  have h1 : ‖F + v‖ ≤ sqrt (4 * γ + γ ^ 2) :=
    le_sqrt_of_sq_le (norm_add_unit_sq_le hF hv hFv)
  have h2 : ‖G + v‖ ≤ sqrt (4 * ε + ε ^ 2) :=
    le_sqrt_of_sq_le (norm_add_unit_sq_le hG hv hGv)
  calc ‖F - G‖ = ‖(F + v) - (G + v)‖ := by congr 1; abel
    _ ≤ ‖F + v‖ + ‖G + v‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add h1 h2

theorem le_sqrt_four_mul_add_sq {ε : ℝ} (hε : 0 ≤ ε) : ε ≤ sqrt (4 * ε + ε ^ 2) :=
  le_sqrt_of_sq_le (by nlinarith)

theorem radial_decrease_along_segment {X : Type*} [PseudoMetricSpace X] {p q x y : X}
    (hy : dist x y + dist y p = dist x p) :
    (dist p y - dist p q) - (dist p x - dist p q) = -dist x y := by
  rw [dist_comm p y, dist_comm p x, ← hy]
  ring

end DifferentialGeometry.Geometry.Comparison
