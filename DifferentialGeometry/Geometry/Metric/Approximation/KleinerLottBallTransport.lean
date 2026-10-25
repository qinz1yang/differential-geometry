import DifferentialGeometry.Geometry.Metric.Approximation.Bilipschitz
import DifferentialGeometry.Geometry.Metric.Approximation.PrescribedProductCoordinates
import DifferentialGeometry.Topology.MetricSpace.GromovHausdorff.KleinerLottTransport

set_option autoImplicit false

noncomputable section

open Set Metric Function

namespace DifferentialGeometry.MetricGeometry

universe u u' v

namespace KleinerLottApprox

variable {X' : Type u'} {X : Type u} {Y : Type v} [MetricSpace X'] [MetricSpace X] [MetricSpace Y]
  {p : X} {q : Y} {δ : ℝ}

def transportBall (f : KleinerLottApprox p q δ) (φ : X' → X) {p' : X'} (hp : φ p' = p)
    (hiso : ∀ x ∈ ball p' δ⁻¹, ∀ y ∈ ball p' δ⁻¹, dist (φ x) (φ y) = dist x y)
    (himg : ball p δ⁻¹ ⊆ φ '' ball p' δ⁻¹) : KleinerLottApprox p' q δ where
  error_pos := f.error_pos
  error_lt_one := f.error_lt_one
  toFun := f.toFun ∘ φ
  basepoint := by simp only [comp_apply, hp, f.basepoint]
  distortion := by
    intro x hx x' hx'
    have hp' : p' ∈ ball p' δ⁻¹ := mem_ball_self (inv_pos.mpr f.error_pos)
    have hφx : φ x ∈ ball p δ⁻¹ := by
      rw [mem_ball, ← hp, hiso x hx p' hp']
      exact hx
    have hφx' : φ x' ∈ ball p δ⁻¹ := by
      rw [mem_ball, ← hp, hiso x' hx' p' hp']
      exact hx'
    have h := f.distortion (φ x) hφx (φ x') hφx'
    rw [hiso x hx x' hx'] at h
    exact h
  coverage := by
    intro y hy
    have hsub : f.toFun '' ball p δ⁻¹ ⊆ (f.toFun ∘ φ) '' ball p' δ⁻¹ := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := himg hz
      exact ⟨x, hx, rfl⟩
    exact (infDist_le_infDist_of_subset hsub f.image_nonempty).trans (f.coverage y hy)

theorem transportBall_toFun (f : KleinerLottApprox p q δ) (φ : X' → X) {p' : X'}
    (hp : φ p' = p)
    (hiso : ∀ x ∈ ball p' δ⁻¹, ∀ y ∈ ball p' δ⁻¹, dist (φ x) (φ y) = dist x y)
    (himg : ball p δ⁻¹ ⊆ φ '' ball p' δ⁻¹) (x : X') :
    (f.transportBall φ hp hiso himg).toFun x = f.toFun (φ x) := rfl

end KleinerLottApprox

namespace PointedBallApprox

theorem exists_kleinerLott_with_first_coordinate {Xs : Type u} [MetricSpace Xs] {p₀ : Xs}
    {β a c : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (ha : 0 ≤ a) (ha1 : a < 1)
    (herr : 2 * a * (β⁻¹ + β) < β / 4) {T : Type v} (Φ : Xs → ℝ) (τ : Xs → T)
    (dT : T → T → ℝ) (hbase : Φ p₀ = 0)
    (hdist : ∀ x x', dist x p₀ ≤ β⁻¹ + β → dist x' p₀ ≤ β⁻¹ + β →
      (1 - a) * dist x x' ≤ Real.sqrt ((Φ x - Φ x') ^ 2 + (c * dT (τ x) (τ x')) ^ 2) ∧
        Real.sqrt ((Φ x - Φ x') ^ 2 + (c * dT (τ x) (τ x')) ^ 2) ≤ (1 + a) * dist x x')
    (hcov : ∀ (s : ℝ) (t : T),
      Real.sqrt (s ^ 2 + (c * dT t (τ p₀)) ^ 2) ≤ β⁻¹ + β - β / 4 →
        ∃ x, dist x p₀ ≤ β⁻¹ + β ∧ Real.sqrt ((s - Φ x) ^ 2 + (c * dT t (τ x)) ^ 2) < β / 4)
    {Y : Type v} [MetricSpace Y] (φT : T → Y) (hφT : Surjective φT)
    (hdY : ∀ t t', dist (φT t) (φT t') = c * dT t t') :
    ∃ f : KleinerLottApprox p₀ (WithLp.toLp 2 ((0 : ℝ), φT (τ p₀))) β,
      ∀ x, (f.toFun x).fst = Φ x := by
  obtain ⟨f, hfst, _⟩ := exists_kleinerLott_with_product_coordinates hβ hβ1 ha ha1 herr Φ τ dT
    hbase hdist hcov φT hφT hdY
  exact ⟨f, hfst⟩

end PointedBallApprox

end DifferentialGeometry.MetricGeometry
