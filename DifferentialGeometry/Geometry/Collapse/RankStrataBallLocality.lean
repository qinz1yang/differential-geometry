module

public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankLocality
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Function

namespace DifferentialGeometry.MetricGeometry

universe u u' v

section Scaled

variable {M : Type u} {M' : Type u'}

theorem scaledSplittingRank_eq_of_ballIsometry (m : MetricSpace M) (m' : MetricSpace M')
    (φ : M' → M) {p' : M'} {p : M} (hp : φ p' = p) (ρ : M → ℝ) (hρ : ∀ x, 0 < ρ x)
    (ρ' : M' → ℝ) (hρ' : ∀ x, 0 < ρ' x) (hρp : ρ' p' = ρ p) (β : ℕ → ℝ) {R : ℝ} (hR : 0 < R)
    (hβR : ∀ k ≤ 3, (β k)⁻¹ ≤ R)
    (hdist : ∀ x ∈ @ball M' m'.toPseudoMetricSpace p' (R * ρ p),
      ∀ y ∈ @ball M' m'.toPseudoMetricSpace p' (R * ρ p),
        @dist M m.toDist (φ x) (φ y) = @dist M' m'.toDist x y)
    (himage : φ '' @ball M' m'.toPseudoMetricSpace p' (R * ρ p) =
      @ball M m.toPseudoMetricSpace p (R * ρ p)) :
    @scaledSplittingRank.{u', v} M' m' ρ' hρ' β p' = @scaledSplittingRank.{u, v} M m ρ hρ β p := by
  unfold scaledSplittingRank
  let mR := m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))
  let mR' := m'.rescale (ρ' p')⁻¹ (inv_pos.mpr (hρ' p'))
  have hN : Nonempty M' := ⟨p'⟩
  have hballR : @ball M mR.toPseudoMetricSpace p R = @ball M m.toPseudoMetricSpace p (R * ρ p) :=
    rescale_inv_ball m (hρ p) p R
  have hballR' : @ball M' mR'.toPseudoMetricSpace p' R =
      @ball M' m'.toPseudoMetricSpace p' (R * ρ p) := by
    rw [rescale_inv_ball m' (hρ' p') p' R, hρp]
  refine @splittingRank_eq_of_ballIsometry M M' mR mR' hN φ p' p hp R hR ?_ ?_ β 3 hβR
  · intro x hx y hy
    rw [hballR'] at hx hy
    change (ρ p)⁻¹ * @dist M m.toDist (φ x) (φ y) = (ρ' p')⁻¹ * @dist M' m'.toDist x y
    rw [hρp, hdist x hx y hy]
  · rw [hballR, hballR', himage]

end Scaled

end DifferentialGeometry.MetricGeometry
