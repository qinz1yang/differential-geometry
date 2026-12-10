module

public import DifferentialGeometry.Geometry.Metric.CloudProjectionScales
public import DifferentialGeometry.Geometry.Metric.RetainedMarkerScaleBounds
public import DifferentialGeometry.Geometry.Metric.RetainedMarkerRadii

public section

set_option autoImplicit false

noncomputable section

open Set Metric

namespace DifferentialGeometry.Geometry.Metric

theorem marker_scale_on_projected_cloud
    {P X I : Type*} [MetricSpace P] [PseudoMetricSpace X]
    (f : P → X) (ρ : P → ℝ) {Λ : NNReal} (hρ : LipschitzWith Λ ρ)
    (center : I → P) (D : I → ℝ) {Δ : ℝ} (hΔ : 1 ≤ Δ)
    (hD : ∀ i, D i = 200 ∨ D i = 100 * Δ ∨ D i = 1000000 * Δ)
    (hsmall : (Λ : ℝ) * (1000000 * Δ) ≤ 1 / 4)
    (hpos : ∀ i, 0 < ρ (center i))
    (ζ : ∀ i, ball (center i) (D i * ρ (center i)) → ℝ)
    (marker : I → X → ℝ)
    (hmarker : ∀ i p, marker i (f p) = ρ (center i) *
      (Subtype.val : ball (center i) (D i * ρ (center i)) → P).extend (ζ i) 0 p)
    (core : I → Set P)
    (hcore : ∀ i, core i ⊆ ball (center i) (D i * ρ (center i)))
    (hplateau : ∀ i p (hp : p ∈ core i), ζ i ⟨p, hcore i hp⟩ = 1)
    (cloud : Set P) (hcover : ∀ p ∈ cloud, ∃ i, p ∈ core i)
    (hlip : ∀ i, LipschitzWith 1 (marker i)) :
    (∀ i p, 0 < marker i (f p) →
      3 * ρ (center i) / 4 ≤ ρ p ∧ ρ p ≤ 5 * ρ (center i) / 4) ∧
    (∀ x ∈ f '' cloud, ∃ i, marker i x = ρ (center i)) ∧
    (∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 / 2 → ∀ p q : P,
      f p ∈ f '' cloud → f q ∈ f '' cloud →
      |σ * ρ q - σ * ρ p| ≤ 2 * (dist (f q) (f p) + σ * ρ p)) ∧
    (∀ σ L' : ℝ, 0 ≤ σ → 0 ≤ L' → L' * σ ≤ 1 / 5 → ∀ p q : P,
      f p ∈ f '' cloud → f q ∈ f '' cloud →
      dist (f q) (f p) ≤ L' * max (σ * ρ q) (σ * ρ p) →
      (3 / 5 : ℝ) * ρ p ≤ ρ q ∧ ρ q ≤ (5 / 3 : ℝ) * ρ p) := by
  have hbase := retained_marker_scale_binding f ρ hρ center D Δ hΔ hD hsmall hpos
    ζ marker hmarker core hcore hplateau cloud hcover
  have hfull : ∀ x ∈ f '' cloud, ∃ i, marker i x = ρ (center i) := by
    rintro x ⟨p, hp, rfl⟩
    exact hbase.2.1 p hp
  refine ⟨hbase.1, hfull, ?_, ?_⟩
  · intro σ hσ hσhalf p q hp hq
    let P' := {z : P // f z ∈ f '' cloud}
    have hrad := radius_control_of_retained_markers
      (P := P') (X := X) (I := I) (f := fun z : P' => f z.1) (ρ := fun z : P' => ρ z.1)
      (marker := marker) (R := fun i => ρ (center i)) (hR := hpos) (hmarker := hlip)
      (hfull := fun z => hfull (f z.1) z.2) (hsupport := fun i z hz => hbase.1 i z.1 hz)
      hσ hσhalf ⟨p, hp⟩ ⟨q, hq⟩
    simpa only [dist_comm] using hrad
  · intro σ L' hσ hL' hLσ p q hp hq hd
    obtain ⟨i, hi⟩ := hfull (f p) hp
    obtain ⟨j, hj⟩ := hfull (f q) hq
    exact DifferentialGeometry.Geometry.Metric.scale_ratio_of_any_preimages f ρ marker (fun i => ρ (center i)) hpos hlip
      hbase.1 hσ hL' hLσ hi hj hd

end DifferentialGeometry.Geometry.Metric
