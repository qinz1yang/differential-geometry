import DifferentialGeometry.Geometry.Metric.OriginalPacketScaleBindings

set_option autoImplicit false

noncomputable section

open Set Metric

namespace DifferentialGeometry.MetricGeometry

private theorem scale_ratio_of_close_projected_preimages
    {P X I : Type*} [PseudoMetricSpace X]
    (f : P → X) (ρ : P → ℝ) (marker : I → X → ℝ) (R : I → ℝ)
    (hR : ∀ i, 0 < R i) (hLip : ∀ i, LipschitzWith 1 (marker i))
    (hAS : ∀ i p, 0 < marker i (f p) → 3 * R i / 4 ≤ ρ p ∧ ρ p ≤ 5 * R i / 4)
    {σ L' : ℝ} (hσ : 0 ≤ σ) (hL' : 0 ≤ L') (hLσ : L' * σ ≤ 1 / 5) {p q : P} {i j : I}
    (hi : marker i (f p) = R i) (hj : marker j (f q) = R j)
    (hd : dist (f q) (f p) ≤ L' * max (σ * ρ q) (σ * ρ p)) :
    (3 / 5 : ℝ) * ρ p ≤ ρ q ∧ ρ q ≤ (5 / 3 : ℝ) * ρ p := by
  have hp := hAS i p (by rw [hi]; exact hR i)
  have hq := hAS j q (by rw [hj]; exact hR j)
  have hshort : ∀ k, R i ≤ R k → R j ≤ R k → dist (f q) (f p) ≤ R k / 4 := by
    intro k hik hjk
    have hmax : max (σ * ρ q) (σ * ρ p) ≤ σ * (5 * R k / 4) :=
      max_le (mul_le_mul_of_nonneg_left (by linarith [hq.2]) hσ)
        (mul_le_mul_of_nonneg_left (by linarith [hp.2]) hσ)
    calc dist (f q) (f p) ≤ L' * (σ * (5 * R k / 4)) :=
          hd.trans (mul_le_mul_of_nonneg_left hmax hL')
      _ = (L' * σ) * (5 * R k / 4) := by ring
      _ ≤ 1 / 5 * (5 * R k / 4) := mul_le_mul_of_nonneg_right hLσ (by linarith [hR k])
      _ = R k / 4 := by ring
  have hcommon : ∃ k, 3 * R k / 4 ≤ ρ p ∧ ρ p ≤ 5 * R k / 4 ∧
      3 * R k / 4 ≤ ρ q ∧ ρ q ≤ 5 * R k / 4 := by
    rcases le_total (R j) (R i) with hji | hij
    · have hd' := hshort i le_rfl hji
      have hm := (hLip i).dist_le_mul (f q) (f p)
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at hm
      have hpos : 0 < marker i (f q) := by
        have := (abs_le.mp hm).1
        linarith [hR i]
      exact ⟨i, hp.1, hp.2, hAS i q hpos⟩
    · have hd' := hshort j hij le_rfl
      have hm := (hLip j).dist_le_mul (f q) (f p)
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at hm
      have hpos : 0 < marker j (f p) := by
        have := (abs_le.mp hm).2
        linarith [hR j]
      exact ⟨j, (hAS j p hpos).1, (hAS j p hpos).2, hq.1, hq.2⟩
  obtain ⟨k, h1, h2, h3, h4⟩ := hcommon
  constructor <;> linarith [hR k]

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
  have hbase := original_packet_marker_scale_binding f ρ hρ center D Δ hΔ hD hsmall hpos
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
    exact scale_ratio_of_close_projected_preimages f ρ marker (fun i => ρ (center i)) hpos hlip
      hbase.1 hσ hL' hLσ hi hj hd

end DifferentialGeometry.MetricGeometry
