module

public import DifferentialGeometry.Geometry.Curvature.RadialCurvatureSelection

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Geometry.Curvature

theorem exists_time_weighted_radial_selection {P : Type*} (T T₀ : Set P) (time R d : P → ℝ) {a κ C B r m : ℝ}
    (hκ : 0 < κ) (hC : 0 < C) (hB : 0 < B) (hm : 0 < m) (hT₀ : T₀ ⊆ T)
    (hT : ∀ p ∈ T, a < time p ∧ 0 ≤ d p ∧ d p < r)
    (hT₀m : ∀ p ∈ T₀, d p + m ≤ r) (hbdd : BddAbove (R '' T))
    (hseed : ∃ p ∈ T₀, C * κ + B / (time p - a) < R p) :
    ∃ x ∈ T, C * κ + B / (time x - a) < R x ∧ C * κ * m ^ 2 / 2 < R x * (r - d x) ^ 2 ∧
      (∀ p ∈ T, C * κ + B / (time p - a) < R p →
        R p * (r - d p) ^ 2 < 2 * (R x * (r - d x) ^ 2)) ∧
      ∀ p ∈ T, time x - B / (2 * R x) ≤ time p → d p ≤ d x + (r - d x) / 4 →
        R p ≤ 4 * R x := by
  classical
  set S : Set P := {p | p ∈ T ∧ C * κ + B / (time p - a) < R p} with hS
  have hRpos (p : P) (hp : p ∈ S) : 0 < R p := by
    have ht := (hT p hp.1).1
    have h1 : 0 < B / (time p - a) := div_pos hB (sub_pos.mpr ht)
    have h2 : 0 < C * κ := mul_pos hC hκ
    linarith [hp.2]
  have hgeom : ∀ p ∈ S, 0 < R p ∧ 0 ≤ d p ∧ d p < r := fun p hp =>
    ⟨hRpos p hp, (hT p hp.1).2.1, (hT p hp.1).2.2⟩
  have hQ : BddAbove (R '' S) := hbdd.mono (image_mono fun p hp => hp.1)
  have hΛ : 0 < C * κ * m ^ 2 := by positivity
  obtain ⟨p₀, hp₀, hbad₀⟩ := hseed
  have hseed' : ∃ x ∈ S, C * κ * m ^ 2 ≤ R x * (r - d x) ^ 2 := by
    refine ⟨p₀, ⟨hT₀ hp₀, hbad₀⟩, ?_⟩
    have ht := (hT p₀ (hT₀ hp₀)).1
    have h1 : 0 < B / (time p₀ - a) := div_pos hB (sub_pos.mpr ht)
    have hRC : C * κ ≤ R p₀ := by linarith
    have hmr : m ^ 2 ≤ (r - d p₀) ^ 2 :=
      pow_le_pow_left₀ hm.le (by linarith [hT₀m p₀ hp₀]) 2
    exact mul_le_mul hRC hmr (sq_nonneg _) (by linarith [mul_pos hC hκ])
  obtain ⟨x, hx, hscore, hmax, hnear, -⟩ :=
    DifferentialGeometry.Geometry.Curvature.exists_weighted_radial_selection
      S R d hΛ hQ hgeom hseed'
  have hxS : C * κ + B / (time x - a) < R x := hx.2
  have hxg := hgeom x hx
  have htx : a < time x := (hT x hx.1).1
  have hage : B ≤ R x * (time x - a) := by
    have h := (div_lt_iff₀ (sub_pos.mpr htx)).mp (show B / (time x - a) < R x by
      have : 0 < C * κ := mul_pos hC hκ
      linarith)
    linarith
  have hCk : C * κ < R x := by
    have : 0 < B / (time x - a) := div_pos hB (sub_pos.mpr htx)
    linarith
  refine ⟨x, hx.1, hxS, hscore, ?_, ?_⟩
  · intro p hp hpbad
    exact hmax p ⟨hp, hpbad⟩
  · intro p hp hwin hdp
    by_cases hpS : C * κ + B / (time p - a) < R p
    · exact hnear p ⟨hp, hpS⟩ hdp
    · have hpR : R p ≤ C * κ + B / (time p - a) := le_of_not_gt hpS
      have htp : a < time p := (hT p hp).1
      have hcut : B / (time p - a) * (time p - a) ≤ B := by
        rw [div_mul_cancel₀ _ (sub_pos.mpr htp).ne']
      have h2 := scalar_le_two_of_age_cutoff hB hxg.1 hage hwin hcut
      linarith

end DifferentialGeometry.Geometry.Curvature
