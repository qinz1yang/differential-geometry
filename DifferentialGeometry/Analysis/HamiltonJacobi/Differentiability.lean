import DifferentialGeometry.Analysis.Viscosity.Differentiability
import DifferentialGeometry.Analysis.Viscosity.FirstOrder

open Set Filter MeasureTheory
open scoped Topology

namespace DifferentialGeometry.Analysis.HamiltonJacobi

theorem le_zero_of_upper_tests_of_differentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hu : UpperSemicontinuousOn u Ω)
    {H : E → ℝ → (E →L[ℝ] ℝ) → ℝ}
    (hsub : ∀ y ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      IsLocalMax (fun z => u z - φ z) y → H y (u y) (fderiv ℝ φ y) ≤ 0)
    {x : E} (hx : x ∈ Ω) (hd : DifferentiableAt ℝ u x)
    (hH : LowerSemicontinuousAt (fun q : E × ℝ × (E →L[ℝ] ℝ) => H q.1 q.2.1 q.2.2)
      (x, u x, fderiv ℝ u x)) :
    H x (u x) (fderiv ℝ u x) ≤ 0 := by
  exact Viscosity.subsolution_le_zero_of_differentiableAt hΩ hu hsub hx hd hH


theorem nonneg_of_lower_tests_of_differentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hu : LowerSemicontinuousOn u Ω)
    {H : E → ℝ → (E →L[ℝ] ℝ) → ℝ}
    (hsuper : ∀ y ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      IsLocalMin (fun z => u z - φ z) y → 0 ≤ H y (u y) (fderiv ℝ φ y))
    {x : E} (hx : x ∈ Ω) (hd : DifferentiableAt ℝ u x)
    (hH : UpperSemicontinuousAt (fun q : E × ℝ × (E →L[ℝ] ℝ) => H q.1 q.2.1 q.2.2)
      (x, u x, fderiv ℝ u x)) :
    0 ≤ H x (u x) (fderiv ℝ u x) := by
  let H' : E → ℝ → (E →L[ℝ] ℝ) → ℝ := fun y r p => -H y (-r) (-p)
  let J : E × ℝ × (E →L[ℝ] ℝ) → E × ℝ × (E →L[ℝ] ℝ) :=
    fun q => (q.1, -q.2.1, -q.2.2)
  have hneg : LowerSemicontinuousAt
      (fun z : E × ℝ × (E →L[ℝ] ℝ) => -H z.1 z.2.1 z.2.2)
      (x, u x, fderiv ℝ u x) := by
    intro a ha
    filter_upwards [hH (-a) (by linarith)] with z hz
    linarith
  have hLower : LowerSemicontinuousAt
      (fun q : E × ℝ × (E →L[ℝ] ℝ) => H' q.1 q.2.1 q.2.2)
      (x, (-u) x, -fderiv ℝ u x) := by
    intro a ha
    have hp : a < -H x (u x) (fderiv ℝ u x) := by
      simpa only [H', Pi.neg_apply, neg_neg] using ha
    have hJ : ContinuousAt J (x, (-u) x, -fderiv ℝ u x) := by
      dsimp only [J]
      fun_prop
    have hJp : J (x, (-u) x, -fderiv ℝ u x) = (x, u x, fderiv ℝ u x) := by
      simp only [J, Pi.neg_apply, neg_neg]
    filter_upwards [hJ.eventually (hJp ▸ hneg a hp)] with q hq
    simpa only [H', J, Pi.neg_apply, neg_neg] using hq
  have h := Viscosity.subsolution_le_zero_of_differentiableAt hΩ hu.neg (H := H') ?_ hx hd.neg
    (by simpa only [fderiv_neg] using hLower)
  · simpa only [H', Pi.neg_apply, fderiv_neg, neg_neg, neg_nonpos] using h
  · intro y hy φ hφ hm
    have hmin : IsLocalMin (fun z => u z - (-φ) z) y := by
      filter_upwards [hm] with z hz
      dsimp only [Pi.neg_apply] at hz ⊢
      linarith
    have hs := hsuper y hy (-φ) hφ.neg hmin
    rw [fderiv_neg] at hs
    dsimp only [H']
    have hneg0 : -H y (u y) (-fderiv ℝ φ y) ≤ 0 := by
      simpa only [Pi.neg_apply, neg_neg] using neg_nonpos.mpr hs
    simpa only [Pi.neg_apply, neg_neg] using hneg0


theorem eq_zero_of_tests_of_differentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hu : ContinuousOn u Ω)
    {H : E → ℝ → (E →L[ℝ] ℝ) → ℝ}
    (hsub : ∀ y ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      IsLocalMax (fun z => u z - φ z) y → H y (u y) (fderiv ℝ φ y) ≤ 0)
    (hsuper : ∀ y ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      IsLocalMin (fun z => u z - φ z) y → 0 ≤ H y (u y) (fderiv ℝ φ y))
    {x : E} (hx : x ∈ Ω) (hd : DifferentiableAt ℝ u x)
    (hH : ContinuousAt (fun q : E × ℝ × (E →L[ℝ] ℝ) => H q.1 q.2.1 q.2.2)
      (x, u x, fderiv ℝ u x)) :
    H x (u x) (fderiv ℝ u x) = 0 := by
  exact le_antisymm
    (le_zero_of_upper_tests_of_differentiableAt hΩ hu.upperSemicontinuousOn hsub hx hd
      hH.lowerSemicontinuousAt)
    (nonneg_of_lower_tests_of_differentiableAt hΩ hu.lowerSemicontinuousOn hsuper hx hd
      hH.upperSemicontinuousAt)


section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {u : E → ℝ} {Ω : Set E} {H : E → ℝ → (E →L[ℝ] ℝ) → ℝ}

theorem ae_le_zero_of_upper_tests_of_locallyLipschitzOn
    (hΩ : IsOpen Ω) (hu : LocallyLipschitzOn Ω u)
    (hsub : ∀ y ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      IsLocalMax (fun z => u z - φ z) y → H y (u y) (fderiv ℝ φ y) ≤ 0)
    (hH : LowerSemicontinuousOn (fun q : E × ℝ × (E →L[ℝ] ℝ) => H q.1 q.2.1 q.2.2)
      (Ω ×ˢ univ)) :
    ∀ᵐ x ∂μ.restrict Ω, H x (u x) (fderiv ℝ u x) ≤ 0 := by
  exact Viscosity.ae_subsolution_le_zero_of_locallyLipschitzOn hΩ hu hsub hH


theorem ae_nonneg_of_lower_tests_of_locallyLipschitzOn
    (hΩ : IsOpen Ω) (hu : LocallyLipschitzOn Ω u)
    (hsuper : ∀ y ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      IsLocalMin (fun z => u z - φ z) y → 0 ≤ H y (u y) (fderiv ℝ φ y))
    (hH : UpperSemicontinuousOn (fun q : E × ℝ × (E →L[ℝ] ℝ) => H q.1 q.2.1 q.2.2)
      (Ω ×ˢ univ)) :
    ∀ᵐ x ∂μ.restrict Ω, 0 ≤ H x (u x) (fderiv ℝ u x) := by
  let H' : E → ℝ → (E →L[ℝ] ℝ) → ℝ := fun y r p => -H y (-r) (-p)
  have hH' : LowerSemicontinuousOn
      (fun q : E × ℝ × (E →L[ℝ] ℝ) => H' q.1 q.2.1 q.2.2) (Ω ×ˢ univ) := by
    intro q hq
    have hq' : (q.1, -q.2.1, -q.2.2) ∈ Ω ×ˢ univ := ⟨hq.1, mem_univ _⟩
    have hUpper : UpperSemicontinuousAt
        (fun z : E × ℝ × (E →L[ℝ] ℝ) => H z.1 z.2.1 z.2.2)
        (q.1, -q.2.1, -q.2.2) := by
      intro a ha
      have hh := hH (q.1, -q.2.1, -q.2.2) hq' a ha
      rwa [(hΩ.prod isOpen_univ).nhdsWithin_eq hq'] at hh
    have hL : LowerSemicontinuousAt
        (fun z : E × ℝ × (E →L[ℝ] ℝ) => -H z.1 z.2.1 z.2.2)
        (q.1, -q.2.1, -q.2.2) := by
      intro a ha
      filter_upwards [hUpper (-a) (by linarith)] with z hz
      linarith
    have hJ : ContinuousAt
        (fun z : E × ℝ × (E →L[ℝ] ℝ) => (z.1, -z.2.1, -z.2.2)) q := by
      fun_prop
    have hcomp : LowerSemicontinuousAt
        (fun z : E × ℝ × (E →L[ℝ] ℝ) => H' z.1 z.2.1 z.2.2) q := by
      intro a ha
      have hp : a < -H q.1 (-q.2.1) (-q.2.2) := by
        simpa only [H', Pi.neg_apply, neg_neg] using ha
      filter_upwards [hJ.eventually (hL a hp)] with z hz
      simpa only [H', Pi.neg_apply, neg_neg] using hz
    exact hcomp.lowerSemicontinuousWithinAt _
  have h := Viscosity.ae_subsolution_le_zero_of_locallyLipschitzOn (μ := μ) hΩ hu.neg (H := H') ?_ hH'
  · filter_upwards [h] with x hx
    simpa only [H', Pi.neg_apply, fderiv_neg, neg_neg, neg_nonpos] using hx
  · intro y hy φ hφ hm
    have hmin : IsLocalMin (fun z => u z - (-φ) z) y := by
      filter_upwards [hm] with z hz
      dsimp only [Pi.neg_apply] at hz ⊢
      linarith
    have hs := hsuper y hy (-φ) hφ.neg hmin
    rw [fderiv_neg] at hs
    dsimp only [H']
    have hneg0 : -H y (u y) (-fderiv ℝ φ y) ≤ 0 := by
      simpa only [Pi.neg_apply, neg_neg] using neg_nonpos.mpr hs
    simpa only [Pi.neg_apply, neg_neg] using hneg0


theorem ae_eq_zero_of_tests_of_locallyLipschitzOn
    (hΩ : IsOpen Ω) (hu : LocallyLipschitzOn Ω u)
    (hsub : ∀ y ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      IsLocalMax (fun z => u z - φ z) y → H y (u y) (fderiv ℝ φ y) ≤ 0)
    (hsuper : ∀ y ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      IsLocalMin (fun z => u z - φ z) y → 0 ≤ H y (u y) (fderiv ℝ φ y))
    (hH : ContinuousOn (fun q : E × ℝ × (E →L[ℝ] ℝ) => H q.1 q.2.1 q.2.2) (Ω ×ˢ univ)) :
    ∀ᵐ x ∂μ.restrict Ω, H x (u x) (fderiv ℝ u x) = 0 := by
  filter_upwards [ae_le_zero_of_upper_tests_of_locallyLipschitzOn hΩ hu hsub hH.lowerSemicontinuousOn,
    ae_nonneg_of_lower_tests_of_locallyLipschitzOn hΩ hu hsuper hH.upperSemicontinuousOn] with x hle hge
  exact le_antisymm hle hge


end

end DifferentialGeometry.Analysis.HamiltonJacobi
