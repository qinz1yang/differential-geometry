import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Semicontinuity.Basic
import DifferentialGeometry.Analysis.Calculus.Rademacher
import DifferentialGeometry.Analysis.Calculus.Taylor
import DifferentialGeometry.Analysis.Calculus.LocalExtr.SmoothTest

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Viscosity

theorem exists_smooth_upper_test_near_differentiable_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hu : UpperSemicontinuousOn u Ω)
    {x : E} (hx : x ∈ Ω) (hd : DifferentiableAt ℝ u x)
    {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ Metric.ball x r ∩ Ω, ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧
      IsLocalMax (fun z => u z - φ z) y ∧ ‖fderiv ℝ φ y - fderiv ℝ u x‖ < r :=
  DifferentialGeometry.Analysis.Calculus.exists_contDiff_isLocalMax_fderiv_near hΩ hu hx hd hr

theorem exists_smooth_lower_test_near_differentiable_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hu : LowerSemicontinuousOn u Ω)
    {x : E} (hx : x ∈ Ω) (hd : DifferentiableAt ℝ u x)
    {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ Metric.ball x r ∩ Ω, ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧
      IsLocalMin (fun z => u z - φ z) y ∧ ‖fderiv ℝ φ y - fderiv ℝ u x‖ < r := by
  have hu' : UpperSemicontinuousOn (-u) Ω := by
    intro z hz a ha
    filter_upwards [hu z hz (-a) (by dsimp at ha; linarith)] with w hw
    change -u w < a
    linarith
  obtain ⟨y, hy, φ, hφ, hm, hp⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_contDiff_isLocalMax_fderiv_near hΩ hu' hx hd.neg hr
  refine ⟨y, hy, -φ, hφ.neg, ?_, ?_⟩
  · filter_upwards [hm] with z hz
    dsimp only [Pi.neg_apply] at *
    linarith
  · rw [fderiv_neg]
    rw [fderiv_neg, sub_neg_eq_add] at hp
    have heq : -fderiv ℝ φ y - fderiv ℝ u x = -(fderiv ℝ φ y + fderiv ℝ u x) := by abel
    simpa only [heq, norm_neg] using hp

theorem second_order_le_zero_of_upper_tests_of_isLittleO
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} {x : E}
    {p : E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : B.flip = B)
    (htaylor : (fun y => u y - u x - p (y - x) - (1 / 2 : ℝ) * B (y - x) (y - x))
      =o[𝓝 x] (fun y => ‖y - x‖ ^ 2))
    {H : (E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ}
    (hsub : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      IsLocalMax (fun z => u z - φ z) x → H (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x) ≤ 0)
    (hH : LowerSemicontinuousAt (fun z : (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) => H z.1 z.2)
      (p, B)) :
    H p B ≤ 0 := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFunL.trans
      (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin (Module.finrank ℝ E))).symm
  let Q : E →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.precomp ℝ e.toContinuousLinearMap).comp
      ((innerSL ℝ).comp e.toContinuousLinearMap)
  have hQ : Q.flip = Q := by
    ext v w
    change inner ℝ (e w) (e v) = inner ℝ (e v) (e w)
    exact real_inner_comm (e v) (e w)
  have hQdiag (v : E) : Q v v = ‖e v‖ ^ 2 := by
    change inner ℝ (e v) (e v) = ‖e v‖ ^ 2
    exact real_inner_self_eq_norm_sq _
  let C := (‖e.symm.toContinuousLinearMap‖ + 1) ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound (v : E) : ‖v‖ ^ 2 ≤ C * Q v v := by
    rw [hQdiag]
    have hn : ‖v‖ ≤ (‖e.symm.toContinuousLinearMap‖ + 1) * ‖e v‖ := by
      calc
        ‖v‖ = ‖e.symm (e v)‖ := by rw [e.symm_apply_apply]
        _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e v‖ := e.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ (‖e.symm.toContinuousLinearMap‖ + 1) * ‖e v‖ := by gcongr; linarith
    have hs := pow_le_pow_left₀ (norm_nonneg v) hn 2
    simpa only [mul_pow, C] using hs
  have htest (ε : ℝ) (hε : 0 < ε) : H p (B + (2 * ε) • Q) ≤ 0 := by
    let φ := fun y => u x + p (y - x) + (1 / 2 : ℝ) * (B + (2 * ε) • Q) (y - x) (y - x)
    have hsym : (B + (2 * ε) • Q).flip = B + (2 * ε) • Q := by
      ext v w
      simp only [ContinuousLinearMap.flip_apply, add_apply, smul_apply, smul_eq_mul]
      rw [show B w v = B v w from congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A v w) hB,
        show Q w v = Q v w from congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A v w) hQ]
    obtain ⟨hφ, hφx, hφd⟩ := DifferentialGeometry.Analysis.second_order_polynomial_derivatives
      x (u x) p (B + (2 * ε) • Q) hsym
    simp only [smul_eq_mul] at hφ hφx hφd
    have hφD := (hφd x).1
    have hφDD := (hφd x).2
    simp only [sub_self, map_zero, add_zero] at hφD
    change ContDiff ℝ (⊤ : ℕ∞) φ at hφ
    change φ x = u x at hφx
    change fderiv ℝ φ x = p at hφD
    change fderiv ℝ (fderiv ℝ φ) x = B + (2 * ε) • Q at hφDD
    have hm : IsLocalMax (fun z => u z - φ z) x := by
      have he := htaylor.def (div_pos hε hC)
      filter_upwards [he] with y hy
      change u y - φ y ≤ u x - φ x
      rw [hφx, sub_self]
      have hrem : u y - u x - p (y - x) - (1 / 2 : ℝ) * B (y - x) (y - x) ≤
          (ε / C) * ‖y - x‖ ^ 2 := by
        apply (le_abs_self _).trans
        simpa only [Real.norm_eq_abs, norm_pow, norm_norm, abs_norm] using hy
      have hquad : (ε / C) * ‖y - x‖ ^ 2 ≤ ε * Q (y - x) (y - x) := by
        calc
          (ε / C) * ‖y - x‖ ^ 2 ≤ (ε / C) * (C * Q (y - x) (y - x)) :=
            mul_le_mul_of_nonneg_left (hbound _) (div_pos hε hC).le
          _ = ε * Q (y - x) (y - x) := by field_simp
      simp only [φ, add_apply, smul_apply, smul_eq_mul]
      linarith
    simpa only [hφD, hφDD] using hsub φ hφ hm
  by_contra hn
  have hp : 0 < H p B := lt_of_not_ge hn
  have hJ : ContinuousAt (fun ε : ℝ => (p, B + (2 * ε) • Q)) 0 := by fun_prop
  have hnear : ∀ᶠ ε : ℝ in 𝓝 0, 0 < H p (B + (2 * ε) • Q) := by
    have hh : ∀ᶠ z in 𝓝 (p, B), 0 < H z.1 z.2 := hH 0 hp
    have hJ' : Filter.Tendsto (fun ε : ℝ => (p, B + (2 * ε) • Q)) (𝓝 0) (𝓝 (p, B)) := by
      simpa only [ContinuousAt, mul_zero, zero_smul, add_zero] using hJ
    exact hJ' hh
  obtain ⟨ε, hε, hpos⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
    (nhdsWithin_le_nhds hnear)).exists
  exact (not_lt_of_ge (htest ε hε)) hpos

theorem second_order_le_zero_of_upper_tests_of_differentiableAt_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} {x : E}
    (hu : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y)
    (hdu : DifferentiableAt ℝ (fderiv ℝ u) x)
    {H : (E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ}
    (hsub : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      IsLocalMax (fun z => u z - φ z) x → H (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x) ≤ 0)
    (hH : LowerSemicontinuousAt (fun z : (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) => H z.1 z.2)
      (fderiv ℝ u x, fderiv ℝ (fderiv ℝ u) x)) :
    H (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ u) x) ≤ 0 := by
  have hu' : ∀ᶠ y in 𝓝 x, HasFDerivAt u (fderiv ℝ u y) y := hu.mono (fun _ h => h.hasFDerivAt)
  have hB : (fderiv ℝ (fderiv ℝ u) x).flip = fderiv ℝ (fderiv ℝ u) x := by
    ext v w
    exact (second_derivative_symmetric_of_eventually_of_real hu' hdu.hasFDerivAt v w).symm
  apply second_order_le_zero_of_upper_tests_of_isLittleO hB ?_ hsub hH
  simpa only [smul_eq_mul] using
    DifferentialGeometry.Analysis.second_order_taylor_isLittleO hu' hdu.hasFDerivAt

theorem ae_second_order_le_zero_of_upper_tests_of_locallyLipschitzOn_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
    {u : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hu : DifferentiableOn ℝ u Ω)
    (hdu : LocallyLipschitzOn Ω (fderiv ℝ u))
    {H : E → (E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ}
    (hsub : ∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      IsLocalMax (fun z => u z - φ z) x → H x (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x) ≤ 0)
    (hH : ∀ x ∈ Ω, LowerSemicontinuous
      (fun z : (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) => H x z.1 z.2)) :
    ∀ᵐ x ∂μ.restrict Ω, H x (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ u) x) ≤ 0 := by
  filter_upwards [hdu.ae_differentiableAt hΩ, MeasureTheory.ae_restrict_mem hΩ.measurableSet]
    with x hx hxΩ
  apply second_order_le_zero_of_upper_tests_of_differentiableAt_fderiv ?_ hx (hsub x hxΩ)
    (hH x hxΩ _)
  filter_upwards [hΩ.mem_nhds hxΩ] with y hy
  exact (hu y hy).differentiableAt (hΩ.mem_nhds hy)

end DifferentialGeometry.Analysis.Viscosity
