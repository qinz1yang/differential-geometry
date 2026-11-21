module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Semicontinuity.Basic
public import DifferentialGeometry.Analysis.Calculus.ContDiff.Lipschitz
public import DifferentialGeometry.Analysis.Calculus.LocalExtr.SmoothTest
public import DifferentialGeometry.Analysis.Calculus.Rademacher
public import DifferentialGeometry.Analysis.Calculus.SecondDerivative.Equiv
public import DifferentialGeometry.Analysis.Calculus.Taylor
public import DifferentialGeometry.Analysis.Convex.Distribution
public import DifferentialGeometry.Analysis.Integration.Integral.CompactSupport
public import DifferentialGeometry.Analysis.Viscosity.SupConvolution

@[expose] public section
section

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Viscosity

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
end
end

noncomputable section

open MeasureTheory Set
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis.Viscosity

theorem distribution_le_of_upper_tests_of_locallyLipschitzOn_fderiv
    {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype ι] [Fintype κ] {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : DifferentiableOn ℝ u Ω) (hdu : LocallyLipschitzOn Ω (fderiv ℝ u))
    {a : ι → E → ℝ} {b : κ → E → ℝ} {c r : E → ℝ}
    (ha : ∀ i, ContDiffOn ℝ 2 (a i) Ω) (hb : ∀ j, ContDiffOn ℝ 1 (b j) Ω)
    (hc : LocallyIntegrableOn c Ω μ) (hr : LocallyIntegrableOn r Ω μ) (v w : ι → E) (z : κ → E)
    (hsub : ∀ x ∈ Ω, ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      IsLocalMax (fun y => u y - ψ y) x →
      -(∑ i, a i x * fderiv ℝ (fderiv ℝ ψ) x (v i) (w i)) +
        (∑ j, b j x * fderiv ℝ ψ x (z j)) + c x * u x ≤ r x)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) (hφ0 : ∀ x, 0 ≤ φ x) :
    -(∑ i, ∫ x in Ω, u x * fderiv ℝ (fderiv ℝ (fun y => a i y * φ y)) x (w i) (v i) ∂μ) -
      (∑ j, ∫ x in Ω, u x * fderiv ℝ (fun y => b j y * φ y) x (z j) ∂μ) +
      (∫ x in Ω, (c x * u x - r x) * φ x ∂μ) ≤ 0 := by
  have hu1 : ContDiffOn ℝ 1 u Ω := by
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hΩ).mpr
    exact ⟨hu, by norm_num, contDiffOn_zero.mpr hdu.continuousOn⟩
  have htesta (i : ι) : ContDiff ℝ 2 (fun x => a i x * φ x) :=
    ((ha i).mul hφ.contDiffOn).contDiff_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans hφs)
  have htestb (j : κ) : ContDiff ℝ 1 (fun x => b j x * φ x) :=
    ((hb j).mul (hφ.of_le (by norm_num)).contDiffOn).contDiff_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans hφs)
  have hAe : ∀ᵐ x ∂μ.restrict Ω,
      -(∑ i, a i x * fderiv ℝ (fderiv ℝ u) x (v i) (w i)) +
        (∑ j, b j x * fderiv ℝ u x (z j)) + c x * u x - r x ≤ 0 := by
    apply ae_second_order_le_zero_of_upper_tests_of_locallyLipschitzOn_fderiv hΩ hu hdu
      (H := fun x p B => -(∑ i, a i x * B (v i) (w i)) + (∑ j, b j x * p (z j)) +
        c x * u x - r x)
    · intro x hx ψ hψ hm
      exact sub_nonpos.mpr (hsub x hx ψ hψ hm)
    · intro x hx
      exact (by fun_prop : Continuous (fun pair : (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) =>
        -(∑ i, a i x * pair.2 (v i) (w i)) + (∑ j, b j x * pair.1 (z j)) +
          c x * u x - r x)).lowerSemicontinuous
  have hintA (i : ι) : IntegrableOn
      (fun x => a i x * fderiv ℝ (fderiv ℝ u) x (v i) (w i) * φ x) Ω μ := by
    have h := (hdu.integrable_fderiv_fderiv_mul_of_hasCompactSupport (μ := μ) hΩ
      (htesta i).continuous hφc.mul_left (tsupport_mul_subset_right.trans hφs) (v i) (w i)).integrableOn (s := Ω)
    convert h using 1
    ext x
    ring
  have hintB (j : κ) : IntegrableOn (fun x => b j x * fderiv ℝ u x (z j) * φ x) Ω μ := by
    have hcont : ContinuousOn (fun x => b j x * fderiv ℝ u x (z j)) Ω :=
      (hb j).continuousOn.mul (hdu.continuousOn.clm_apply continuousOn_const)
    exact ((hcont.mul hφ.continuous.continuousOn).continuous_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans hφs)).integrable_of_hasCompactSupport
        hφc.mul_left |>.integrableOn
  have hintC : IntegrableOn (fun x => (c x * u x - r x) * φ x) Ω μ := by
    have hup : Continuous (fun x => u x * φ x) :=
      (hu.continuousOn.mul hφ.continuous.continuousOn).continuous_of_tsupport_subset hΩ
        (tsupport_mul_subset_right.trans hφs)
    have h₁ := hc.integrable_smul_right_of_hasCompactSupport hup hφc.mul_left
      (tsupport_mul_subset_right.trans hφs)
    have h₂ := hr.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc hφs
    convert (h₁.sub h₂).integrableOn using 1
    ext x
    simp only [Pi.sub_apply, smul_eq_mul]
    ring
  have hineq : -(∑ i, ∫ x in Ω, a i x * fderiv ℝ (fderiv ℝ u) x (v i) (w i) * φ x ∂μ) +
      (∑ j, ∫ x in Ω, b j x * fderiv ℝ u x (z j) * φ x ∂μ) +
      (∫ x in Ω, (c x * u x - r x) * φ x ∂μ) ≤ 0 := by
    have hsA := integrable_finsetSum Finset.univ (fun i _ => hintA i)
    have hsB := integrable_finsetSum Finset.univ (fun j _ => hintB j)
    have heq : (∫ x in Ω,
        (-(∑ i, a i x * fderiv ℝ (fderiv ℝ u) x (v i) (w i) * φ x) +
          (∑ j, b j x * fderiv ℝ u x (z j) * φ x)) + (c x * u x - r x) * φ x ∂μ) =
        -(∑ i, ∫ x in Ω, a i x * fderiv ℝ (fderiv ℝ u) x (v i) (w i) * φ x ∂μ) +
          (∑ j, ∫ x in Ω, b j x * fderiv ℝ u x (z j) * φ x ∂μ) +
          (∫ x in Ω, (c x * u x - r x) * φ x ∂μ) := by
      have h₁ := integral_add (hsA.neg.add hsB) hintC
      have h₂ := integral_add hsA.neg hsB
      simp only [Pi.add_apply, Pi.neg_apply] at h₁ h₂
      rw [h₁, h₂, integral_neg, integral_finsetSum Finset.univ (fun i _ => hintA i),
        integral_finsetSum Finset.univ (fun j _ => hintB j)]
    rw [← heq]
    apply integral_nonpos_of_ae
    filter_upwards [hAe] with x hx
    have h := mul_nonpos_of_nonpos_of_nonneg hx (hφ0 x)
    simp only [Pi.zero_apply, sub_mul]
    simp only [add_mul, sub_mul, neg_mul, Finset.sum_mul] at h
    linarith
  have hA (i : ι) : (∫ x in Ω, a i x * fderiv ℝ (fderiv ℝ u) x (v i) (w i) * φ x ∂μ) =
      ∫ x in Ω, u x * fderiv ℝ (fderiv ℝ (fun y => a i y * φ y)) x (w i) (v i) ∂μ := by
    convert integral_fderiv_fderiv_mul_eq_of_locallyLipschitzOn_fderiv (μ := μ) hΩ hu hdu
      (htesta i) hφc.mul_left (tsupport_mul_subset_right.trans hφs) (v i) (w i) using 1
    congr 1
    ext x
    ring
  have hB (j : κ) : (∫ x in Ω, b j x * fderiv ℝ u x (z j) * φ x ∂μ) =
      -∫ x in Ω, u x * fderiv ℝ (fun y => b j y * φ y) x (z j) ∂μ := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_contDiffOn (μ := μ) hΩ hu1
      (htestb j) hφc.mul_left (tsupport_mul_subset_right.trans hφs) (z j)
    have heq : (∫ x in Ω, fderiv ℝ u x (z j) * (b j x * φ x) ∂μ) =
        ∫ x in Ω, b j x * fderiv ℝ u x (z j) * φ x ∂μ := by
      congr 1
      ext x
      ring
    rw [heq] at h
    linarith
  simp_rw [hA, hB, Finset.sum_neg_distrib] at hineq
  simpa only [sub_eq_add_neg] using hineq

theorem distribution_le_of_upper_tests_of_convexOn_add_quadratic
    {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Fintype κ]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (e : Module.Basis ι ℝ E) {u : E → ℝ} (A : E →L[ℝ] E →L[ℝ] ℝ) (hA : A.flip = A)
    (hu : ConvexOn ℝ univ (fun x => u x + (1 / 2 : ℝ) * A x x))
    {Ω : Set E} (hΩ : IsOpen Ω) {V : κ → E → E} {W : E → E} {c r : E → ℝ}
    (hV : ∀ k, ContDiffOn ℝ 2 (V k) Ω) (hW : ContDiffOn ℝ 1 W Ω)
    (hc : LocallyIntegrableOn c Ω μ) (hr : LocallyIntegrableOn r Ω μ)
    (hsub : ∀ x ∈ Ω, ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      IsLocalMax (fun y => u y - ψ y) x →
      -(∑ k, fderiv ℝ (fderiv ℝ ψ) x (V k x) (V k x)) +
        fderiv ℝ ψ x (W x) + c x * u x ≤ r x)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) (hφ0 : ∀ x, 0 ≤ φ x) :
    -(∑ k, ∑ i, ∑ j, ∫ x, u x * fderiv ℝ
        (fderiv ℝ (fun y => e.repr (V k y) i * e.repr (V k y) j * φ y)) x (e j) (e i) ∂μ) -
      (∑ i, ∫ x, u x * fderiv ℝ (fun y => e.repr (W y) i * φ y) x (e i) ∂μ) +
      (∫ x, (c x * u x - r x) * φ x ∂μ) ≤ 0 := by
  classical
  let : FiniteDimensional ℝ E := e.finiteDimensional_of_finite
  have hQ : ContDiff ℝ 2 (fun x => (1 / 2 : ℝ) * A x x) := by fun_prop
  have hlip : LocallyLipschitzOn univ u := by
    have h := (hu.locallyLipschitzOn isOpen_univ).sub
      (hQ.of_le (by norm_num)).locallyLipschitz.locallyLipschitzOn
    simpa only [add_sub_cancel_right] using h
  have huc : Continuous u := continuousOn_univ.mp hlip.continuousOn
  have hj : ∀ᵐ x ∂μ, DifferentiableAt ℝ u x ∧ ∃ B : E →L[ℝ] E →L[ℝ] ℝ,
      B.flip = B ∧ (fun y => u y - u x - fderiv ℝ u x (y - x) -
        (1 / 2 : ℝ) * B (y - x) (y - x)) =o[𝓝 x] (fun y => ‖y - x‖ ^ 2) := by
    have heq : (fun x => u x + (1 / 2 : ℝ) * A x x) -
        (fun x => (1 / 2 : ℝ) * A x x) = u := by funext x; simp
    simpa only [interior_univ, Measure.restrict_univ, heq] using
      hu.alexandrov_sub_contDiffOn (μ := μ) hQ.contDiffOn
  let B (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
    if h : ∃ B : E →L[ℝ] E →L[ℝ] ℝ, B.flip = B ∧
        (fun y => u y - u x - fderiv ℝ u x (y - x) - (1 / 2 : ℝ) * B (y - x) (y - x))
          =o[𝓝 x] (fun y => ‖y - x‖ ^ 2) then h.choose else 0
  have hjet : ∀ᵐ x ∂μ, DifferentiableAt ℝ u x ∧ (B x).flip = B x ∧
      (fun y => u y - u x - fderiv ℝ u x (y - x) - (1 / 2 : ℝ) * B x (y - x) (y - x))
        =o[𝓝 x] (fun y => ‖y - x‖ ^ 2) := by
    filter_upwards [hj] with x hx
    refine ⟨hx.1, ?_⟩
    dsimp only [B]
    rw [dite_eq_left hx.2]
    exact hx.2.choose_spec
  have hBAE : ∀ᵐ x ∂μ, (B x).flip = B x ∧ ∃ p : E →L[ℝ] ℝ,
      (fun y => u y - u x - p (y - x) - (1 / 2 : ℝ) * B x (y - x) (y - x))
        =o[𝓝 x] (fun y => ‖y - x‖ ^ 2) := by
    filter_upwards [hjet] with x hx
    exact ⟨hx.2.1, fderiv ℝ u x, hx.2.2⟩
  have hprincipal (k : κ) := hu.integral_hessian_vector_field_le (μ := μ)
    e A hA hBAE hΩ hφ hφc hφs hφ0 (hV k)
  let ψ (i : ι) : E → ℝ := fun x => e.repr (W x) i * φ x
  have hψ (i : ι) : ContDiff ℝ 1 (ψ i) :=
    (((e.coord i).toContinuousLinearMap.contDiff.comp_contDiffOn hW).mul
      (hφ.of_le (by norm_num)).contDiffOn).contDiff_of_tsupport_subset hΩ
        (tsupport_mul_subset_right.trans hφs)
  have hψc (i : ι) : HasCompactSupport (ψ i) := hφc.mul_left
  have hψs (i : ι) : tsupport (ψ i) ⊆ Ω := tsupport_mul_subset_right.trans hφs
  have hiB (i : ι) : Integrable (fun x => fderiv ℝ u x (e i) * ψ i x) μ := by
    apply (hlip.integrable_lineDeriv_mul_of_hasCompactSupport
      (hψ i).continuous (hψc i) (subset_univ _) (e i)).congr
    filter_upwards [hjet] with x hx
    rw [hx.1.lineDeriv_eq_fderiv]
  have hIBP (i : ι) : (∫ x, fderiv ℝ u x (e i) * ψ i x ∂μ) =
      -∫ x, u x * fderiv ℝ (ψ i) x (e i) ∂μ := by
    have h := integral_mul_fderiv_eq_neg_lineDeriv_mul_of_locallyLipschitzOn
      (μ := μ) (hlip.mono (subset_univ Ω)) (hψ i) (hψc i) (hψs i) (e i)
    have hz₁ (x : E) (hx : x ∉ Ω) : u x * fderiv ℝ (ψ i) x (e i) = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ (ψ i) x (e i))
        (fun h => hx (((tsupport_fderiv_apply_subset ℝ (e i)).trans (hψs i)) h)), mul_zero]
    have hz₂ (x : E) (hx : x ∉ Ω) : lineDeriv ℝ u x (e i) * ψ i x = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (f := ψ i) (fun h => hx (hψs i h)), mul_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz₁,
      setIntegral_eq_integral_of_forall_compl_eq_zero hz₂] at h
    have heq : (∫ x, lineDeriv ℝ u x (e i) * ψ i x ∂μ) =
        ∫ x, fderiv ℝ u x (e i) * ψ i x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hjet] with x hx
      rw [hx.1.lineDeriv_eq_fderiv]
    rw [heq] at h
    linarith
  have hiC : Integrable (fun x => (c x * u x - r x) * φ x) μ := by
    have h₁ := hc.integrable_smul_right_of_hasCompactSupport (huc.mul hφ.continuous)
      hφc.mul_left (tsupport_mul_subset_right.trans hφs)
    have h₂ := hr.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc hφs
    convert h₁.sub h₂ using 1
    ext x
    simp only [Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
    ring
  have hexp (x : E) : fderiv ℝ u x (W x) * φ x =
      ∑ i, fderiv ℝ u x (e i) * ψ i x := by
    conv_lhs => rw [← e.sum_repr (W x)]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [ψ]
    ring
  have hpoint : ∀ᵐ x ∂μ, (-(∑ k, B x (V k x) (V k x)) +
      fderiv ℝ u x (W x) + c x * u x - r x) * φ x ≤ 0 := by
    filter_upwards [hjet] with x hx
    by_cases hxs : x ∈ Ω
    · have h := second_order_le_zero_of_upper_tests_of_isLittleO hx.2.1 hx.2.2
        (H := fun p C => -(∑ k, C (V k x) (V k x)) + p (W x) + c x * u x - r x)
        (fun f hf hm => sub_nonpos.mpr (hsub x hxs f hf hm))
        (by exact (by fun_prop : Continuous
          (fun z : (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) =>
            -(∑ k, z.2 (V k x) (V k x)) + z.1 (W x) + c x * u x - r x)).lowerSemicontinuous.lowerSemicontinuousAt _)
      exact mul_nonpos_of_nonpos_of_nonneg h (hφ0 x)
    · rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun h => hxs (hφs h)), mul_zero]
  have hineq : -(∑ k, ∫ x, B x (V k x) (V k x) * φ x ∂μ) +
      (∑ i, ∫ x, fderiv ℝ u x (e i) * ψ i x ∂μ) +
      (∫ x, (c x * u x - r x) * φ x ∂μ) ≤ 0 := by
    have hsA := integrable_finsetSum Finset.univ (fun k _ => (hprincipal k).1)
    have hsB := integrable_finsetSum Finset.univ (fun i _ => hiB i)
    have heq : (∫ x, (-(∑ k, B x (V k x) (V k x) * φ x) +
        (∑ i, fderiv ℝ u x (e i) * ψ i x)) + (c x * u x - r x) * φ x ∂μ) =
        -(∑ k, ∫ x, B x (V k x) (V k x) * φ x ∂μ) +
        (∑ i, ∫ x, fderiv ℝ u x (e i) * ψ i x ∂μ) +
        (∫ x, (c x * u x - r x) * φ x ∂μ) := by
      have h₁ := integral_add (hsA.neg.add hsB) hiC
      have h₂ := integral_add hsA.neg hsB
      simp only [Pi.add_apply, Pi.neg_apply] at h₁ h₂
      rw [h₁, h₂, integral_neg, integral_finsetSum Finset.univ (fun k _ => (hprincipal k).1),
        integral_finsetSum Finset.univ (fun i _ => hiB i)]
    rw [← heq]
    apply integral_nonpos_of_ae
    filter_upwards [hpoint] with x hx
    rw [sub_mul, add_mul, add_mul, neg_mul, Finset.sum_mul, hexp] at hx
    simp only [Pi.zero_apply, sub_mul]
    linarith
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun k _ => (hprincipal k).2)
  simp_rw [hIBP, Finset.sum_neg_distrib] at hineq
  change -(∑ k, ∑ i, ∑ j, ∫ x, u x * fderiv ℝ
      (fderiv ℝ (fun y => e.repr (V k y) i * e.repr (V k y) j * φ y)) x (e j) (e i) ∂μ) -
    (∑ i, ∫ x, u x * fderiv ℝ (ψ i) x (e i) ∂μ) +
    (∫ x, (c x * u x - r x) * φ x ∂μ) ≤ 0
  linarith

open Filter (Tendsto)
open DifferentialGeometry.Analysis.Convex (supConvolutionOn convexOn_supConvolutionOn_add_norm_sq
  tendstoUniformlyOn_supConvolutionOn_of_lipschitzOnWith)

private theorem distribution_le_of_upper_tests_on_compact
    {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [Fintype κ]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (e : Module.Basis ι ℝ E) {u : E → ℝ} {s Ω : Set E} (hs : IsCompact s) (hsne : s.Nonempty)
    (hΩ : IsOpen Ω) {δ : ℝ} (hδ : 0 < δ) (hball : ∀ x ∈ Ω, Metric.closedBall x δ ⊆ interior s)
    {K : ℝ≥0} (hu : LipschitzOnWith K u s)
    {V : κ → E → E} {W : E → E} {c r : E → ℝ}
    (hV : ∀ k, ContDiffOn ℝ 2 (V k) Ω) (hW : ContDiffOn ℝ 1 W Ω)
    {KV : κ → ℝ≥0} {KW Kc Kr : ℝ≥0}
    (hVL : ∀ k, LipschitzOnWith (KV k) (V k) s) (hWL : LipschitzOnWith KW W s)
    (hc : LipschitzOnWith Kc c s) (hr : LipschitzOnWith Kr r s)
    (hcpos : ∀ x ∈ interior s, 0 ≤ c x)
    (hind : ∀ x ∈ interior s, LinearIndependent ℝ (fun k => V k x))
    (hsub : ∀ x ∈ interior s, ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      IsLocalMax (fun y => u y - ψ y) x →
      -(∑ k, fderiv ℝ (fderiv ℝ ψ) x (V k x) (V k x)) +
        fderiv ℝ ψ x (W x) + c x * u x ≤ r x)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) (hφ0 : ∀ x, 0 ≤ φ x) :
    -(∑ k, ∑ i, ∑ j, ∫ x, u x * fderiv ℝ
        (fderiv ℝ (fun y => e.repr (V k y) i * e.repr (V k y) j * φ y)) x (e j) (e i) ∂μ) -
      (∑ i, ∫ x, u x * fderiv ℝ (fun y => e.repr (W y) i * φ y) x (e i) ∂μ) +
      (∫ x, (c x * u x - r x) * φ x ∂μ) ≤ 0 := by
  let : FiniteDimensional ℝ E := e.finiteDimensional_of_finite
  have hΩs : Ω ⊆ s := fun x hx =>
    interior_subset (hball x hx (Metric.mem_closedBall_self hδ.le))
  have huc : ContinuousOn u Ω := hu.continuousOn.mono hΩs
  have hcc : Continuous (fun x => c x * φ x) :=
    (((hc.continuousOn.mono hΩs).mul hφ.continuous.continuousOn).continuous_of_tsupport_subset
      hΩ (tsupport_mul_subset_right.trans hφs))
  have hrc : Continuous (fun x => r x * φ x) :=
    (((hr.continuousOn.mono hΩs).mul hφ.continuous.continuousOn).continuous_of_tsupport_subset
      hΩ (tsupport_mul_subset_right.trans hφs))
  have hri : Integrable (fun x => r x * φ x) μ := hrc.integrable_of_hasCompactSupport hφc.mul_left
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hu.continuousOn
  let C : ℝ := 4 * (K : ℝ) ^ 2 * (∑ k, (KV k : ℝ) ^ 2) +
    4 * KW * (K : ℝ) ^ 2 + 2 * K * (Kc * M + Kr)
  let U : ℝ → E → ℝ := fun ε => supConvolutionOn s u ε
  let Q : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun ε => ε⁻¹ • innerSL ℝ
  have hQsym (ε : ℝ) : (Q ε).flip = Q ε := by
    ext v w
    change ε⁻¹ * inner ℝ w v = ε⁻¹ * inner ℝ v w
    rw [real_inner_comm]
  have hsem {ε : ℝ} (hε : 0 < ε) :
      ConvexOn ℝ univ (fun x => U ε x + (1 / 2 : ℝ) * Q ε x x) := by
    convert convexOn_supConvolutionOn_add_norm_sq hsne (hs.bddAbove_image hu.continuousOn) hε using 1
    funext x
    change supConvolutionOn s u ε x + (1 / 2 : ℝ) * (ε⁻¹ * inner ℝ x x) =
      supConvolutionOn s u ε x + ‖x‖ ^ 2 / (2 * ε)
    rw [real_inner_self_eq_norm_sq]
    field_simp
  have hUt {ε : ℝ} (hε : 0 < ε) : Continuous (U ε) := by
    have hq : Continuous (fun x => (1 / 2 : ℝ) * Q ε x x) := by fun_prop
    have h : Continuous (fun x => (U ε x + (1 / 2 : ℝ) * Q ε x x) - (1 / 2 : ℝ) * Q ε x x) :=
      (continuousOn_univ.mp ((hsem hε).continuousOn isOpen_univ)).sub hq
    simpa only [add_sub_cancel_right] using h
  have hprod (f : E → ℝ) (hf : ContinuousOn f Ω) (ψ : E → ℝ)
      (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ tsupport φ) :
      Integrable (fun x => f x * ψ x) μ :=
    ((hf.mul hψ.continuousOn).continuous_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans (hψs.trans hφs))).integrable_of_hasCompactSupport hψc.mul_left
  have hconv (ψ : E → ℝ) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
      (hψs : tsupport ψ ⊆ tsupport φ) :
      Tendsto (fun ε => ∫ x, U ε x * ψ x ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, u x * ψ x ∂μ)) := by
    have huni := (tendstoUniformlyOn_supConvolutionOn_of_lipschitzOnWith hu).mono
      ((subset_tsupport ψ).trans (hψs.trans (hφs.trans hΩs)))
    have hi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (fun x => ψ x • U ε x) μ := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simpa only [smul_eq_mul, mul_comm] using hprod (U ε) (hUt hε).continuousOn ψ hψ hψc hψs
    have hf : Integrable (fun x => ψ x • u x) μ := by
      simpa only [smul_eq_mul, mul_comm] using hprod u huc ψ hψ hψc hψs
    simpa only [smul_eq_mul, mul_comm] using
      huni.integral_smul (hψ.integrable_of_hasCompactSupport hψc) hi hf
  let a (k : κ) (i j : ι) : E → ℝ := fun x => e.repr (V k x) i * e.repr (V k x) j * φ x
  have ha (k : κ) (i j : ι) : ContDiff ℝ 2 (a k i j) :=
    ((((e.coord i).toContinuousLinearMap.contDiff.comp_contDiffOn (hV k)).mul
      ((e.coord j).toContinuousLinearMap.contDiff.comp_contDiffOn (hV k))).mul
        hφ.contDiffOn).contDiff_of_tsupport_subset hΩ (tsupport_mul_subset_right.trans hφs)
  let Da (k : κ) (i j : ι) : E → ℝ := fun x => fderiv ℝ (fderiv ℝ (a k i j)) x (e j) (e i)
  have hDa (k : κ) (i j : ι) : Continuous (Da k i j) :=
    ((((ha k i j).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).clm_apply continuous_const
  have hDac (k : κ) (i j : ι) : HasCompactSupport (Da k i j) := by
    have hs : HasCompactSupport (a k i j) := hφc.mul_left
    exact ((hs.fderiv ℝ).fderiv_apply ℝ (e j)).comp_left
      (g := fun L : E →L[ℝ] ℝ => L (e i)) rfl
  have hDas (k : κ) (i j : ι) : tsupport (Da k i j) ⊆ tsupport φ :=
    ((tsupport_comp_subset (g := fun L : E →L[ℝ] ℝ => L (e i)) rfl _).trans
      ((tsupport_fderiv_apply_subset ℝ (e j)).trans (tsupport_fderiv_subset ℝ))).trans
        tsupport_mul_subset_right
  let b (i : ι) : E → ℝ := fun x => e.repr (W x) i * φ x
  have hb (i : ι) : ContDiff ℝ 1 (b i) :=
    (((e.coord i).toContinuousLinearMap.contDiff.comp_contDiffOn hW).mul
      (hφ.of_le (by norm_num)).contDiffOn).contDiff_of_tsupport_subset hΩ
        (tsupport_mul_subset_right.trans hφs)
  let Db (i : ι) : E → ℝ := fun x => fderiv ℝ (b i) x (e i)
  have hDb (i : ι) : Continuous (Db i) :=
    ((hb i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDbc (i : ι) : HasCompactSupport (Db i) := by
    have hs : HasCompactSupport (b i) := hφc.mul_left
    exact hs.fderiv_apply ℝ (e i)
  have hDbs (i : ι) : tsupport (Db i) ⊆ tsupport φ :=
    (tsupport_fderiv_apply_subset ℝ (e i)).trans tsupport_mul_subset_right
  let L (f : E → ℝ) : ℝ := -(∑ k, ∑ i, ∑ j, ∫ x, f x * Da k i j x ∂μ) -
    (∑ i, ∫ x, f x * Db i x ∂μ) + (∫ x, (c x * f x - r x) * φ x ∂μ)
  have hzero (f : E → ℝ) (hf : ContinuousOn f Ω) :
      (∫ x, (c x * f x - r x) * φ x ∂μ) =
        (∫ x, f x * (c x * φ x) ∂μ) - ∫ x, r x * φ x ∂μ := by
    have hi := hprod f hf (fun x => c x * φ x) hcc hφc.mul_left tsupport_mul_subset_right
    have heq : (fun x => (c x * f x - r x) * φ x) =
        (fun x => f x * (c x * φ x)) - (fun x => r x * φ x) := by funext x; simp; ring
    rw [heq]
    exact integral_sub hi hri
  have hlim : Tendsto (fun ε => L (U ε)) (𝓝[>] (0 : ℝ)) (𝓝 (L u)) := by
    have h₁ := tendsto_finsetSum Finset.univ (fun k _ =>
      tendsto_finsetSum Finset.univ (fun i _ =>
        tendsto_finsetSum Finset.univ (fun j _ => hconv _ (hDa k i j) (hDac k i j) (hDas k i j))))
    have h₂ := tendsto_finsetSum Finset.univ (fun i _ => hconv _ (hDb i) (hDbc i) (hDbs i))
    have h₃ := (hconv _ hcc hφc.mul_left tsupport_mul_subset_right).sub_const (∫ x, r x * φ x ∂μ)
    have h := (h₁.neg.sub h₂).add h₃
    rw [← hzero u huc] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    dsimp only [L]
    rw [hzero (U ε) (hUt hε).continuousOn]
  have heps : Tendsto (fun ε : ℝ => 2 * ε * K) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Continuous (fun ε : ℝ => 2 * ε * K) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hineq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L (U ε) ≤ ε * C * ∫ x, φ x ∂μ := by
    filter_upwards [self_mem_nhdsWithin, heps.eventually_lt_const hδ] with ε hε he
    have hsubε (x : E) (hx : x ∈ Ω) (ψ : E → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
        (hm : IsLocalMax (fun y => U ε y - ψ y) x) :
        -(∑ k, fderiv ℝ (fderiv ℝ ψ) x (V k x) (V k x)) +
          fderiv ℝ ψ x (W x) + c x * U ε x ≤ r x + ε * C :=
      nondivergence_le_of_upper_test_supConvolutionOn_of_lipschitzOnWith hs hu hε
        ((Metric.closedBall_subset_closedBall he.le).trans (hball x hx)) hVL hWL hc hr
        (by simpa only [Real.norm_eq_abs] using hM) hcpos hind hsub hψ hm
    have hi := distribution_le_of_upper_tests_of_convexOn_add_quadratic (μ := μ) e (Q ε)
      (hQsym ε) (hsem hε) hΩ hV hW
      ((hc.continuousOn.mono hΩs).locallyIntegrableOn hΩ.measurableSet)
      (((hr.continuousOn.mono hΩs).add continuousOn_const).locallyIntegrableOn hΩ.measurableSet)
      hsubε hφ hφc hφs hφ0
    have hz : (∫ x, (c x * U ε x - (r x + ε * C)) * φ x ∂μ) =
        (∫ x, (c x * U ε x - r x) * φ x ∂μ) - ε * C * ∫ x, φ x ∂μ := by
      have hIz : Integrable (fun x => (c x * U ε x - r x) * φ x) μ := by
        have hh := (hprod (U ε) (hUt hε).continuousOn (fun x => c x * φ x)
          hcc hφc.mul_left tsupport_mul_subset_right).sub hri
        convert hh using 1
        funext x
        simp only [Pi.sub_apply]
        ring
      have heq : (fun x => (c x * U ε x - (r x + ε * C)) * φ x) =
          (fun x => (c x * U ε x - r x) * φ x) - (fun x => ε * C * φ x) := by
        funext x
        simp only [Pi.sub_apply]
        ring
      rw [heq]
      change (∫ x, (c x * U ε x - r x) * φ x - ε * C * φ x ∂μ) = _
      rw [integral_sub hIz ((hφ.continuous.integrable_of_hasCompactSupport hφc).const_mul _),
        integral_const_mul]
    simp only [Pi.add_apply] at hi
    rw [hz] at hi
    change -(∑ k, ∑ i, ∑ j, ∫ x, U ε x * Da k i j x ∂μ) -
      (∑ i, ∫ x, U ε x * Db i x ∂μ) +
      ((∫ x, (c x * U ε x - r x) * φ x ∂μ) - ε * C * ∫ x, φ x ∂μ) ≤ 0 at hi
    dsimp only [L]
    linarith
  have hzeroLim : Tendsto (fun ε : ℝ => ε * C * ∫ x, φ x ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Continuous (fun ε : ℝ => ε * C * ∫ x, φ x ∂μ) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hlim hzeroLim hineq

private theorem distribution_le_of_upper_tests_of_locallyLipschitzOn_of_innerProductSpace
    {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [Fintype κ]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (e : Module.Basis ι ℝ E) {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : LocallyLipschitzOn Ω u)
    {V : κ → E → E} {W : E → E} {c r : E → ℝ}
    (hV : ∀ k, ContDiffOn ℝ 2 (V k) Ω) (hW : ContDiffOn ℝ 1 W Ω)
    (hc : LocallyLipschitzOn Ω c) (hr : LocallyLipschitzOn Ω r)
    (hind : ∀ x ∈ Ω, LinearIndependent ℝ (fun k => V k x))
    (hsub : ∀ x ∈ Ω, ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      IsLocalMax (fun y => u y - ψ y) x →
      -(∑ k, fderiv ℝ (fderiv ℝ ψ) x (V k x) (V k x)) +
        fderiv ℝ ψ x (W x) + c x * u x ≤ r x)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) (hφ0 : ∀ x, 0 ≤ φ x) :
    -(∑ k, ∑ i, ∑ j, ∫ x, u x * fderiv ℝ
        (fderiv ℝ (fun y => e.repr (V k y) i * e.repr (V k y) j * φ y)) x (e j) (e i) ∂μ) -
      (∑ i, ∫ x, u x * fderiv ℝ (fun y => e.repr (W y) i * φ y) x (e i) ∂μ) +
      (∫ x, (c x * u x - r x) * φ x ∂μ) ≤ 0 := by
  classical
  let : FiniteDimensional ℝ E := e.finiteDimensional_of_finite
  by_cases hne : (tsupport φ).Nonempty
  swap
  · have hzero : φ = 0 := by
      funext x
      exact image_eq_zero_of_notMem_tsupport (fun hx => hne ⟨x, hx⟩)
    simp [hzero]
  obtain ⟨δ, hδ, hδΩ⟩ := hφc.exists_cthickening_subset_open hΩ hφs
  let s := Metric.cthickening δ (tsupport φ)
  have hs : IsCompact s := hφc.cthickening
  have hsΩ : s ⊆ Ω := hδΩ
  have hφsi : tsupport φ ⊆ interior s :=
    (Metric.self_subset_thickening hδ _).trans (Metric.thickening_subset_interior_cthickening _ _)
  have hsne : s.Nonempty := hne.mono (Metric.self_subset_cthickening _)
  obtain ⟨ρ, hρ, hρs⟩ := hφc.exists_cthickening_subset_open isOpen_interior hφsi
  let U := Metric.thickening (ρ / 2) (tsupport φ)
  have hUφ : tsupport φ ⊆ U := Metric.self_subset_thickening (half_pos hρ) _
  have hUs : U ⊆ interior s :=
    ((Metric.thickening_mono (half_le_self hρ.le) _).trans
      (Metric.thickening_subset_cthickening _ _)).trans hρs
  have hUΩ : U ⊆ Ω := (hUs.trans interior_subset).trans hsΩ
  have hball (x : E) (hx : x ∈ U) : Metric.closedBall x (ρ / 2) ⊆ interior s := by
    obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.mp hx
    intro y hy
    have hyx : dist y x ≤ ρ / 2 := hy
    apply hρs
    apply Metric.thickening_subset_cthickening ρ (tsupport φ)
    apply Metric.mem_thickening_iff.mpr
    refine ⟨z, hz, ?_⟩
    have ht := dist_triangle y x z
    linarith
  obtain ⟨K, hK⟩ := (hu.mono hsΩ).exists_lipschitzOnWith_of_compact hs
  have hVL (k : κ) : ∃ KV, LipschitzOnWith KV (V k) s :=
    ((((hV k).of_le (by norm_num)).locallyLipschitzOn_of_isOpen hΩ).mono hsΩ).exists_lipschitzOnWith_of_compact hs
  choose KV hKV using hVL
  obtain ⟨KW, hKW⟩ := ((hW.locallyLipschitzOn_of_isOpen hΩ).mono hsΩ).exists_lipschitzOnWith_of_compact hs
  have hcu : LocallyLipschitzOn Ω (fun x => c x * u x) :=
    ((by fun_prop : ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1 * z.2)).locallyLipschitz.locallyLipschitzOn).comp
      (hc.prodMk hu) (mapsTo_univ _ _)
  obtain ⟨Kr, hKr⟩ := ((hr.sub hcu).mono hsΩ).exists_lipschitzOnWith_of_compact hs
  have h := distribution_le_of_upper_tests_on_compact (μ := μ) e hs hsne Metric.isOpen_thickening
    (half_pos hρ) hball hK (fun k => (hV k).mono hUΩ) (hW.mono hUΩ) hKV hKW
    (c := fun _ => 0) (r := fun x => r x - c x * u x) (LipschitzWith.const (0 : ℝ)).lipschitzOnWith hKr
    (fun _ _ => le_rfl) (fun x hx => hind x (hsΩ (interior_subset hx)))
    (fun x hx ψ hψ hm => by
      have h := hsub x (hsΩ (interior_subset hx)) ψ hψ hm
      simp only [zero_mul, add_zero]
      linarith) hφ hφc hUφ hφ0
  simpa only [zero_mul, zero_sub, neg_sub] using h

theorem distribution_le_of_upper_tests_of_locallyLipschitzOn
    {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Fintype κ]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (e : Module.Basis ι ℝ E) {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : LocallyLipschitzOn Ω u)
    {V : κ → E → E} {W : E → E} {c r : E → ℝ}
    (hV : ∀ k, ContDiffOn ℝ 2 (V k) Ω) (hW : ContDiffOn ℝ 1 W Ω)
    (hc : LocallyLipschitzOn Ω c) (hr : LocallyLipschitzOn Ω r)
    (hind : ∀ x ∈ Ω, LinearIndependent ℝ (fun k => V k x))
    (hsub : ∀ x ∈ Ω, ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      IsLocalMax (fun y => u y - ψ y) x →
      -(∑ k, fderiv ℝ (fderiv ℝ ψ) x (V k x) (V k x)) +
        fderiv ℝ ψ x (W x) + c x * u x ≤ r x)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) (hφ0 : ∀ x, 0 ≤ φ x) :
    -(∑ k, ∑ i, ∑ j, ∫ x, u x * fderiv ℝ
        (fderiv ℝ (fun y => e.repr (V k y) i * e.repr (V k y) j * φ y)) x (e j) (e i) ∂μ) -
      (∑ i, ∫ x, u x * fderiv ℝ (fun y => e.repr (W y) i * φ y) x (e i) ∂μ) +
      (∫ x, (c x * u x - r x) * φ x ∂μ) ≤ 0 := by
  classical
  let : FiniteDimensional ℝ E := e.finiteDimensional_of_finite
  let F := EuclideanSpace ℝ ι
  let A : E ≃L[ℝ] F := e.equivFunL.trans (EuclideanSpace.equiv (𝕜 := ℝ) (ι := ι)).symm
  let eF : Module.Basis ι ℝ F := e.map A.toLinearEquiv
  let ΩF : Set F := A.symm ⁻¹' Ω
  let uF : F → ℝ := u ∘ A.symm
  let VF (k : κ) : F → F := fun y => A (V k (A.symm y))
  let WF : F → F := fun y => A (W (A.symm y))
  let cF : F → ℝ := c ∘ A.symm
  let rF : F → ℝ := r ∘ A.symm
  let φF : F → ℝ := φ ∘ A.symm
  have hΩF : IsOpen ΩF := hΩ.preimage A.symm.continuous
  have huF : LocallyLipschitzOn ΩF uF := hu.comp
    A.symm.toContinuousLinearMap.lipschitzWith.locallyLipschitz.locallyLipschitzOn (fun _ hx => hx)
  have hcF : LocallyLipschitzOn ΩF cF := hc.comp
    A.symm.toContinuousLinearMap.lipschitzWith.locallyLipschitz.locallyLipschitzOn (fun _ hx => hx)
  have hrF : LocallyLipschitzOn ΩF rF := hr.comp
    A.symm.toContinuousLinearMap.lipschitzWith.locallyLipschitz.locallyLipschitzOn (fun _ hx => hx)
  have hVF (k : κ) : ContDiffOn ℝ 2 (VF k) ΩF :=
    A.contDiff.comp_contDiffOn ((hV k).comp A.symm.contDiff.contDiffOn (fun _ hx => hx))
  have hWF : ContDiffOn ℝ 1 WF ΩF :=
    A.contDiff.comp_contDiffOn (hW.comp A.symm.contDiff.contDiffOn (fun _ hx => hx))
  have hindF (x : F) (hx : x ∈ ΩF) : LinearIndependent ℝ (fun k => VF k x) :=
    (hind (A.symm x) hx).map' A.toLinearMap (LinearMap.ker_eq_bot.mpr A.injective)
  have hfirst (f : F → ℝ) (x v : E) :
      fderiv ℝ (f ∘ A) x v = fderiv ℝ f (A x) (A v) := by
    rw [A.comp_right_fderiv]
    rfl
  have hsubF (x : F) (hx : x ∈ ΩF) (ψ : F → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      (hm : IsLocalMax (fun y => uF y - ψ y) x) :
      -(∑ k, fderiv ℝ (fderiv ℝ ψ) x (VF k x) (VF k x)) +
        fderiv ℝ ψ x (WF x) + cF x * uF x ≤ rF x := by
    have hm' : IsLocalMax (fun y => uF y - ψ y) (A (A.symm x)) := by
      simpa only [A.apply_symm_apply] using hm
    have hmE : IsLocalMax (fun y => u y - (ψ ∘ A) y) (A.symm x) := by
      simpa only [Function.comp_def, uF, A.symm_apply_apply] using hm'.comp_continuous A.continuousAt
    have h := hsub (A.symm x) hx (ψ ∘ A) (hψ.comp A.contDiff) hmE
    simp_rw [A.comp_right_fderiv_fderiv, hfirst, A.apply_symm_apply] at h
    exact h
  have hφF : ContDiff ℝ 2 φF := hφ.comp A.symm.contDiff
  have hφFc : HasCompactSupport φF := hφc.comp_homeomorph A.symm.toHomeomorph
  have hφFs : tsupport φF ⊆ ΩF := by
    change tsupport (φ ∘ A.symm.toHomeomorph) ⊆ A.symm ⁻¹' Ω
    rw [tsupport_comp_eq_preimage]
    exact preimage_mono hφs
  have h := distribution_le_of_upper_tests_of_locallyLipschitzOn_of_innerProductSpace (μ := μ.map A) eF hΩF
    huF hVF hWF hcF hrF hindF hsubF hφF hφFc hφFs (fun y => hφ0 (A.symm y))
  have hrepr (y : F) (i : ι) : eF.repr y i = e.repr (A.symm y) i := rfl
  have hBasis (i : ι) : A.symm (eF i) = e i := by simp [eF]
  have hweightA (k : κ) (i j : ι) :
      (fun y => eF.repr (VF k y) i * eF.repr (VF k y) j * φF y) =
        (fun x => e.repr (V k x) i * e.repr (V k x) j * φ x) ∘ A.symm := by
    funext y
    simp only [hrepr, VF, φF, Function.comp_def, A.symm_apply_apply]
  have hweightB (i : ι) : (fun y => eF.repr (WF y) i * φF y) =
      (fun x => e.repr (W x) i * φ x) ∘ A.symm := by
    funext y
    simp only [hrepr, WF, φF, Function.comp_def, A.symm_apply_apply]
  have hInt (f : F → ℝ) : (∫ y, f y ∂μ.map A) = ∫ x, f (A x) ∂μ :=
    integral_map_equiv A.toHomeomorph.toMeasurableEquiv f
  have hD (f : E → ℝ) (x v : F) :
      fderiv ℝ (f ∘ A.symm) x v = fderiv ℝ f (A.symm x) (A.symm v) := by
    rw [A.symm.comp_right_fderiv]
    rfl
  simp_rw [hweightA, hweightB, A.symm.comp_right_fderiv_fderiv, hD, hBasis, hInt] at h
  simpa only [uF, cF, rF, φF, Function.comp_def, A.symm_apply_apply] using h

end DifferentialGeometry.Analysis.Viscosity
