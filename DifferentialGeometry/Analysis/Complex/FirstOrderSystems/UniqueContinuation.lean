import Mathlib.Analysis.Analytic.Uniqueness
import DifferentialGeometry.Analysis.Complex.FirstOrderSystems.BoundedGauge
import DifferentialGeometry.Analysis.Complex.FirstOrderSystems.WeakGaugeApproximation
import DifferentialGeometry.Analysis.Complex.WeakHolomorphic.Continuous
import DifferentialGeometry.Analysis.FiniteDimensional.MeasurableCoefficient

set_option autoImplicit false
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem eventually_eq_zero_of_norm_complexDbar_le_mul_norm
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [MeasurableSpace V] [BorelSpace V] [CompleteSpace V]
    {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {Z : ℂ → V} (hZ : ContDiffOn ℝ 1 Z Ω) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z ∈ Ω, ‖complexDbar Z z‖ ≤ C * ‖Z z‖) {b : ℂ} (hb : b ∈ Ω)
    (hacc : b ∈ closure (interior (Z ⁻¹' ({0} : Set V)))) :
    Z =ᶠ[𝓝 b] 0 := by
  classical
  obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.mp hΩ b hb
  let R : ℝ := min (ρ / 2) (1 / (16 * (C + 1)))
  have hR : 0 < R := lt_min (half_pos hρ) (by positivity)
  have hRρ : R < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hRB : closedBall b R ⊆ Ω := (closedBall_subset_ball hRρ).trans hρΩ
  have hsmall : R * (16 * (C + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 16 * (C + 1))).mp (min_le_right _ _)
  have hk : 4 * R * C < 1 / 2 := by nlinarith
  have hZR : ContDiffOn ℝ 1 Z (ball b R) := hZ.mono (ball_subset_closedBall.trans hRB)
  have hboundR : ∀ z ∈ ball b R, ‖complexDbar Z z‖ ≤ C * ‖Z z‖ :=
    fun z hz => hbound z (hRB (ball_subset_closedBall hz))
  have hZcont : ContinuousOn Z (ball b R) := hZR.continuousOn
  have hDcont : ContinuousOn (fun z => complexDbar Z z) (ball b R) := by
    have hdf : ContinuousOn (fun z => fderiv ℝ Z z) (ball b R) :=
      hZR.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
    unfold complexDbar
    exact ((hdf.clm_apply continuousOn_const).add
      ((hdf.clm_apply continuousOn_const).const_smul Complex.I)).const_smul (1 / 2 : ℂ)
  have hZmeas : Measurable (fun z : ball b R => Z z) := hZcont.domRestrict.measurable
  have hDmeas : Measurable (fun z : ball b R => complexDbar Z z) :=
    hDcont.domRestrict.measurable
  obtain ⟨B, hBmeas, hBapply, hBnorm⟩ :=
    exists_measurable_bounded_coefficient (α := ball b R)
      (ξ := fun z : ball b R => Z z) (w := fun z : ball b R => complexDbar Z z)
      hZmeas hDmeas hC (fun z => hboundR z z.2)
  let A : ℂ → V →L[ℂ] V := fun z => if hz : z ∈ ball b R then B ⟨z, hz⟩ else 0
  have hAmeas : Measurable A := by
    apply measurable_of_restrict_of_restrict_compl isOpen_ball.measurableSet
    · change Measurable (fun z : ball b R => A (z : ℂ))
      have heq : (fun z : ball b R => A (z : ℂ)) = fun z => B z := by
        funext z
        simp only [A]
        rw [dite_eq_left z.2]
      rw [heq]
      exact hBmeas
    · change Measurable (fun z : ((ball b R)ᶜ : Set ℂ) => A (z : ℂ))
      have heq : (fun z : ((ball b R)ᶜ : Set ℂ) => A (z : ℂ)) =
          fun _ => (0 : V →L[ℂ] V) := by
        funext z
        simp only [A]
        rw [dite_eq_right z.2]
      rw [heq]
      exact measurable_const
  have hAbound (z : ℂ) : ‖A z‖ ≤ C := by
    by_cases hz : z ∈ ball b R
    · simp only [A]
      rw [dite_eq_left hz]
      exact hBnorm ⟨z, hz⟩
    · simp only [A]
      rw [dite_eq_right hz]
      simpa using hC
  have hAeq (z : ℂ) (hz : z ∈ ball b R) : A z (Z z) = complexDbar Z z := by
    simp only [A]
    rw [dite_eq_left hz]
    exact hBapply ⟨z, hz⟩
  let A' : closedBall b R → V →L[ℂ] V := fun z => A z
  have hA'meas : AEStronglyMeasurable A'
      (volume.comap ((↑) : closedBall b R → ℂ)) :=
    (hAmeas.comp measurable_subtype_coe).aestronglyMeasurable
  have hA'bound : ∀ᵐ z ∂(volume.comap ((↑) : closedBall b R → ℂ)),
      ‖A' z‖ ≤ C := Eventually.of_forall fun z => hAbound z
  obtain ⟨P, _, hnear, _, hrep, hunitP, hweak⟩ :=
    DiskRegularity.ConsumerAudit.bounded_measurable_unit_gauge_with_weak_equation
      b R hR A' hA'meas C hC hA'bound hk
  let P₀ : ℂ → V →L[ℂ] V := fun z =>
    1 + diskCauchyIntegral (fun w : closedBall b R => A w * P w) z
  let δ := (4 * R * C) / (1 - 4 * R * C)
  have hd : 0 < 1 - 4 * R * C := by linarith
  have hδ0 : 0 ≤ δ := div_nonneg (by positivity) hd.le
  have hδ : δ < 1 := (div_lt_one hd).mpr (by linarith)
  have hnear₀ : ∀ z ∈ closedBall b R, ‖P₀ z - 1‖ ≤ δ := by
    intro z hz
    have hrepz : P₀ z = P ⟨z, hz⟩ := hrep ⟨z, hz⟩
    rw [hrepz]
    exact ((P - 1).norm_coe_le_norm ⟨z, hz⟩).trans hnear
  obtain ⟨hcontinuous, hintegral⟩ := disk_gauge_inverse_section_weak_equation
    b R hR P P₀ A hrep hAmeas.aestronglyMeasurable hδ0 hδ hC hnear₀ hAbound
    (fun φ hφ hc hs => (hweak φ hφ hc hs).2) Z hZR
    (fun z hz => (hAeq z hz).symm)
  let H : ℂ → V := fun z => Ring.inverse (P₀ z) (Z z)
  have hanalytic : AnalyticOnNhd ℂ H (ball b (R / 2)) := by
    apply analyticOnNhd_of_continuousOn_of_integral_realTestDbar_smul_eq_zero
      isOpen_ball hcontinuous
    intro φ hφ hc hs
    have hφc : ContDiff ℝ 1 (fun z => (φ z : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp hφ).of_le (by simp)
    have hcs : HasCompactSupport (fun z => (φ z : ℂ)) := by
      simpa only [Function.comp_def] using hc.comp_left Complex.ofReal_zero
    have hts : tsupport (fun z => (φ z : ℂ)) ⊆ ball b (R / 2) := by
      simpa only [Function.comp_def] using
        (tsupport_comp_subset Complex.ofReal_zero φ).trans hs
    have hh := hintegral (fun z => (φ z : ℂ)) hφc hcs hts
    have heq (z : ℂ) := complexDbar_ofReal (hφ.differentiable (by simp) z)
    simpa only [heq] using hh
  obtain ⟨t, htint, htb⟩ := Metric.mem_closure_iff.mp hacc (R / 4) (by positivity)
  have htb' : t ∈ ball b (R / 2) := by
    rw [mem_ball]
    have htb'' : dist t b < R / 4 := by simpa only [dist_comm] using htb
    linarith
  have hHt : H =ᶠ[𝓝 t] 0 := by
    filter_upwards [isOpen_interior.mem_nhds htint] with z hz
    have hz0 : Z z = 0 := by
      have := interior_subset hz
      simpa only [mem_preimage, mem_singleton_iff] using this
    simp only [H, hz0, Pi.zero_apply, map_zero]
  have hH := hanalytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball b (R / 2)).isPreconnected htb' hHt
  filter_upwards [Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self (half_pos hR))] with z hz
  have hzR : z ∈ closedBall b R :=
    ball_subset_closedBall ((ball_subset_ball (by linarith : R / 2 ≤ R)) hz)
  have hfactor : P₀ z (H z) = Z z := by
    change (P₀ z * Ring.inverse (P₀ z)) (Z z) = Z z
    rw [Ring.mul_inverse_cancel _ (hunitP z hzR)]
    rfl
  simpa only [hH hz, Pi.zero_apply, map_zero] using hfactor.symm

end DifferentialGeometry.Analysis
