import Mathlib.Analysis.Analytic.Uniqueness
import DifferentialGeometry.Analysis.Complex.FirstOrderSystems.BoundedCoefficient
import DifferentialGeometry.Analysis.Complex.FirstOrderSystems.BoundedGauge
import DifferentialGeometry.Analysis.Complex.FirstOrderSystems.WeakGaugeApproximation
import DifferentialGeometry.Analysis.Complex.WeakHolomorphic.Continuous
import DifferentialGeometry.Analysis.Elliptic.Planar.BoundaryCauchyTransport

set_option autoImplicit false
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

private theorem pair_eq_zero_on_half_ball_of_dbar_bound
    (a : ℂ) (R C : ℝ) (hR : 0 < R) (hC : 0 ≤ C) (hk : 4 * R * C < 1 / 2)
    (Z : ℂ → ℂ × ℂ) (hZ : ContDiffOn ℝ 1 Z (ball a R))
    (hbound : ∀ z ∈ ball a R, ‖complexDbar Z z‖ ≤ C * ‖Z z‖)
    {b : ℂ} (hb : b ∈ ball a (R / 2)) (hzero : Z =ᶠ[𝓝 b] 0) :
    EqOn Z 0 (ball a (R / 2)) := by
  obtain ⟨A, hA, hAeq, hAbound, _⟩ :=
    exists_measurable_pair_dbar_coefficient isOpen_ball hZ hC hbound
  have hAR : AEStronglyMeasurable (fun z : closedBall a R => A z)
      (volume.comap ((↑) : closedBall a R → ℂ)) :=
    (hA.comp measurable_subtype_coe).aestronglyMeasurable
  have hAB : ∀ᵐ z : closedBall a R ∂(volume.comap ((↑) : closedBall a R → ℂ)),
      ‖A z‖ ≤ C := Eventually.of_forall fun z => hAbound z
  obtain ⟨P, _, hnear, _, hrep, hunit, hweak⟩ :=
    DiskRegularity.ConsumerAudit.bounded_measurable_unit_gauge_with_weak_equation
      a R hR (fun z : closedBall a R => A z) hAR C hC hAB hk
  let P₀ : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun z =>
    1 + diskCauchyIntegral (fun w : closedBall a R => A w * P w) z
  let δ := (4 * R * C) / (1 - 4 * R * C)
  have hd : 0 < 1 - 4 * R * C := by linarith
  have hδ0 : 0 ≤ δ := div_nonneg (by positivity) hd.le
  have hδ : δ < 1 := (div_lt_one hd).mpr (by linarith)
  have hnear₀ : ∀ z ∈ closedBall a R, ‖P₀ z - 1‖ ≤ δ := by
    intro z hz
    have hrepz : P₀ z = P ⟨z, hz⟩ := hrep ⟨z, hz⟩
    rw [hrepz]
    exact ((P - 1).norm_coe_le_norm ⟨z, hz⟩).trans hnear
  obtain ⟨hcontinuous, hintegral⟩ := disk_gauge_inverse_section_weak_equation
    a R hR P P₀ A hrep hA.aestronglyMeasurable hδ0 hδ hC hnear₀ hAbound
    (fun φ hφ hc hs => (hweak φ hφ hc hs).2) Z hZ
    (fun z hz => (hAeq z hz).symm)
  let H : ℂ → ℂ × ℂ := fun z => Ring.inverse (P₀ z) (Z z)
  have hanalytic : AnalyticOnNhd ℂ H (ball a (R / 2)) := by
    apply analyticOnNhd_of_continuousOn_of_integral_realTestDbar_smul_eq_zero
      isOpen_ball hcontinuous
    intro φ hφ hc hs
    have hφc : ContDiff ℝ 1 (fun z => (φ z : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp hφ).of_le (by simp)
    have hh := hintegral (fun z => (φ z : ℂ)) hφc
      (hc.comp_left Complex.ofReal_zero)
      ((tsupport_comp_subset Complex.ofReal_zero φ).trans hs)
    have heq (z : ℂ) := complexDbar_ofReal (hφ.differentiable (by simp) z)
    simpa only [heq] using hh
  have hHzero : H =ᶠ[𝓝 b] 0 := by
    filter_upwards [hzero] with z hz
    simp only [H, hz, Pi.zero_apply, map_zero]
  have hH := hanalytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball a (R / 2)).isPreconnected hb hHzero
  intro z hz
  have hzR : z ∈ closedBall a R :=
    ball_subset_closedBall ((_root_.Metric.ball_subset_ball (by linarith : R / 2 ≤ R)) hz)
  have hfactor : P₀ z (H z) = Z z := by
    change (P₀ z * Ring.inverse (P₀ z)) (Z z) = Z z
    rw [Ring.mul_inverse_cancel _ (hunit z hzR)]
    rfl
  simpa only [hH hz, Pi.zero_apply, map_zero] using hfactor.symm

theorem eq_zero_on_ball_of_elliptic_of_boundary_cauchy_on_open_set
    {V s : Set ℂ} {v : ℂ → ℝ} {B : ℂ → ℂ} {q : ℂ → ℝ} {a : ℂ}
    (hV : IsOpen V) (hs : IsOpen s)
    (hv : ContDiffOn ℝ ∞ v V) (hB : ContDiffOn ℝ ∞ B V)
    (hq : ContDiffOn ℝ ∞ q V)
    (hpde : ∀ z ∈ s,
      Laplacian.laplacian v z + fderiv ℝ v z (B z) + q z * v z = 0)
    (hjets : ∀ z ∈ V ∩ frontier s,
      planarGradientSection v z = 0 ∧ fderiv ℝ (planarGradientSection v) z = 0)
    (ha : a ∈ V) (haOther : a ∈ closure (interior sᶜ)) :
    ∃ r : ℝ, 0 < r ∧ ball a r ⊆ V ∧
      ∀ z ∈ ball a r ∩ s, v z = 0 ∧ fderiv ℝ v z = 0 := by
  classical
  obtain ⟨hL, hK⟩ := contDiffOn_planarGradientCoefficients hB hq
  let C := ‖planarGradientLinearCoefficient (B a) (q a)‖ +
    ‖planarGradientConjugateCoefficient (B a)‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hcont : ContinuousAt (fun z => ‖planarGradientLinearCoefficient (B z) (q z)‖ +
      ‖planarGradientConjugateCoefficient (B z)‖) a :=
    ((hL.continuousOn a ha).continuousAt (hV.mem_nhds ha)).norm.add
      (((hK.continuousOn a ha).continuousAt (hV.mem_nhds ha)).norm)
  have hnear : ∀ᶠ z in 𝓝 a,
      ‖planarGradientLinearCoefficient (B z) (q z)‖ +
        ‖planarGradientConjugateCoefficient (B z)‖ < C :=
    hcont.eventually_lt continuousAt_const (by dsimp [C]; linarith)
  have hboth : ∀ᶠ z in 𝓝 a, z ∈ V ∧
      ‖planarGradientLinearCoefficient (B z) (q z)‖ +
        ‖planarGradientConjugateCoefficient (B z)‖ < C := by
    filter_upwards [hV.mem_nhds ha, hnear] with z hz hc
    exact ⟨hz, hc⟩
  obtain ⟨T, hTsub, hTo, haT⟩ := _root_.mem_nhds_iff.mp hboth
  have hTV : T ⊆ V := fun z hz => (hTsub hz).1
  obtain ⟨r, hr, hrT⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hTo.mem_nhds haT)
  let R : ℝ := min r (1 / (16 * (C + 1)))
  have hR : 0 < R := lt_min hr (by positivity)
  have hRr : R ≤ r := min_le_left _ _
  have hsmall : R * (16 * (C + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 16 * (C + 1))).mp (min_le_right _ _)
  have hk : 4 * R * C < 1 / 2 := by nlinarith
  have hRT : ball a R ⊆ T :=
    (ball_subset_closedBall.trans (_root_.Metric.closedBall_subset_closedBall hRr)).trans hrT
  have hineq : ∀ z ∈ T ∩ s,
      ‖complexDbar (planarGradientSection v) z‖ ≤ C * ‖planarGradientSection v z‖ := by
    intro z hz
    change ‖(1 / 2 : ℂ) • (fderiv ℝ (planarGradientSection v) z 1 +
      Complex.I • fderiv ℝ (planarGradientSection v) z Complex.I)‖ ≤ _
    rw [planarGradientSection_dbar_eq (B z) (q z)
      ((hv.contDiffAt (hV.mem_nhds (hTV hz.1))).of_le (by simp)) (hpde z hz.2)]
    have hconj : ‖(starRingEnd ℂ (planarGradientSection v z).1,
        starRingEnd ℂ (planarGradientSection v z).2)‖ = ‖planarGradientSection v z‖ := by
      simp only [Prod.norm_def, Complex.norm_conj]
    calc
      _ ≤ ‖planarGradientLinearCoefficient (B z) (q z) (planarGradientSection v z)‖ +
          ‖planarGradientConjugateCoefficient (B z)
            (starRingEnd ℂ (planarGradientSection v z).1, starRingEnd ℂ (planarGradientSection v z).2)‖ := norm_add_le _ _
      _ ≤ ‖planarGradientLinearCoefficient (B z) (q z)‖ * ‖planarGradientSection v z‖ +
          ‖planarGradientConjugateCoefficient (B z)‖ *
            ‖(starRingEnd ℂ (planarGradientSection v z).1, starRingEnd ℂ (planarGradientSection v z).2)‖ :=
        add_le_add ((planarGradientLinearCoefficient (B z) (q z)).le_opNorm _)
          ((planarGradientConjugateCoefficient (B z)).le_opNorm _)
      _ = (‖planarGradientLinearCoefficient (B z) (q z)‖ +
          ‖planarGradientConjugateCoefficient (B z)‖) * ‖planarGradientSection v z‖ := by
        rw [hconj]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hTsub hz.1).2.le (norm_nonneg _)
  let Z : ℂ → ℂ × ℂ := s.indicator (planarGradientSection v)
  obtain ⟨hZ, _, hbound⟩ := complexDbar_indicator_of_frontier_firstJet_zero hTo hs
    (((contDiffOn_planarGradientSection hV hv).of_le (by simp)).mono hTV)
    (fun z hz => hjets z ⟨hTV hz.1, hz.2⟩) hineq
  let T' : Set ℂ := T ∩ ball a (R / 2)
  have hT' : IsOpen T' := hTo.inter isOpen_ball
  have haT' : a ∈ T' := ⟨haT, mem_ball_self (half_pos hR)⟩
  obtain ⟨b, hbT', hbOther⟩ := mem_closure_iff.mp haOther T' hT' haT'
  have hZb : Z =ᶠ[𝓝 b] 0 := by
    filter_upwards [isOpen_interior.mem_nhds hbOther] with z hz
    exact indicator_of_notMem (fun hzs => interior_subset hz hzs) _
  have hvanish : EqOn Z 0 (ball a (R / 2)) :=
    pair_eq_zero_on_half_ball_of_dbar_bound a R C hR hC.le hk Z
      (hZ.mono hRT) (fun z hz => hbound z (hRT hz)) hbT'.2 hZb
  refine ⟨R / 2, half_pos hR,
    ((_root_.Metric.ball_subset_ball (by linarith : R / 2 ≤ R)).trans hRT).trans hTV, ?_⟩
  intro z hz
  apply (planarGradientSection_eq_zero_iff v z).mp
  have hh := hvanish hz.1
  simpa only [Z, indicator_of_mem hz.2, Pi.zero_apply] using hh

theorem local_eq_zero_of_elliptic_of_boundary_cauchy
    {U : Set ℂ} (hU : IsOpen U) {v : ℂ → ℝ} {B : ℂ → ℂ} {q : ℂ → ℝ}
    (hv : ContDiffOn ℝ ∞ v U) (hB : ContDiffOn ℝ ∞ B U)
    (hq : ContDiffOn ℝ ∞ q U)
    (hpde : ∀ z ∈ U, 0 < z.im →
      Laplacian.laplacian v z + fderiv ℝ v z (B z) + q z * v z = 0)
    (hzero : ∀ z ∈ U, z.im = 0 → v z = 0 ∧ fderiv ℝ v z = 0)
    {a : ℂ} (ha : a ∈ U) (haim : a.im = 0) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball a r ⊆ U ∧
      ∀ z ∈ Metric.ball a r, 0 ≤ z.im → v z = 0 ∧ fderiv ℝ v z = 0 := by
  let s : Set ℂ := U ∩ {z : ℂ | 0 < z.im}
  have hs : IsOpen s := hU.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hfront : U ∩ frontier s = U ∩ {z : ℂ | z.im = 0} := by
    ext z
    constructor
    · intro hz
      have hz' : z ∈ frontier ({z : ℂ | 0 < z.im} ∩ U) := by
        have hs_eq : s = {z : ℂ | 0 < z.im} ∩ U := inter_comm _ _
        simpa only [hs_eq] using hz.2
      have hmem : z ∈ frontier ({z : ℂ | 0 < z.im} ∩ U) ∩ U := ⟨hz', hz.1⟩
      rw [frontier_inter_open_inter (s := {z : ℂ | 0 < z.im}) (t := U) hU] at hmem
      exact ⟨hz.1, by
        simpa only [Complex.frontier_setOfPred_lt_im, mem_ofPred_eq] using hmem.1⟩
    · intro hz
      have hzH : z ∈ frontier ({z : ℂ | 0 < z.im}) := by
        simpa only [Complex.frontier_setOfPred_lt_im, mem_ofPred_eq] using hz.2
      have hmem : z ∈ frontier ({z : ℂ | 0 < z.im} ∩ U) ∩ U := by
        rw [frontier_inter_open_inter (s := {z : ℂ | 0 < z.im}) (t := U) hU]
        exact ⟨hzH, hz.1⟩
      have hs_eq : s = {z : ℂ | 0 < z.im} ∩ U := inter_comm _ _
      exact ⟨hz.1, by simpa only [hs_eq] using hmem.1⟩
  have hjets : ∀ z ∈ U ∩ frontier s,
      planarGradientSection v z = 0 ∧ fderiv ℝ (planarGradientSection v) z = 0 := by
    intro z hz
    have him : z.im = 0 := by
      have hz' := hz
      rw [hfront] at hz'
      exact hz'.2
    obtain ⟨hv0, hd0⟩ := hzero z hz.1 him
    exact planarGradientSection_firstJet_zero_of_secondJet_zero
      ((hv.contDiffAt (hU.mem_nhds hz.1)).of_le (by simp)) hv0 hd0
      (fderiv_fderiv_eq_zero_on_flat_seam hU hv hB.continuousOn hq.continuousOn
        hpde hzero z hz.1 him)
  have haOther : a ∈ closure (interior sᶜ) := by
    have h1 : a ∈ closure {z : ℂ | z.im < 0} := by
      rw [Complex.closure_setOfPred_im_lt]
      exact haim.le
    have hsub : {z : ℂ | z.im < 0} ⊆ interior sᶜ := by
      intro z hz
      refine interior_maximal ?_ (isOpen_lt Complex.continuous_im continuous_const) hz
      intro w hw hws
      change w.im < 0 at hw
      change w ∈ U ∩ {z : ℂ | 0 < z.im} at hws
      exact not_lt_of_ge hws.2.le hw
    exact closure_mono hsub h1
  obtain ⟨r, hr, hrU, hball⟩ :=
    eq_zero_on_ball_of_elliptic_of_boundary_cauchy_on_open_set hU hs hv hB hq
      (fun z hz => hpde z hz.1 hz.2) hjets ha haOther
  refine ⟨r, hr, hrU, ?_⟩
  intro z hz him
  rcases him.eq_or_lt with him | him
  · exact hzero z (hrU hz) him.symm
  · exact hball z ⟨hz, ⟨hrU hz, him⟩⟩

end DifferentialGeometry.Analysis
