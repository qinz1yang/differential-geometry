module

public import DifferentialGeometry.Geometry.Comparison.CurvatureRescaling
public import DifferentialGeometry.Geometry.Collapse.AnnularAdaptedCoordinates
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.RadialFunction
public import DifferentialGeometry.Analysis.Calculus.AnnularCutoff
public import DifferentialGeometry.Analysis.Calculus.Cutoff.AnnularCutoffComp

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Real
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Comparison.DistanceSmoothing

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

variable {M : Type*} [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [hM : CompleteSpace M]

theorem exists_buffered_radial_cutoff_of_kleinerLottApprox_at_scale (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    {p : M} {R : ℝ} (hR : 0 < R) {C : Type*} [MetricSpace C] {o : C} {δ ε e : ℝ}
    (φ : @KleinerLottApprox M C (m.rescale R⁻¹ (inv_pos.mpr hR)) _ p o δ)
    (H : DifferentialGeometry.Geometry.Metric.RadialConeData o)
    (hsec : ∀ y ∈ Metric.ball p (400 * R),
      SectionalBoundedBelowAt g y (-((1 / 60) ^ 2 * R⁻¹ ^ 2)))
    (hε : 0 < ε) (hε1 : ε < 1) (hδ : δ < radialSmoothingConeError (ε / 4)) (he : 0 < e)
    (he1 : e < 1 / 40) :
    letI := m.rescale R⁻¹ (inv_pos.mpr hR)
    let gR := scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
    ∃ F : M → ℝ, LipschitzWith (Real.toNNReal (1 + ε)) F ∧
      (∃ O : Set M, IsOpen O ∧ {x : M | 3 / 40 ≤ dist x p ∧ dist x p ≤ 11} ⊆ O ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O) ∧
      (∀ x, |F x - Metric.infDist x {p}| < e) ∧
      (∀ x, x ∉ {x : M | 1 / 20 < dist x p ∧ dist x p < 20} → F x = Metric.infDist x {p}) ∧
      (∀ x y, |(F x - Metric.infDist x {p}) - (F y - Metric.infDist y {p})| ≤ ε * dist x y) ∧
      (∀ x, 0 ≤ F x) ∧ F p = 0 ∧
      (∀ q ∈ {x : M | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10},
        1 - ε ≤ Real.sqrt (gR.inner q (gradFun gR F q) (gradFun gR F q)) ∧
          Real.sqrt (gR.inner q (gradFun gR F q) (gradFun gR F q)) ≤ 1 + ε) ∧
      (∀ x, F x ∈ Icc (1 / 5 : ℝ) 2 → 1 / 5 - e < dist x p ∧ dist x p < 2 + e) ∧
      F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ {x : M | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10} ∧
      (∃ O' : Set M, IsOpen O' ∧ F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ O' ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O' ∧ ∀ q ∈ O', gradFun gR F q ≠ 0) ∧
      ∃ L : ℝ, 0 ≤ L ∧ (∀ t, |deriv (annularCutoff cutoffProfile) t| ≤ L) ∧
        ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => annularCutoff cutoffProfile (F x)) ∧
        (∀ x, annularCutoff cutoffProfile (F x) ∈ Icc (0 : ℝ) 1) ∧
        (∀ x, F x ∈ Icc (3 / 10 : ℝ) (4 / 5) → annularCutoff cutoffProfile (F x) = 1) ∧
        tsupport (fun x => annularCutoff cutoffProfile (F x)) ⊆
          {x : M | 1 / 5 - e < dist x p ∧ dist x p < 9 / 10 + e} ∧
        ∀ q, Real.sqrt (gR.inner q (gradFun gR (fun x => annularCutoff cutoffProfile (F x)) q)
          (gradFun gR (fun x => annularCutoff cutoffProfile (F x)) q)) ≤ L * (1 + ε) := by
  have hRinv : 0 < R⁻¹ := inv_pos.mpr hR
  have hMR : @CompleteSpace M (m.rescale R⁻¹ hRinv).toUniformSpace :=
    (m.rescale_completeSpace_iff R⁻¹ hRinv).mpr hM
  have hsecR : ∀ y ∈ @Metric.ball M (m.rescale R⁻¹ hRinv).toPseudoMetricSpace p 400,
      SectionalBoundedBelowAt (scaleMetric (R⁻¹ ^ 2) (pow_pos hRinv 2) g) y
        (-(1 / 60) ^ 2) := by
    intro y hy
    have hy' : R⁻¹ * dist y p < 400 := hy
    have hyR : y ∈ Metric.ball p (400 * R) := by
      rw [Metric.mem_ball]
      have := (inv_mul_lt_iff₀ hR).mp hy'
      linarith
    rw [SectionalBoundedBelowAt.scaleMetric_iff]
    simpa only [neg_mul] using hsec y hyR
  let := m.rescale R⁻¹ hRinv
  let := radialScaledBundle g R⁻¹ hRinv
  let  : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) := Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos hRinv 2) g).toContinuousRiemannianMetric)
  let := radialScaledManifold (m := m) g hmetric R⁻¹ hRinv
  let gR := scaleMetric (R⁻¹ ^ 2) (pow_pos hRinv 2) g
  have hEnorm : IsMetricNorm gR := isMetricNorm_of_riemannianBundle gR
  obtain ⟨F, hFlip, hFO, hclose, hout, hdiff, hnn, hp0, hgrad, hrng, hsub, O', hO', hband, hFO',
      hne⟩ :=
    exists_buffered_radialFunction_of_kleinerLottApprox gR hEnorm φ H hsecR hε hε1 hδ he he1
  have hclose' : ∀ x, |F x - dist x p| < e := fun x => by
    simpa only [Metric.infDist_singleton] using hclose x
  have hsmall : F ⁻¹' Icc (1 / 5 : ℝ) (9 / 10) ⊆ F ⁻¹' Icc (1 / 5 : ℝ) 2 :=
    fun x hx => ⟨hx.1, hx.2.trans (by norm_num)⟩
  obtain ⟨L, hL0, hL⟩ := exists_abs_deriv_annularCutoff_le cutoffProfile_contDiff
    fun _ ht => cutoffProfile_eq_zero ht
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := DifferentialGeometry.Analysis.annularCutoff_comp_radial
    cutoffProfile_contDiff cutoffProfile_mem_Icc (fun _ ht => cutoffProfile_eq_one ht)
    (fun _ ht => cutoffProfile_eq_zero ht) gR p hε.le hFlip.continuous hO' hFO'
    (hsmall.trans hband) hclose' (fun q hq => (hgrad q (hsub (hsmall hq))).2) hL
  exact ⟨F, hFlip, hFO, hclose, hout, hdiff, hnn, hp0, hgrad, hrng, hsub,
    ⟨O', hO', hband, hFO', hne⟩, L, hL0, hL, hc1, hc2, hc3, hc4, hc5⟩

end DifferentialGeometry.Geometry.Comparison.DistanceSmoothing
