module

public import DifferentialGeometry.Geometry.Collapse.SublevelCore.JointWitnessConeRadial
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.RadialFunction
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Real
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_coneError_below_thresholds {ε δ' : ℝ} (hε : 0 < ε) (hδ' : 0 < δ') :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ < δ' ∧ δ < radialSmoothingConeError (ε / 4) := by
  have hrs : 0 < radialSmoothingConeError (ε / 4) := radialSmoothingConeError_pos (by positivity)
  refine ⟨min (min δ' (radialSmoothingConeError (ε / 4))) 1 / 2, by positivity, ?_, ?_, ?_⟩
  · have := min_le_right (min δ' (radialSmoothingConeError (ε / 4))) 1
    linarith
  · have := (min_le_left (min δ' (radialSmoothingConeError (ε / 4))) 1).trans (min_le_left _ _)
    linarith
  · have := (min_le_left (min δ' (radialSmoothingConeError (ε / 4))) 1).trans (min_le_right _ _)
    linarith

variable {M : Type*} [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [hM : CompleteSpace M]

theorem exists_buffered_radial_cutoff_at_scale (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    {p : M} {R : ℝ} (hR : 0 < R) {C : Type*} [MetricSpace C] {o : C} {δ ε e : ℝ}
    (φ : @KleinerLottApprox M C (m.rescale R⁻¹ (inv_pos.mpr hR)) _ p o δ)
    (H : RadialConeData o)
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
    rw [sectionalBoundedBelowAt_scaleMetric_iff]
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
  obtain ⟨L, hL0, hL, hc1, hc2, hc3, hc4, hc5⟩ :=
    exists_radial_cutoff_of_band gR p hε.le hFlip.continuous hclose (fun q hq => (hgrad q hq).2)
      hsub hO' hband hFO'
  exact ⟨F, hFlip, hFO, hclose, hout, hdiff, hnn, hp0, hgrad, hrng, hsub,
    ⟨O', hO', hband, hFO', hne⟩, L, hL0, hL, hc1, hc2, hc3, hc4, hc5⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I ∞ M]
  [SigmaCompactSpace M] hM in
theorem radial_original_clauses_of_rescaled {p : M} {R : ℝ} (hR : 0 < R) {F : M → ℝ} {ε : ℝ}
    (hO : letI := m.rescale R⁻¹ (inv_pos.mpr hR)
      ∃ O : Set M, IsOpen O ∧ {x : M | 3 / 40 ≤ dist x p ∧ dist x p ≤ 11} ⊆ O ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O)
    (hdiff : letI := m.rescale R⁻¹ (inv_pos.mpr hR)
      ∀ x y, |(F x - Metric.infDist x {p}) - (F y - Metric.infDist y {p})| ≤ ε * dist x y) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F {x | 3 / 40 ≤ R⁻¹ * dist x p ∧ R⁻¹ * dist x p ≤ 11} ∧
      ∀ x y, |(F x - R⁻¹ * dist p x) - (F y - R⁻¹ * dist p y)| ≤ ε * (R⁻¹ * dist x y) := by
  obtain ⟨O, -, hCO, hFO⟩ := hO
  refine ⟨hFO.mono hCO, fun x y => ?_⟩
  have h := hdiff x y
  simp only [Metric.infDist_singleton] at h
  rw [dist_comm p x, dist_comm p y]
  exact h

end DifferentialGeometry.Geometry.Collapse
