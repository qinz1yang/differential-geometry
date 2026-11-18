module

public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.RadialFunctionAtScale
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianConeScale
public import DifferentialGeometry.Analysis.Calculus.Cutoff.AnnularCutoffComp
public import Mathlib.Order.CompletePartialOrder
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
public import DifferentialGeometry.Geometry.Collapse.DistanceSmoothing.RadialFunctionAtScale

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Real Filter
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem exists_radial_cutoff_of_band {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (g : SmoothRiemannianMetric I M) (p : M) {F : M → ℝ} {ε e : ℝ}
    (hε : 0 ≤ ε) (hFc : Continuous F) (hclose : ∀ x, |F x - Metric.infDist x {p}| < e)
    (hgrad : ∀ q ∈ {x : M | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10},
      Real.sqrt (g.inner q (gradFun g F q) (gradFun g F q)) ≤ 1 + ε)
    (hsub : F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ {x : M | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10})
    {O' : Set M} (hO' : IsOpen O') (hband : F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ O')
    (hFO' : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O') :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ t, |deriv (annularCutoff cutoffProfile) t| ≤ L) ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => annularCutoff cutoffProfile (F x)) ∧
      (∀ x, annularCutoff cutoffProfile (F x) ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, F x ∈ Icc (3 / 10 : ℝ) (4 / 5) → annularCutoff cutoffProfile (F x) = 1) ∧
      tsupport (fun x => annularCutoff cutoffProfile (F x)) ⊆
        {x : M | 1 / 5 - e < dist x p ∧ dist x p < 9 / 10 + e} ∧
      ∀ q, Real.sqrt (g.inner q (gradFun g (fun x => annularCutoff cutoffProfile (F x)) q)
        (gradFun g (fun x => annularCutoff cutoffProfile (F x)) q)) ≤ L * (1 + ε) := by
  obtain ⟨L, hL0, hL⟩ := exists_abs_deriv_annularCutoff_le cutoffProfile_contDiff
    fun _ ht => cutoffProfile_eq_zero ht
  have hclose' : ∀ x, |F x - dist x p| < e := fun x => by
    simpa only [Metric.infDist_singleton] using hclose x
  have hsmall : F ⁻¹' Icc (1 / 5 : ℝ) (9 / 10) ⊆ F ⁻¹' Icc (1 / 5 : ℝ) 2 :=
    fun x hx => ⟨hx.1, hx.2.trans (by norm_num)⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := DifferentialGeometry.Analysis.annularCutoff_comp_radial cutoffProfile_contDiff
    cutoffProfile_mem_Icc (fun _ ht => cutoffProfile_eq_one ht)
    (fun _ ht => cutoffProfile_eq_zero ht) g p hε hFc hO' hFO' (hsmall.trans hband) hclose'
    (fun q hq => hgrad q (hsub (hsmall hq))) hL
  exact ⟨L, hL0, hL, h1, h2, h3, h4, h5⟩

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]

theorem exists_scale_eventually_cone_radial_witnesses
    {M : ℕ → Type*} [mM : ∀ i, MetricSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, CompleteSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    {N : Type*} [mN : MetricSpace N] {p : ∀ i, M i} {n : N} (hGH : PointedGHConverges p n)
    {C : Type*} [MetricSpace C] {o : C} (Hc : RadialConeData o)
    (hcone : ∀ τ : ℝ, 0 < τ → τ < 1 → ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
      Nonempty (@KleinerLottApprox N C (mN.rescale R⁻¹ (inv_pos.mpr hR)) _ n o τ))
    (Hb : ℕ → ℝ) (hHb : Tendsto Hb atTop atTop)
    (hsec : ∀ i, ∀ y ∈ Metric.ball (p i) (Hb i),
      SectionalBoundedBelowAt (g i) y (-((Hb i)⁻¹ ^ 2)))
    {δ ε e : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (hε1 : ε < 1) (he : 0 < e)
    (he1 : e < 1 / 40) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R → ∀ᶠ i in atTop,
      Nonempty (@KleinerLottApprox (M i) C ((mM i).rescale R⁻¹ (inv_pos.mpr hR)) _ (p i) o δ) ∧
      (letI := (mM i).rescale R⁻¹ (inv_pos.mpr hR)
      let gR := scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (g i)
      ∃ F : M i → ℝ, LipschitzWith (Real.toNNReal (1 + ε)) F ∧
        (∃ O : Set (M i), IsOpen O ∧ {x : M i | 1 / 10 ≤ dist x (p i) ∧ dist x (p i) ≤ 10} ⊆ O ∧
          ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O) ∧
        (∀ x, |F x - Metric.infDist x {p i}| < e) ∧
        (∀ x, x ∉ {x : M i | 1 / 20 < dist x (p i) ∧ dist x (p i) < 20} →
          F x = Metric.infDist x {p i}) ∧
        (∀ x y, |(F x - Metric.infDist x {p i}) - (F y - Metric.infDist y {p i})| ≤
          ε * dist x y) ∧
        (∀ x, 0 ≤ F x) ∧ F (p i) = 0 ∧
        (∀ q ∈ {x : M i | 1 / 10 ≤ dist x (p i) ∧ dist x (p i) ≤ 10},
          1 - ε ≤ Real.sqrt (gR.inner q (gradFun gR F q) (gradFun gR F q)) ∧
            Real.sqrt (gR.inner q (gradFun gR F q) (gradFun gR F q)) ≤ 1 + ε) ∧
        (∀ x, F x ∈ Icc (1 / 5 : ℝ) 2 → 1 / 5 - e < dist x (p i) ∧ dist x (p i) < 2 + e) ∧
        F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ {x : M i | 1 / 10 ≤ dist x (p i) ∧ dist x (p i) ≤ 10} ∧
        (∃ O' : Set (M i), IsOpen O' ∧ F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ O' ∧
          ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O' ∧ ∀ q ∈ O', gradFun gR F q ≠ 0) ∧
        ∃ L : ℝ, 0 ≤ L ∧ (∀ t, |deriv (annularCutoff cutoffProfile) t| ≤ L) ∧
          ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => annularCutoff cutoffProfile (F x)) ∧
          (∀ x, annularCutoff cutoffProfile (F x) ∈ Icc (0 : ℝ) 1) ∧
          (∀ x, F x ∈ Icc (3 / 10 : ℝ) (4 / 5) → annularCutoff cutoffProfile (F x) = 1) ∧
          tsupport (fun x => annularCutoff cutoffProfile (F x)) ⊆
            {x : M i | 1 / 5 - e < dist x (p i) ∧ dist x (p i) < 9 / 10 + e} ∧
          ∀ q, Real.sqrt (gR.inner q (gradFun gR (fun x => annularCutoff cutoffProfile (F x)) q)
            (gradFun gR (fun x => annularCutoff cutoffProfile (F x)) q)) ≤ L * (1 + ε)) := by
  set δ₂ : ℝ := radialSmoothingConeError (ε / 4) / 2 with hδ₂def
  have hrs : 0 < radialSmoothingConeError (ε / 4) := radialSmoothingConeError_pos (by positivity)
  have hrs1 : radialSmoothingConeError (ε / 4) ≤ 1 / 600 := min_le_left _ _
  have hδ₂0 : 0 < δ₂ := by positivity
  have hδ₂1 : δ₂ < 1 := by linarith
  have hδ₂r : δ₂ < radialSmoothingConeError (ε / 4) := by linarith
  have hτ (d : ℝ) (hd : 0 < d) (hd1 : d < 1) :
      0 < min (d / 100) (1 / (2 * (2 * (d⁻¹ + d) + 4))) ∧
        min (d / 100) (1 / (2 * (2 * (d⁻¹ + d) + 4))) < 1 :=
    ⟨lt_min (by positivity) (by positivity),
      lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  obtain ⟨R₁, hR₁⟩ := hcone _ (hτ δ hδ hδ1).1 (hτ δ hδ hδ1).2
  obtain ⟨R₂, hR₂⟩ := hcone _ (hτ δ₂ hδ₂0 hδ₂1).1 (hτ δ₂ hδ₂0 hδ₂1).2
  refine ⟨max (max R₁ R₂) 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun R hR hRR => ?_⟩
  have hR₁R : R₁ ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hRR)
  have hR₂R : R₂ ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hRR)
  have h1 := eventually_riemannian_rescaled_approx_fixed_target g hmetric hGH R hR hδ hδ1
    (hR₁ R hR hR₁R).some
  have h2 := eventually_riemannian_rescaled_approx_fixed_target g hmetric hGH R hR hδ₂0 hδ₂1
    (hR₂ R hR hR₂R).some
  filter_upwards [h1, h2, hHb.eventually_ge_atTop (400 * R)] with i hi1 hi2 hiH
  refine ⟨hi1.2, ?_⟩
  obtain ⟨φ⟩ := hi2.2
  have hsecR : ∀ y ∈ Metric.ball (p i) (400 * R),
      SectionalBoundedBelowAt (g i) y (-((1 / 60) ^ 2 * R⁻¹ ^ 2)) := by
    intro y hy
    have h60 : 60 * R ≤ Hb i := by linarith
    have h60R : 0 < 60 * R := by positivity
    have hinv : (Hb i)⁻¹ ≤ (60 * R)⁻¹ := inv_anti₀ h60R h60
    have hsq : (Hb i)⁻¹ ^ 2 ≤ (60 * R)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (h60R.le.trans h60)) hinv 2
    refine (hsec i y (_root_.Metric.ball_subset_ball (by linarith) hy)).mono ?_
    have hid : (60 * R)⁻¹ ^ 2 = (1 / 60) ^ 2 * R⁻¹ ^ 2 := by
      rw [mul_inv, ← mul_pow, one_div]
    linarith
  obtain ⟨F, hFlip, hFO, hclose, hout, hdiff, hnn, hp0, hgrad, hrng, hsub, O', hO', hband, hFO',
      hne⟩ :=
    exists_radialFunction_of_kleinerLottApprox_at_scale (g i) (hmetric i) hR φ Hc hsecR hε hε1
      hδ₂r he he1
  let := (mM i).rescale R⁻¹ (inv_pos.mpr hR)
  obtain ⟨L, hL0, hL, hc1, hc2, hc3, hc4, hc5⟩ :=
    exists_radial_cutoff_of_band (scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (g i))
      (p i) hε.le hFlip.continuous hclose (fun q hq => (hgrad q hq).2) hsub hO' hband hFO'
  exact ⟨F, hFlip, hFO, hclose, hout, hdiff, hnn, hp0, hgrad, hrng, hsub,
    ⟨O', hO', hband, hFO', hne⟩, L, hL0, hL, hc1, hc2, hc3, hc4, hc5⟩

end DifferentialGeometry.Geometry.Collapse
