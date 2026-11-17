module

public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.LipschitzSmoothing
public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.MetricModelTail
public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.ModifiedScale
public import DifferentialGeometry.Geometry.Comparison.Volume.ModifiedVolumeScale
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale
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

open Set Metric Filter
open scoped Manifold ContDiff ENNReal NNReal Topology
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

universe u

section Sequence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]

theorem eventually_exists_smooth_modifiedScale (hdim : Module.finrank ℝ E = 3)
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    {α : ℕ → ℝ} (hα : Tendsto α atTop atTop)
    (hstand : ∀ i (p : X i), ENNReal.ofReal (α i * firstVolumeScale (g i) p (α i)⁻¹) ≤
      curvatureRadius (g i) p)
    {Λ w : ℝ} (hΛ : 0 < Λ) (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) :
    ∀ᶠ i in atTop, ∃ ρ : X i → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧
      LipschitzWith (Real.toNNReal Λ) ρ ∧ ∀ p : X i, 0 < ρ p ∧
        firstVolumeScale (g i) p w / 2 < ρ p ∧
        ρ p < 2 * firstVolumeScale (g i) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3)) := by
  filter_upwards [DifferentialGeometry.Geometry.Riemannian.VolumeComparison.eventually_exists_lipschitz_modifiedScale hdim g hmetric hα hstand hΛ hw hwc]
    with i hi
  obtain ⟨f, hf, hbounds⟩ := hi
  rcases isEmpty_or_nonempty (X i) with hX | hX
  · exact ⟨f, fun p => (hX.false p).elim, fun p => (hX.false p).elim,
      fun p => (hX.false p).elim⟩
  obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuous.continuousOn
  have hm : 0 < f p₀ := (hbounds p₀).1.trans_le (hbounds p₀).2.1
  set η := min (f p₀ / 2) (Λ / 2) / 2 with hηdef
  have hη : 0 < η := by positivity
  have hηm : η < f p₀ / 2 := by
    have := min_le_left (f p₀ / 2) (Λ / 2)
    linarith
  have hηΛ : η < Λ / 2 := by
    have := min_le_right (f p₀ / 2) (Λ / 2)
    linarith
  obtain ⟨ρ, hsmooth, hclose, hlip⟩ :=
    Comparison.DistanceSmoothing.exists_contMDiff_lipschitz_approx (g i) (hmetric i) hf hη
  refine ⟨ρ, hsmooth, hlip.weaken ?_, fun p => ?_⟩
  · have key : Real.toNNReal (Λ / 2) + Real.toNNReal η ≤ Real.toNNReal Λ := by
      rw [← Real.toNNReal_add (by positivity) hη.le]
      exact Real.toNNReal_le_toNNReal (by linarith)
    refine le_trans (le_of_eq ?_) key
    rw [Real.toNNReal_of_nonneg hη.le]
    rfl
  · obtain ⟨hl, hlo, hup⟩ := hbounds p
    have hmin : f p₀ ≤ f p := hp₀ (mem_univ p)
    have hc := abs_lt.mp (hclose p)
    refine ⟨by linarith, by linarith, by linarith⟩

end Sequence

section Consumer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_metric_model_at_smooth_modified_scale (hdim : Module.finrank ℝ E = 3)
    {σ Λ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hΛ : 0 < Λ) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ (X : ℕ → Type u) [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
        [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric I (X i)),
        (∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b)) →
        ∀ α : ℕ → ℝ, Tendsto α atTop atTop →
        (∀ i (p : X i), ENNReal.ofReal (α i * firstVolumeScale (g i) p (α i)⁻¹) ≤
          curvatureRadius (g i) p) →
        ∀ᶠ i in atTop, ∃ ρ : X i → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧
          LipschitzWith (Real.toNNReal Λ) ρ ∧
          ∀ p : X i, ∃ hρ : 0 < ρ p, ∃ (Y : Type) (mY : MetricSpace Y),
            letI := mY
            ∃ q : Y, CompleteSpace Y ∧ ProperSpace Y ∧ dimH (univ : Set Y) ≤ 2 ∧
              fourPointComparison 0 (univ : Set Y) ∧
              Nonempty (@KleinerLottApprox (X i) Y ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr hρ))
                mY p q σ) := by
  obtain ⟨w₀, hw₀, htail⟩ := exists_metric_model_tail (I := I) hdim hσ hσ1 hΛ
  refine ⟨w₀, hw₀, fun w hw hww hwc X mX _ _ _ g hmetric α hα hstand => ?_⟩
  filter_upwards [htail w hw hww hwc X g hmetric α hα hstand,
    eventually_exists_smooth_modifiedScale hdim g hmetric hα hstand hΛ hw hwc]
    with i hmodel hscale
  obtain ⟨ρ, hsmooth, hlip, hbounds⟩ := hscale
  refine ⟨ρ, hsmooth, hlip, fun p => ?_⟩
  obtain ⟨hρ, hlo, hup⟩ := hbounds p
  obtain ⟨Y, mY, q, hc, hp, hd, hcomp, -, hKL⟩ := hmodel p (ρ p) hρ hlo.le hup.le
  exact ⟨hρ, Y, mY, q, hc, hp, hd, hcomp, hKL⟩

end Consumer

end DifferentialGeometry.Geometry.Collapse
