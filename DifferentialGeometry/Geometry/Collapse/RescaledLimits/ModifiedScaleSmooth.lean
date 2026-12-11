module

public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.LipschitzSmoothing
public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.MetricModelTail
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.MeasureTheory.Function.L2Space
public import DifferentialGeometry.Geometry.Comparison.Volume.ModelVolumeBounds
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

public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter
open scoped Manifold ContDiff ENNReal NNReal Topology
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

namespace DifferentialGeometry.Geometry.Collapse

universe u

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
        (∀ i (p : X i), ENNReal.ofReal (α i * Comparison.Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
          Curvature.CurvatureRadius.curvatureRadius (g i) p) →
        ∀ᶠ i in atTop, ∃ ρ : X i → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧
          LipschitzWith (Real.toNNReal Λ) ρ ∧
          ∀ p : X i, ∃ hρ : 0 < ρ p, ∃ (Y : Type) (mY : MetricSpace Y),
            letI := mY
            ∃ q : Y, CompleteSpace Y ∧ ProperSpace Y ∧ dimH (univ : Set Y) ≤ 2 ∧
              Comparison.fourPointComparison 0 (univ : Set Y) ∧
              Nonempty (@KleinerLottApprox (X i) Y ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr hρ))
                mY p q σ) := by
  obtain ⟨w₀, hw₀, htail⟩ := exists_metric_model_tail (I := I) hdim hσ hσ1 hΛ
  refine ⟨w₀, hw₀, fun w hw hww hwc X mX _ _ _ g hmetric α hα hstand => ?_⟩
  filter_upwards [htail w hw hww hwc X g hmetric α hα hstand,
    DifferentialGeometry.Geometry.Comparison.Volume.eventually_exists_smooth_modifiedScale
      hdim g hmetric hα hstand hΛ hw hwc]
    with i hmodel hscale
  obtain ⟨ρ, hsmooth, hlip, hbounds⟩ := hscale
  refine ⟨ρ, hsmooth, hlip, fun p => ?_⟩
  obtain ⟨hρ, hlo, hup⟩ := hbounds p
  obtain ⟨Y, mY, q, hc, hp, hd, hcomp, -, hKL⟩ := hmodel p (ρ p) hρ hlo.le hup.le
  exact ⟨hρ, Y, mY, q, hc, hp, hd, hcomp, hKL⟩

end Consumer

end DifferentialGeometry.Geometry.Collapse
