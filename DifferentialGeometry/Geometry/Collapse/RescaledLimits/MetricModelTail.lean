module

public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.UniformMetricModel
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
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
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Covering
public import DifferentialGeometry.Geometry.Collapse.InducedVolumeComparison
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_metric_model_tail (hdim : Module.finrank ℝ E = 3) {σ Λ : ℝ} (hσ : 0 < σ)
    (hσ1 : σ < 1) (hΛ : 0 < Λ) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ (X : ℕ → Type u) [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
        [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric I (X i)),
        (∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b)) →
        ∀ α : ℕ → ℝ, Tendsto α atTop atTop →
        (∀ i (p : X i), ENNReal.ofReal (α i * firstVolumeScale (g i) p (α i)⁻¹) ≤
          curvatureRadius (g i) p) →
        ∀ᶠ i in atTop, ∀ (p : X i) (ρ : ℝ) (hρ : 0 < ρ), firstVolumeScale (g i) p w / 2 ≤ ρ →
          ρ ≤ 2 * firstVolumeScale (g i) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3)) →
          ∃ (Y : Type) (mY : MetricSpace Y),
            letI := mY
            ∃ q : Y, CompleteSpace Y ∧ ProperSpace Y ∧ dimH (univ : Set Y) ≤ 2 ∧
              fourPointComparison 0 (univ : Set Y) ∧
              (∀ a b : Y, ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
                f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
                ∀ s t, dist (f s) (f t) = dist a b * dist s t) ∧
              Nonempty (@KleinerLottApprox (X i) Y ((mX i).rescale ρ⁻¹ (inv_pos.mpr hρ)) mY p q
                σ) := by
  obtain ⟨w₀, hw₀, -, L₀, hL₀, hmodel⟩ := exists_uniform_metric_model (I := I) hdim hσ hσ1
  refine ⟨w₀, hw₀, fun w hw hww hwc X mX _ _ _ g hmetric α hα hstand => ?_⟩
  set w' := w / (2 * (1 + 2 * Λ⁻¹) ^ 3) with hw'def
  have hS : 1 < 2 * (1 + 2 * Λ⁻¹) ^ 3 := by
    have h1 : 1 ≤ (1 + 2 * Λ⁻¹) ^ 3 := one_le_pow₀ (by linarith [inv_pos.mpr hΛ])
    linarith
  have hw' : 0 < w' := div_pos hw (by linarith)
  have hw'w : w' < w := div_lt_self hw hS
  have hw'c : w' < 4 * Real.pi / 3 := hw'w.trans hwc
  filter_upwards [hα.eventually (eventually_ge_atTop (2 * L₀)),
    hα.eventually (eventually_ge_atTop w'⁻¹)] with i hi1 hi2 p ρ hρ hlow hup
  have hαpos : 0 < α i := (inv_pos.mpr hw').trans_le hi2
  have hαinv : (α i)⁻¹ ≤ w' := by
    rw [inv_le_comm₀ hαpos hw']
    exact hi2
  have hanti := firstVolumeScale_strictAntiOn (g i) hdim p
  have hu : firstVolumeScale (g i) p w' ≤ firstVolumeScale (g i) p (α i)⁻¹ :=
    hanti.antitoneOn ⟨inv_pos.mpr hαpos, hαinv.trans_lt hw'c⟩ ⟨hw', hw'c⟩ hαinv
  have hrw := firstVolumeScale_spec (g i) hdim p hw hwc
  have hu0 := (firstVolumeScale_spec (g i) hdim p (inv_pos.mpr hαpos)
    (hαinv.trans_lt hw'c)).1
  have hL₀ρ : L₀ * ρ ≤ α i * firstVolumeScale (g i) p (α i)⁻¹ := by
    have h1 : ρ ≤ 2 * firstVolumeScale (g i) p (α i)⁻¹ := hup.trans (by linarith)
    calc L₀ * ρ ≤ L₀ * (2 * firstVolumeScale (g i) p (α i)⁻¹) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 2 * L₀ * firstVolumeScale (g i) p (α i)⁻¹ := by ring
      _ ≤ α i * firstVolumeScale (g i) p (α i)⁻¹ := mul_le_mul_of_nonneg_right hi1 hu0.le
  have hsec : ∀ y ∈ riemannianBallOf (g i) p (L₀ * ρ),
      SectionalBoundedBelowAt (g i) y (-((L₀ * ρ) ^ 2)⁻¹) :=
    sectionalBoundedBelowAt_of_ofReal_le_curvatureRadius (g i) (by positivity)
      ((ENNReal.ofReal_le_ofReal hL₀ρ).trans (hstand i p))
  exact hmodel (X i) (g i) (hmetric i) p ρ w (firstVolumeScale (g i) p w) hρ hw hww hrw.1
    (by linarith) (ballVolume_firstVolumeScale (g i) hdim p hw hwc) hsec

end DifferentialGeometry.Geometry.Collapse
