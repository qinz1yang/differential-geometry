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
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Finiteness
public import DifferentialGeometry.Geometry.Collapse.InducedVolumeComparison
public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.PointedLimit
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale
public import DifferentialGeometry.Geometry.Comparison.Volume.ModifiedVolumeScale

open DifferentialGeometry.Geometry.Curvature.CurvatureRadius

public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

namespace DifferentialGeometry.Geometry.Collapse

universe u

section Standing

open scoped NNReal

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
        (∀ i (p : X i), ENNReal.ofReal (α i * Comparison.Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
          curvatureRadius (g i) p) →
        ∀ᶠ i in atTop, ∀ (p : X i) (ρ : ℝ) (hρ : 0 < ρ), Comparison.Volume.firstVolumeScale (g i) p w / 2 ≤ ρ →
          ρ ≤ 2 * Comparison.Volume.firstVolumeScale (g i) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3)) →
          ∃ (Y : Type) (mY : MetricSpace Y),
            letI := mY
            ∃ q : Y, CompleteSpace Y ∧ ProperSpace Y ∧ dimH (univ : Set Y) ≤ 2 ∧
              Comparison.fourPointComparison 0 (univ : Set Y) ∧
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
  have hanti := Comparison.Volume.firstVolumeScale_strictAntiOn (g i) hdim p
  have hu : Comparison.Volume.firstVolumeScale (g i) p w' ≤ Comparison.Volume.firstVolumeScale (g i) p (α i)⁻¹ :=
    hanti.antitoneOn ⟨inv_pos.mpr hαpos, hαinv.trans_lt hw'c⟩ ⟨hw', hw'c⟩ hαinv
  have hrw := Comparison.Volume.firstVolumeScale_spec (g i) hdim p hw hwc
  have hu0 := (Comparison.Volume.firstVolumeScale_spec (g i) hdim p (inv_pos.mpr hαpos)
    (hαinv.trans_lt hw'c)).1
  have hL₀ρ : L₀ * ρ ≤ α i * Comparison.Volume.firstVolumeScale (g i) p (α i)⁻¹ := by
    have h1 : ρ ≤ 2 * Comparison.Volume.firstVolumeScale (g i) p (α i)⁻¹ := hup.trans (by linarith)
    calc L₀ * ρ ≤ L₀ * (2 * Comparison.Volume.firstVolumeScale (g i) p (α i)⁻¹) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 2 * L₀ * Comparison.Volume.firstVolumeScale (g i) p (α i)⁻¹ := by ring
      _ ≤ α i * Comparison.Volume.firstVolumeScale (g i) p (α i)⁻¹ := mul_le_mul_of_nonneg_right hi1 hu0.le
  have hsec : ∀ y ∈ riemannianBallOf (g i) p (L₀ * ρ),
      Comparison.SectionalBoundedBelowAt (g i) y (-((L₀ * ρ) ^ 2)⁻¹) :=
    sectionalBoundedBelowAt_of_ofReal_le_curvatureRadius (g i) (by positivity)
      ((ENNReal.ofReal_le_ofReal hL₀ρ).trans (hstand i p))
  exact hmodel (X i) (g i) (hmetric i) p ρ w (Comparison.Volume.firstVolumeScale (g i) p w) hρ hw hww hrw.1
    (by linarith) (Comparison.Volume.ballVolume_firstVolumeScale (g i) hdim p hw hwc) hsec

theorem exists_metric_model_at_lipschitz_modified_scale (hdim : Module.finrank ℝ E = 3)
    {σ Λ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hΛ : 0 < Λ) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ (X : ℕ → Type u) [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
        [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric I (X i)),
        (∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b)) →
        ∀ α : ℕ → ℝ, Tendsto α atTop atTop →
        (∀ i (p : X i), ENNReal.ofReal (α i * Comparison.Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
          curvatureRadius (g i) p) →
        ∀ᶠ i in atTop, ∃ ρ : X i → ℝ, LipschitzWith (Real.toNNReal Λ) ρ ∧
          ∀ p : X i, ∃ hρ : 0 < ρ p, ∃ (Y : Type) (mY : MetricSpace Y),
            letI := mY
            ∃ q : Y, CompleteSpace Y ∧ ProperSpace Y ∧ dimH (univ : Set Y) ≤ 2 ∧
              Comparison.fourPointComparison 0 (univ : Set Y) ∧
              Nonempty (@KleinerLottApprox (X i) Y ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr hρ))
                mY p q σ) := by
  obtain ⟨w₀, hw₀, htail⟩ := exists_metric_model_tail (I := I) hdim hσ hσ1 hΛ
  refine ⟨w₀, hw₀, fun w hw hww hwc X mX _ _ _ g hmetric α hα hstand => ?_⟩
  filter_upwards [htail w hw hww hwc X g hmetric α hα hstand,
    DifferentialGeometry.Geometry.Comparison.Volume.eventually_exists_lipschitz_modifiedScale hdim g hmetric hα hstand hΛ hw hwc]
    with i hmodel hscale
  obtain ⟨ρ, hlip, hbounds⟩ := hscale
  refine ⟨ρ, hlip.weaken (Real.toNNReal_le_toNNReal (by linarith)), fun p => ?_⟩
  obtain ⟨hl, hlo, hup⟩ := hbounds p
  have hρ : 0 < ρ p := hl.trans_le hlo
  have hw' : 0 < Comparison.Volume.firstVolumeScale (g i) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3)) := hl.trans_le
    (hlo.trans hup)
  obtain ⟨Y, mY, q, hc, hp, hd, hcomp, -, hKL⟩ :=
    hmodel p (ρ p) hρ (by linarith) (by linarith)
  exact ⟨hρ, Y, mY, q, hc, hp, hd, hcomp, hKL⟩

end Standing

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : ℕ → Type u} [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]

theorem exists_pointed_limit_rescaled_below_curvatureScale (hdim : Module.finrank ℝ E = 3)
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b)) (p : ∀ i, X i)
    (hneg : ∀ i, ∃ y : X i, ¬ Comparison.SectionalBoundedBelowAt (g i) y 0) :
    ∃ hρ : ∀ i, 0 < (curvatureRadius (g i) (p i)).toReal / ((i : ℝ) + 1),
      ∃ (Y : Type) (m : MetricSpace Y),
        letI := m
        ∃ (q : Y) (φ : ℕ → ℕ), StrictMono φ ∧ CompleteSpace Y ∧ ProperSpace Y ∧
          @DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges (fun i => X (φ i))
            (fun i => (mX (φ i)).rescale
              ((curvatureRadius (g (φ i)) (p (φ i))).toReal / ((φ i : ℝ) + 1))⁻¹
              (inv_pos.mpr (hρ (φ i)))) Y m (fun i => p (φ i)) q ∧
          dimH (univ : Set Y) ≤ 3 ∧ Comparison.fourPointComparison 0 (univ : Set Y) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have hfin : ∀ i, curvatureRadius (g i) (p i) ≠ ⊤ := fun i =>
    (curvatureRadius_lt_top_of_not_sectionalBoundedBelowAt_zero (g i) (hmetric i) (p i)
      (hneg i).choose (hneg i).choose_spec).ne
  have hR : ∀ i, 0 < (curvatureRadius (g i) (p i)).toReal := fun i =>
    ENNReal.toReal_pos (curvatureRadius_pos (g i) (p i)).ne' (hfin i)
  have hρ : ∀ i, 0 < (curvatureRadius (g i) (p i)).toReal / ((i : ℝ) + 1) := fun i =>
    div_pos (hR i) (by positivity)
  have hL : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hsec : ∀ i, ∀ y ∈ riemannianBallOf (g i) (p i)
      (((i : ℝ) + 1) * ((curvatureRadius (g i) (p i)).toReal / ((i : ℝ) + 1))),
      Comparison.SectionalBoundedBelowAt (g i) y
        (-((((i : ℝ) + 1) * ((curvatureRadius (g i) (p i)).toReal / ((i : ℝ) + 1))) ^ 2)⁻¹) := by
    intro i
    have heq : ((i : ℝ) + 1) * ((curvatureRadius (g i) (p i)).toReal / ((i : ℝ) + 1)) =
        (curvatureRadius (g i) (p i)).toReal := by
      field_simp
    rw [heq]
    exact sectionalBoundedBelowAt_of_ofReal_le_curvatureRadius (g i) (hR i)
      (ENNReal.ofReal_toReal_le)
  obtain ⟨Y, m, q, φ, hφ, hcomplete, hproper, hconv, hdimY, hcomp, -, -, -⟩ :=
    exists_rescaled_pointed_limit_of_sectional_buffer g hmetric p hρ hL hsec
  refine ⟨hρ, Y, m, q, φ, hφ, hcomplete, hproper, hconv, ?_, hcomp⟩
  rw [hdim] at hdimY
  exact_mod_cast hdimY

end Closed

end DifferentialGeometry.Geometry.Collapse
