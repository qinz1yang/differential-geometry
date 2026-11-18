module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Finiteness
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Covering
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.MetricModelTail
public import DifferentialGeometry.Geometry.Collapse.InducedVolumeComparison
public import Mathlib.Analysis.Complex.ExponentialBounds
public import DifferentialGeometry.Geometry.Comparison.Volume.ModelVolumeBounds
public import DifferentialGeometry.Geometry.Comparison.Volume.ModifiedVolumeScale
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale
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

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter
open scoped Manifold ContDiff ENNReal NNReal Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

universe u

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : ℕ → Type u} [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]

theorem exists_pointed_limit_rescaled_below_curvatureScale (hdim : Module.finrank ℝ E = 3)
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b)) (p : ∀ i, X i)
    (hneg : ∀ i, ∃ y : X i, ¬ SectionalBoundedBelowAt (g i) y 0) :
    ∃ hρ : ∀ i, 0 < (curvatureRadius (g i) (p i)).toReal / ((i : ℝ) + 1),
      ∃ (Y : Type) (m : MetricSpace Y),
        letI := m
        ∃ (q : Y) (φ : ℕ → ℕ), StrictMono φ ∧ CompleteSpace Y ∧ ProperSpace Y ∧
          @PointedGHConverges (fun i => X (φ i))
            (fun i => (mX (φ i)).rescale
              ((curvatureRadius (g (φ i)) (p (φ i))).toReal / ((φ i : ℝ) + 1))⁻¹
              (inv_pos.mpr (hρ (φ i)))) Y m (fun i => p (φ i)) q ∧
          dimH (univ : Set Y) ≤ 3 ∧ fourPointComparison 0 (univ : Set Y) := by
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
      SectionalBoundedBelowAt (g i) y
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

section Standing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_metric_model_at_lipschitz_modified_scale (hdim : Module.finrank ℝ E = 3)
    {σ Λ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hΛ : 0 < Λ) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ (X : ℕ → Type u) [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
        [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric I (X i)),
        (∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b)) →
        ∀ α : ℕ → ℝ, Tendsto α atTop atTop →
        (∀ i (p : X i), ENNReal.ofReal (α i * firstVolumeScale (g i) p (α i)⁻¹) ≤
          curvatureRadius (g i) p) →
        ∀ᶠ i in atTop, ∃ ρ : X i → ℝ, LipschitzWith (Real.toNNReal Λ) ρ ∧
          ∀ p : X i, ∃ hρ : 0 < ρ p, ∃ (Y : Type) (mY : MetricSpace Y),
            letI := mY
            ∃ q : Y, CompleteSpace Y ∧ ProperSpace Y ∧ dimH (univ : Set Y) ≤ 2 ∧
              fourPointComparison 0 (univ : Set Y) ∧
              Nonempty (@KleinerLottApprox (X i) Y ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr hρ))
                mY p q σ) := by
  obtain ⟨w₀, hw₀, htail⟩ := exists_metric_model_tail (I := I) hdim hσ hσ1 hΛ
  refine ⟨w₀, hw₀, fun w hw hww hwc X mX _ _ _ g hmetric α hα hstand => ?_⟩
  filter_upwards [htail w hw hww hwc X g hmetric α hα hstand,
    DifferentialGeometry.Geometry.Riemannian.VolumeComparison.eventually_exists_lipschitz_modifiedScale hdim g hmetric hα hstand hΛ hw hwc]
    with i hmodel hscale
  obtain ⟨ρ, hlip, hbounds⟩ := hscale
  refine ⟨ρ, hlip.weaken (Real.toNNReal_le_toNNReal (by linarith)), fun p => ?_⟩
  obtain ⟨hl, hlo, hup⟩ := hbounds p
  have hρ : 0 < ρ p := hl.trans_le hlo
  have hw' : 0 < firstVolumeScale (g i) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3)) := hl.trans_le
    (hlo.trans hup)
  obtain ⟨Y, mY, q, hc, hp, hd, hcomp, -, hKL⟩ :=
    hmodel p (ρ p) hρ (by linarith) (by linarith)
  exact ⟨hρ, Y, mY, q, hc, hp, hd, hcomp, hKL⟩

end Standing

end DifferentialGeometry.Geometry.Collapse
